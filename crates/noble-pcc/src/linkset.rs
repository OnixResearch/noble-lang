#![forbid(unsafe_code)]
//! Trusted Linkset Checker & Consumer Binder (`noble-linkset/v1`, `noble-repr/v1`, `noble-policy/v1`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), ZERO dependency on untrusted `noble-lower`,
//! and ZERO dependency on any untrusted solver.
//!
//! Enforces the unified D1/D2 Trusted Linkset Checker specification:
//! - Immutable content-addressed identity (`noble-linkset/v1`), representation/dictionary
//!   identity (`noble-repr/v1` shared via `noble_ssa::identity::ReprDescriptor`), and
//!   runtime admission policy identity (`noble-policy/v1`) via canonical sorted-key JSON +
//!   domain-separated BLAKE3 (`blake3_domain`) — bit-for-bit identical to `tools/noble-linkset/solve.mjs`!
//! - Strict separation between:
//!     * `check_locked`: verifies C1–C4, C6–C7 + structural BLAKE3 hash integrity (independent
//!       of current runtime policy/revocations so historical `linkset_blake3` never drifts!).
//!     * `authorize_now`: verifies C5 (allowed tiers, banned checkers, revocations, hardware
//!       ISA profile) on top of `check_locked` without mutating `linkset_blake3`.
//!     * `check_locked_with_receipts` / `authorize_now_with_receipts`: verifies every node's
//!       metadata against cryptographically bound PCC verification receipts (fail-closed!).
//! - Caller-node vs callee-node fabric equality (`caller.target_fabric == callee.target_fabric ==
//!   assumed.target_fabric`), rejecting cross-fabric raw calls even when a call site declares
//!   the callee's fabric.
//! - Exact fail-closed `E_LINKSET_*` error codes for every single failure mode.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};

use noble_ssa::identity::{canonical_json_bytes, compute_repr_id as compute_repr_id_result};
pub use noble_ssa::identity::{ReprDescriptor, DOMAIN_REPR as REPR_HASH_DOMAIN};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    hex_to_bytes, BuiltinCalleeKind, CalleeRegistry, ContractRegistry, IsaRequirement,
    TargetIsaProfile,
};
use noble_ssa::nssa_store_world_ir::{
    validate_code_body_subranges, CodeBodySubrange, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::os_roles::{ExactImportCatalog, SwImportEntry, SwImportId};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::bridge_audit::decode_direct_call_rel32_sites;
use crate::loader_image::{LoaderImage, RxRange, StaticPvh};

use crate::pcc_elf::{
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
};
use crate::pcc_leaf::{
    canonical_leaf_text_hex, compute_leaf_ssa_blake3, compute_leaf_stmt_blake3,
    is_pinned_leaf_semantics, render_leaf_verification_lean, run_verify_leaf_pcc, LeafKernel,
    VerifyLeafPccArgs, VerifyLeafPccReceipt, LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL,
    LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR, PCC_LEAF_RECEIPT_SCHEMA,
};
use crate::pcc_linked::{
    run_verify_linked_pcc_with_profile, VerifiedCallSiteInfo, VerifyLinkedPccArgs,
    VerifyLinkedPccReceipt, PCC_LINKED_RECEIPT_SCHEMA, PINNED_CALL_LINK_SEMANTICS_BLAKE3,
};
use crate::pcc_mem::{
    run_verify_mem_pcc, ProofMode, VerifyMemPccArgs, VerifyMemPccReceipt,
    ANCHORED_AVX2_SOURCE_CLOSURE, ANCHORED_AVX512_SOURCE_CLOSURE, ANCHORED_SOURCE_CLOSURE,
    PCC_MEM_PROOF_SCHEMA, PCC_MEM_PROOF_SCHEMA_V3, PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
};
use crate::pcc_report::{
    build_v2_release_receipt_check, parse_optional_untrusted_release_receipt,
    validate_non_placeholder_digest, validate_v2_release_receipt_against_outer,
    OwnedV2ReleaseReceiptCheck, PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
    REQUIRED_NANODA_STACK_BYTES,
};
use crate::pcc_store_world::{
    run_verify_store_world_pcc, StoreWorldProgram, VerifyStoreWorldPccArgs,
    VerifyStoreWorldPccReceipt, PCC_STORE_WORLD_RECEIPT_SCHEMA,
    PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
};
use crate::refinement_store::ProofScope;
use crate::release::check::{
    decode_hex_32, ReleaseEvidence, Subject, COMPOSED_NVME_AUTH_E2E_THEOREM,
    COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM, COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET, COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES,
};
use crate::release::custody::{
    ApprovedSourceClosure, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
    RELEASE_TRUST_MODEL,
};
use crate::release::receipt::{
    ReleasePolicy, ReleaseReceipt, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA,
};

pub const LINKSET_SCHEMA: &str = "noble-linkset/v1";
pub const LINKSET_HASH_DOMAIN: &str = "noble-linkset/v1";
pub const POLICY_HASH_DOMAIN: &str = "noble-policy/v1";
pub const PCC_RECEIPT_BUNDLE_SCHEMA: &str = "noble-pcc-receipt-bundle/v1";
pub const PCC_RECEIPT_CANON_DOMAIN: &str = "noble-pcc-receipt/v1";
/// Dedicated domain tag for linkset receipt envelopes (distinct from Layer-4
/// `noble_ssa::identity::DOMAIN_IMPL_CERT = "noble-impl-cert/v1"`).
pub const PCC_RECEIPT_ENVELOPE_DOMAIN: &str = "noble-linkset-receipt-envelope/v1";
/// Distinct verifier-derived receipt identity domain tags (R20 P2 #1 — disjoint from
/// `noble_ssa::identity::{DOMAIN_CONTRACT, DOMAIN_ABI, DOMAIN_IMPL_CERT}`).
pub const PCC_RECEIPT_CONTRACT_DOMAIN: &str = "noble-linkset-receipt-contract/v1";
pub const PCC_RECEIPT_ABI_DOMAIN: &str = "noble-linkset-receipt-abi/v1";
pub const PCC_RECEIPT_CERT_DOMAIN: &str = "noble-linkset-receipt-cert/v1";
pub const PCC_RECEIPT_DERIVED_IMPL_DOMAIN: &str = "noble-linkset-receipt-impl/v1";
pub const PCC_CHECKER_ID_LEAN435_V1: &str = "noble-pcc-lean435-v1";
pub const PCC_TRUST_MODEL_DUAL_KERNEL: &str = "lean4.35+nanoda-8MB+leanchecker-paranoid";
pub const PCC_TRUST_MODEL_LEAN_ONLY: &str = "lean4.35-only";

pub const ADMISSION_AUTHORITY_STRUCTURAL_ONLY: &str = "structural-policy-only";
pub const ADMISSION_AUTHORITY_OFFLINE_CONSISTENCY_ONLY: &str = "offline-json-consistency-only";
pub const ADMISSION_AUTHORITY_LIVE_IN_PROCESS: &str = "live-in-process-verified";
pub const ADMISSION_AUTHORITY_LIVE_TRUSTED_COMMITMENT: &str = "live-consumer-trusted-commitment";
pub const ADMISSION_AUTHORITY_LIVE_MIXED: &str = "live-in-process-and-trusted-commitment";

// ---------------------------------------------------------------------------
// Exact Fail-Closed Error Codes
// ---------------------------------------------------------------------------

pub const E_LINKSET_SCHEMA: &str = "E_LINKSET_SCHEMA";
pub const E_LINKSET_HASH_MISMATCH: &str = "E_LINKSET_HASH_MISMATCH";
pub const E_LINKSET_REPR_HASH_MISMATCH: &str = "E_LINKSET_REPR_HASH_MISMATCH";
pub const E_LINKSET_UNSORTED_NODES: &str = "E_LINKSET_UNSORTED_NODES";
pub const E_LINKSET_UNSORTED_EDGES: &str = "E_LINKSET_UNSORTED_EDGES";
pub const E_LINKSET_UNSORTED_SITES: &str = "E_LINKSET_UNSORTED_SITES";
pub const E_LINKSET_NON_CANONICAL: &str = "E_LINKSET_NON_CANONICAL";
pub const E_LINKSET_INVALID_ROOT: &str = "E_LINKSET_INVALID_ROOT";
pub const E_LINKSET_UNBOUND_SITE: &str = "E_LINKSET_UNBOUND_SITE";
pub const E_LINKSET_DANGLING_EDGE: &str = "E_LINKSET_DANGLING_EDGE";
pub const E_LINKSET_UNREACHABLE_NODE: &str = "E_LINKSET_UNREACHABLE_NODE";
pub const E_LINKSET_CONTRACT_MISMATCH: &str = "E_LINKSET_CONTRACT_MISMATCH";
pub const E_LINKSET_CROSS_FABRIC_CALL: &str = "E_LINKSET_CROSS_FABRIC_CALL";
pub const E_LINKSET_STACK_EXCEEDED: &str = "E_LINKSET_STACK_EXCEEDED";
pub const E_LINKSET_ABSENT_STEP_GRADE: &str = "E_LINKSET_ABSENT_STEP_GRADE";
pub const E_LINKSET_STEP_GRADE_EXCEEDED: &str = "E_LINKSET_STEP_GRADE_EXCEEDED";
pub const E_LINKSET_EXTRA_CLOBBER: &str = "E_LINKSET_EXTRA_CLOBBER";
pub const E_LINKSET_CAP_LEAK: &str = "E_LINKSET_CAP_LEAK";
pub const E_LINKSET_OOM_REGION_SHRUNK: &str = "E_LINKSET_OOM_REGION_SHRUNK";
pub const E_LINKSET_CYCLE: &str = "E_LINKSET_CYCLE";
pub const E_LINKSET_REPR_MISMATCH: &str = "E_LINKSET_REPR_MISMATCH";
pub const E_LINKSET_RX_BUDGET_EXCEEDED: &str = "E_LINKSET_RX_BUDGET_EXCEEDED";
pub const E_LINKSET_HEAP_BUDGET_EXCEEDED: &str = "E_LINKSET_HEAP_BUDGET_EXCEEDED";
pub const E_LINKSET_INSTANCE_LIMIT_EXCEEDED: &str = "E_LINKSET_INSTANCE_LIMIT_EXCEEDED";
pub const E_LINKSET_TIER_DISALLOWED: &str = "E_LINKSET_TIER_DISALLOWED";
pub const E_LINKSET_BANNED_CHECKER: &str = "E_LINKSET_BANNED_CHECKER";
pub const E_LINKSET_REVOKED_CERT: &str = "E_LINKSET_REVOKED_CERT";
pub const E_LINKSET_ISA_UNSUPPORTED: &str = "E_LINKSET_ISA_UNSUPPORTED";
pub const E_LINKSET_MISSING_RECEIPT: &str = "E_LINKSET_MISSING_RECEIPT";
pub const E_LINKSET_UNVERIFIED_RECEIPT: &str = "E_LINKSET_UNVERIFIED_RECEIPT";
pub const E_LINKSET_RECEIPT_MISMATCH: &str = "E_LINKSET_RECEIPT_MISMATCH";
pub const E_LINKSET_UNPROVED_RESOURCE_BOUND: &str = "E_LINKSET_UNPROVED_RESOURCE_BOUND";
pub const E_LINKSET_ISA_UNPROVED_OR_MISMATCH: &str = "E_LINKSET_ISA_UNPROVED_OR_MISMATCH";
pub const E_LINKSET_BINDING_MISMATCH: &str = "E_LINKSET_BINDING_MISMATCH";
pub const E_LINKSET_LEAF_CANONICAL_BYTES_MISSING: &str = "E_LINKSET_LEAF_CANONICAL_BYTES_MISSING";
pub const E_LINKSET_LEAF_NONCANONICAL_BYTES: &str = "E_LINKSET_LEAF_NONCANONICAL_BYTES";
pub const E_LINKSET_TARGET_FABRIC_MISMATCH: &str = "E_LINKSET_TARGET_FABRIC_MISMATCH";
pub const E_LINKSET_ROOT_STACK_EXCEEDED: &str = "E_LINKSET_ROOT_STACK_EXCEEDED";
pub const E_LINKSET_RX_BUDGET_BELOW_VERIFIED_BYTES: &str =
    "E_LINKSET_RX_BUDGET_BELOW_VERIFIED_BYTES";
pub const E_LINKSET_EDGE_CONTRACT_UNATTESTED: &str = "E_LINKSET_EDGE_CONTRACT_UNATTESTED";
pub const E_LINKSET_RX_PAGE_OVERCOMMIT: &str = "E_LINKSET_RX_PAGE_OVERCOMMIT";
pub const E_LINKSET_UNDECLARED_EMBEDDED_CALLEE: &str = "E_LINKSET_UNDECLARED_EMBEDDED_CALLEE";
pub const E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH: &str =
    "E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH";
pub const E_LINKSET_UNVERIFIED_MANIFEST_EDGE: &str = "E_LINKSET_UNVERIFIED_MANIFEST_EDGE";
pub const E_LINKSET_CALL_SITE_COUNT_MISMATCH: &str = "E_LINKSET_CALL_SITE_COUNT_MISMATCH";
pub const E_LINKSET_CALL_SITE_MISMATCH: &str = "E_LINKSET_CALL_SITE_MISMATCH";
pub const E_LINKSET_INVALID_CALL_SITE_ORDINAL: &str = "E_LINKSET_INVALID_CALL_SITE_ORDINAL";
pub const E_LINKSET_MISSING_SSA_BLAKE3: &str = "E_LINKSET_MISSING_SSA_BLAKE3";
pub const E_LINKSET_SURPLUS_ATTESTATION: &str = "E_LINKSET_SURPLUS_ATTESTATION";
pub const E_LINKSET_INVALID_EMBEDDED_GEOMETRY: &str = "E_LINKSET_INVALID_EMBEDDED_GEOMETRY";
pub const E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH: &str = "E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH";
pub const E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES: &str = "E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES";

// CertifiedRootGraph Release-Graph Invariant Error Codes
pub const E_GRAPH_MISSING_OR_MULTIPLE_ROOTS: &str = "E_GRAPH_MISSING_OR_MULTIPLE_ROOTS";
pub const E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE: &str = "E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE";
pub const E_GRAPH_DISCONNECTED_NODE: &str = "E_GRAPH_DISCONNECTED_NODE";
pub const E_GRAPH_CYCLE_DETECTED: &str = "E_GRAPH_CYCLE_DETECTED";
pub const E_GRAPH_THREE_WAY_SITE_MISMATCH: &str = "E_GRAPH_THREE_WAY_SITE_MISMATCH";
pub const E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED: &str =
    "E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED";
pub const E_GRAPH_POLICY_INVALID: &str = "E_GRAPH_POLICY_INVALID";
pub const E_GRAPH_IMAGE_BINDING_MISMATCH: &str = "E_GRAPH_IMAGE_BINDING_MISMATCH";

/// Canonical sorted System V AMD64 caller-saved GPR clobber set for verified pure-scalar `x86_64` code.
pub const SYSV_X86_64_CALLER_SAVED_CLOBBERS: &[&str] = &[
    "r10", "r11", "r8", "r9", "rax", "rcx", "rdi", "rdx", "rsi",
];

/// Dynamically derive the canonical sorted System V AMD64 caller-saved clobber set from verified
/// hardware ISA requirements (R20 P1 #2):
/// - Pure scalar kernels (zero SSE/AVX/AVX-512 vector ISA): the 9 volatile GPRs.
/// - SSE kernels (`sse*`): 9 GPRs + `xmm0..xmm15`.
/// - AVX/AVX2 kernels (`avx`/`avx2`/`xcr0_ymm`): 9 GPRs + `xmm0..xmm15` + `ymm0..ymm15`.
/// - AVX-512 kernels (`avx512*`/`xcr0_zmm`/`xcr0_opmask`): 9 GPRs + `xmm0..xmm15` + `ymm0..ymm15`
///   + `zmm0..zmm31` + `k0..k7`.
pub fn derive_sysv_x86_64_clobbers(isa_required: &BTreeSet<String>) -> Vec<String> {
    let mut clobbers: BTreeSet<String> = SYSV_X86_64_CALLER_SAVED_CLOBBERS
        .iter()
        .map(|r| (*r).to_string())
        .collect();

    let has_avx512 = isa_required
        .iter()
        .any(|f| f.starts_with("avx512") || f == "xcr0_zmm" || f == "xcr0_opmask");
    let has_avx2 = has_avx512
        || isa_required
            .iter()
            .any(|f| f == "avx2" || f == "avx" || f == "xcr0_ymm");
    let has_sse = has_avx2 || isa_required.iter().any(|f| f.starts_with("sse"));

    if has_sse {
        for i in 0..16 {
            clobbers.insert(format!("xmm{i}"));
        }
    }
    if has_avx2 {
        for i in 0..16 {
            clobbers.insert(format!("ymm{i}"));
        }
    }
    if has_avx512 {
        for i in 0..32 {
            clobbers.insert(format!("zmm{i}"));
        }
        for i in 0..8 {
            clobbers.insert(format!("k{i}"));
        }
    }

    clobbers.into_iter().collect()
}

pub const DEFAULT_RX_PAGE_SIZE: u64 = 4096;

// ---------------------------------------------------------------------------
// Core Data Schema (unified across Rust D1, JS D2, and `NobleLinksetSem.lean`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetFabric {
    #[serde(rename = "x86_64")]
    X86_64,
    #[serde(rename = "aarch64")]
    Aarch64,
    #[serde(rename = "riscv64")]
    Riscv64,
    #[serde(rename = "wasm32")]
    Wasm32,
    #[serde(rename = "fpga_rtl")]
    FpgaRtl,
    #[serde(rename = "gpu_ptx")]
    GpuPtx,
}

impl TargetFabric {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
            Self::FpgaRtl => "fpga_rtl",
            Self::GpuPtx => "gpu_ptx",
        }
    }

    pub fn as_lean_ctor(self) -> &'static str {
        match self {
            Self::X86_64 => ".x86_64",
            Self::Aarch64 => ".aarch64",
            Self::Riscv64 => ".riscv64",
            Self::Wasm32 => ".wasm32",
            Self::FpgaRtl => ".fpgaRtl",
            Self::GpuPtx => ".gpuPtx",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VerifyTier {
    #[serde(rename = "T1_NATIVE_BYTES")]
    T1NativeBytes,
    #[serde(rename = "T1_RTL_HARDWARE")]
    T1RtlHardware,
    #[serde(rename = "T2_PORTABLE_BYTECODE", alias = "T2_WASM_BYTECODE")]
    T2PortableBytecode,
    #[serde(rename = "T3_ACCEL_IR", alias = "T3_GPU_IR")]
    T3AccelIr,
}

impl VerifyTier {
    pub fn as_lean_ctor(self) -> &'static str {
        match self {
            Self::T1NativeBytes => ".t1NativeBytes",
            Self::T1RtlHardware => ".t1RtlHardware",
            Self::T2PortableBytecode => ".t2PortableBytecode",
            Self::T3AccelIr => ".t3AccelIr",
        }
    }
}

/// Computes canonical domain-separated BLAKE3 `noble-repr/v1` identity matching
/// `crates/noble-ssa/src/identity.rs` and `tools/noble-spec-dossier/dossier.mjs`.
pub fn compute_repr_id(desc: &ReprDescriptor) -> Result<String, LinksetError> {
    compute_repr_id_result(desc).map_err(|e| LinksetError::new(E_LINKSET_REPR_HASH_MISMATCH, e.message))
}

#[derive(Clone, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructuredOomRegion {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_guaranteed_capacity: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_entry_bytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_free_arena_bytes: Option<u64>,
}

/// OOM success region supporting both scalar capacity lower bounds (Lean D1) and
/// structured 3-dimensional regions (Dossier / D2).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum OomSuccessRegion {
    Scalar(u64),
    Structured(StructuredOomRegion),
}

impl Default for OomSuccessRegion {
    fn default() -> Self {
        Self::Scalar(0)
    }
}

impl OomSuccessRegion {
    /// Checks `self ⊇ assumed` (callee guarantees at least as wide an OOM-free region as assumed).
    pub fn subsumes(&self, assumed: &Self) -> bool {
        match (self, assumed) {
            (Self::Scalar(c), Self::Scalar(a)) => c >= a,
            (Self::Structured(c), Self::Structured(a)) => {
                if let Some(req_cap) = a.min_guaranteed_capacity {
                    if c.min_guaranteed_capacity.is_none_or(|got| got < req_cap) {
                        return false;
                    }
                }
                if let Some(req_entry) = a.max_entry_bytes {
                    if c.max_entry_bytes.is_none_or(|got| got < req_entry) {
                        return false;
                    }
                }
                if let Some(req_free) = a.min_free_arena_bytes {
                    if c.min_free_arena_bytes.is_none_or(|got| got > req_free) {
                        return false;
                    }
                }
                true
            }
            (Self::Structured(_), Self::Scalar(0)) => true,
            (Self::Scalar(_), Self::Structured(a)) => {
                a.min_guaranteed_capacity.is_none()
                    && a.max_entry_bytes.is_none()
                    && a.min_free_arena_bytes.is_none()
            }
            (Self::Structured(c), Self::Scalar(a)) => {
                c.min_guaranteed_capacity.is_some_and(|got| got >= *a)
            }
        }
    }
}

fn is_zero_u64(v: &u64) -> bool {
    *v == 0
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallSiteAssumption {
    pub site_id: u64,
    pub expected_contract_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_spec_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed_abi_id: Option<String>,
    pub target_fabric: TargetFabric,
    pub max_stack_bytes: u64,
    pub allowed_clobbers: Vec<String>,
    /// `None` = caller imposes no step bound; `Some(b)` = callee MUST supply `Some(a)` with `a <= b`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_grade: Option<u64>,
    pub caps: Vec<String>,
    #[serde(default)]
    pub oom_success_region: OomSuccessRegion,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_repr_id: Option<String>,
    pub caller_live_stack: u64,
    pub call_overhead: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkNode {
    pub impl_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec_id: Option<String>,
    pub contract_id: String,
    pub abi_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifact_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub receipt_blake3: Option<String>,
    pub target_fabric: TargetFabric,
    pub tier: VerifyTier,
    pub isa_required: Vec<String>,
    pub checker_id: String,
    pub max_stack_bytes: u64,
    pub live_stack_bytes: u64,
    pub clobbers: Vec<String>,
    /// Absent guarantee = `None` = unconstrained `⊤` (NEVER `0`!).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_grade: Option<u64>,
    pub caps: Vec<String>,
    #[serde(default)]
    pub oom_success_region: OomSuccessRegion,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repr_id: Option<String>,
    /// Optional structured representation descriptor; when present, `compute_repr_id` MUST
    /// equal `repr_id` (fail-closed `E_LINKSET_REPR_HASH_MISMATCH`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repr_descriptor: Option<ReprDescriptor>,
    pub rx_pages: Vec<u64>,
    /// Optional unpaged RX byte footprint (used when `rx_pages` is empty for RX page-knapsack sizing).
    #[serde(default, skip_serializing_if = "is_zero_u64")]
    pub rx_bytes: u64,
    pub arena_bytes: u64,
    /// Supplied strict topological rank: `rank(callee) < rank(caller)` on every edge (C3).
    pub rank: u64,
    pub callee_assumptions: Vec<CallSiteAssumption>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkEdge {
    pub caller_idx: usize,
    pub site_id: u64,
    pub callee_idx: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state_token: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub subsumption_blake3: Option<String>,
}

/// Immutable locked linkset manifest (`noble-linkset/v1`).
///
/// Crucially, `LinksetManifest` carries ZERO runtime policy epoch, revocations, or banned
/// checker lists — those live strictly in `AdmitPolicy` so `linkset_blake3` is permanently
/// invariant across policy/revocation updates!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinksetManifest {
    pub schema: String,
    pub root_idx: usize,
    pub nodes: Vec<LinkNode>,
    pub edges: Vec<LinkEdge>,
    pub rx_page_budget: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rx_page_size: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rx_byte_budget: Option<u64>,
    pub heap_budget: u64,
    pub max_instances: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root_max_stack_bytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub state_token_aliases: Vec<[u64; 2]>,
    /// Optional untrusted hash claimed by producer; when present, `check_locked` MUST verify
    /// exact equality against `compute_linkset_blake3(manifest)`!
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linkset_blake3: Option<String>,
}

/// Runtime admission policy evaluated strictly by `authorize_now` (C5).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdmitPolicy {
    pub allowed_tiers: Vec<VerifyTier>,
    pub banned_checkers: Vec<String>,
    pub revoked_impls: Vec<String>,
    pub isa_profile: Vec<String>,
}

/// Untrusted input bundle pairing a linkset node's contract/ABI binding and canonical Layer-4
/// `impl_cert_blake3` with an actual `noble-pcc` verification receipt JSON
/// (`VerifyLinkedPccReceipt`, `VerifyStoreWorldPccReceipt`, `VerifyLeafPccReceipt`, or
/// `VerifyMemPccReceipt`).
///
/// - Without an external consumer-trusted commitment, validating a `PccReceiptBundle` produces ONLY
///   an `OfflineNodeReceiptConsistency` (NEVER live `admitted: true`).
/// - Live `NodeReceiptAttestation` admission requires either an in-process verifier witness
///   (`InProcessVerifiedWitness`) OR a required consumer-trusted commitment
///   (`expected_receipt_envelope_blake3: &str` + `expected_node_binding: &TrustedNodeCommitment`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PccReceiptBundle {
    pub schema: String,
    pub impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    /// Verified target execution fabric sealed into `receipt_envelope_blake3` and checked
    /// against both the inner receipt and every manifest node (R19 P1 #3).
    pub target_fabric: TargetFabric,
    /// Must equal the verified machine-code raw BLAKE3 (`code_blake3`) inside `pcc_receipt`.
    pub artifact_blake3: String,
    /// Certificate digest carried and bound into the receipt envelope:
    /// - For in-process verifier bindings (`InProcessVerifiedWitness` / `from_in_process_verified`):
    ///   MUST equal the verifier-derived `"noble-linkset-receipt-cert/v1"` (`PCC_RECEIPT_CERT_DOMAIN`)
    ///   receipt cert digest from `derive_node_identity` (strictly distinct from canonical Layer-4
    ///   `"noble-impl-cert/v1"`).
    /// - For external `PccReceiptBundle` / raw-receipt bindings: carries the bundle's certificate
    ///   digest (e.g., canonical Layer-4 `"noble-impl-cert/v1"`) sealed into `receipt_envelope_blake3`.
    pub impl_cert_blake3: String,
    /// Domain-separated `noble-linkset-receipt-envelope/v1` commitment over all canonical binding
    /// fields, canonical Layer-4 `impl_cert_blake3`, and canonical `receipt_blake3` (recomputed
    /// and checked fail-closed by `noble-pcc`).
    pub receipt_envelope_blake3: String,
    pub isa_required: Vec<String>,
    pub max_stack_bytes: u64,
    pub clobbers: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_grade: Option<u64>,
    /// Genuine `noble-pcc` verification receipt JSON.
    pub pcc_receipt: serde_json::Value,
}

/// Caller-supplied node binding when verifying a raw `noble-pcc` receipt JSON or binding an
/// in-process verifier witness (`InProcessVerifiedWitness`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeReceiptBinding {
    pub impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub target_fabric: TargetFabric,
    pub expected_artifact_blake3: String,
    /// Certificate digest carried and bound into the receipt envelope:
    /// - For in-process verifier bindings (`InProcessVerifiedWitness` / `from_in_process_verified`):
    ///   MUST equal the verifier-derived `"noble-linkset-receipt-cert/v1"` (`PCC_RECEIPT_CERT_DOMAIN`)
    ///   receipt cert digest from `derive_node_identity` (strictly distinct from canonical Layer-4
    ///   `"noble-impl-cert/v1"`).
    /// - For external `PccReceiptBundle` / raw-receipt bindings: carries the bundle's certificate
    ///   digest (e.g., canonical Layer-4 `"noble-impl-cert/v1"`) sealed into `receipt_envelope_blake3`.
    pub impl_cert_blake3: String,
    pub isa_required: Vec<String>,
    pub max_stack_bytes: u64,
    pub clobbers: Vec<String>,
    pub step_grade: Option<u64>,
}

/// Verifier-derived canonical contract, ABI, receipt-derived cert/impl digests, and ABI clobbers
/// for an in-process verified PCC receipt (R19 P0 #1, R20 P1 #1/#2, R20 P2 #1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DerivedInProcessNodeIdentity {
    pub derived_impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub impl_cert_blake3: String,
    pub target_fabric: TargetFabric,
    pub isa_required: Vec<String>,
    pub clobbers: Vec<String>,
}

/// Consumer-trusted external commitment anchoring a linkset node's identity and artifact digest
/// before admitting an externally supplied `PccReceiptBundle` into a live `NodeReceiptAttestation`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrustedNodeCommitment {
    pub impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
}

/// Consumer-trusted external commitment entry pairing a required non-optional
/// `expected_receipt_envelope_blake3` with a required `TrustedNodeCommitment` (used by CLI
/// `admit-linkset --trusted-commitments <FILE.json>`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrustedBundleCommitmentEntry {
    pub expected_receipt_envelope_blake3: String,
    pub node: TrustedNodeCommitment,
}

/// Authority provenance of a live `NodeReceiptAttestation`.
///
/// Offline JSON consistency checks have their own distinct type (`OfflineNodeReceiptConsistency`)
/// and can NEVER construct an `AttestationAuthority` or `NodeReceiptAttestation`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum AttestationAuthority {
    /// Verified in this process by a `noble-pcc` verifier (`InProcessVerifiedWitness`).
    InProcessVerified,
    /// Authenticated against a required consumer-trusted external commitment
    /// (`expected_receipt_envelope_blake3` + `TrustedNodeCommitment`).
    ConsumerTrustedCommitment,
}

/// Sealed in-process verification witness constructible ONLY inside `noble-pcc` verifier modules.
///
/// External callers cannot construct this type directly (private fields + `pub(crate)` constructors);
/// they must run an actual in-process `noble-pcc` verifier (`verify_*_in_process_for_linkset`).
#[derive(Clone, Debug)]
pub struct InProcessVerifiedWitness {
    receipt_json: serde_json::Value,
    _sealed: (),
}

impl InProcessVerifiedWitness {
    pub(crate) fn from_linked_receipt(
        receipt: &VerifyLinkedPccReceipt,
    ) -> Result<Self, LinksetError> {
        let receipt_json = serde_json::to_value(receipt).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed serializing in-process VerifyLinkedPccReceipt: {e}"),
            )
        })?;
        Ok(Self {
            receipt_json,
            _sealed: (),
        })
    }

    pub(crate) fn from_store_world_receipt(
        receipt: &VerifyStoreWorldPccReceipt,
    ) -> Result<Self, LinksetError> {
        let receipt_json = serde_json::to_value(receipt).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed serializing in-process VerifyStoreWorldPccReceipt: {e}"),
            )
        })?;
        Ok(Self {
            receipt_json,
            _sealed: (),
        })
    }

    pub(crate) fn from_leaf_receipt(receipt: &VerifyLeafPccReceipt) -> Result<Self, LinksetError> {
        let receipt_json = serde_json::to_value(receipt).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed serializing in-process VerifyLeafPccReceipt: {e}"),
            )
        })?;
        Ok(Self {
            receipt_json,
            _sealed: (),
        })
    }

    pub(crate) fn from_mem_receipt(receipt: &VerifyMemPccReceipt) -> Result<Self, LinksetError> {
        let receipt_json = serde_json::to_value(receipt).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed serializing in-process VerifyMemPccReceipt: {e}"),
            )
        })?;
        Ok(Self {
            receipt_json,
            _sealed: (),
        })
    }

    /// Deterministically derive the verifier-owned receipt contract (`"noble-linkset-receipt-contract/v1"`),
    /// receipt ABI (`"noble-linkset-receipt-abi/v1"`), verifier-derived receipt cert digest
    /// (`"noble-linkset-receipt-cert/v1"`, strictly distinct from canonical Layer-4 `"noble-impl-cert/v1"`),
    /// target fabric, proved ISA set, and System V ABI caller-saved clobbers directly from this
    /// in-process verified receipt (R19 P0 #1, R20 P2 #1, R21 P2 #1).
    pub fn derive_node_identity(
        &self,
        require_independent_kernel: bool,
    ) -> Result<DerivedInProcessNodeIdentity, LinksetError> {
        let parsed = verify_pcc_receipt_value(&self.receipt_json, require_independent_kernel)?;
        derive_in_process_node_identity_from_parsed(&parsed)
    }
}

/// Verified embedded callee metadata retained from `VerifyLinkedPccReceipt` (`pcc_linked.rs`)
/// and `VerifyStoreWorldPccReceipt` (`pcc_store_world.rs`) for bidirectional manifest-vs-receipt
/// dependency graph closure and embedded-child revocation (R21 P0-1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct VerifiedEmbeddedCallee {
    pub fn_name: String,
    pub code_blake3: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text_offset: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text_size_bytes: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) body_subranges: Vec<CodeBodySubrange>,
}

/// Internal verified receipt facts extracted strictly from an authenticated `noble-pcc` receipt.
///
/// **Never-Backfill Invariant (R18 P1 #1 / R19 P0-1, P1 #1–#4):**
/// `proved_stack_bound`, `proved_step_bound`, `proved_caller_step_bound`, `bounded_step_bound`,
/// `proof_scope`, `target_fabric`, `verified_artifact_bytes`, `receipt_proved_isa_required`, and
/// `embedded_callees` are populated EXCLUSIVELY from the inner verified PCC receipt and NEVER
/// backfilled from untrusted bundle claims! `proved_isa_required` is the union of
/// `receipt_proved_isa_required` and any envelope-committed ISA features (so stronger envelope ISA
/// claims are never dropped).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct VerifiedReceiptCore {
    impl_id: String,
    derived_impl_id: String,
    contract_id: String,
    abi_id: String,
    target_fabric: TargetFabric,
    artifact_blake3: String,
    code_blake3: String,
    verified_artifact_bytes: u64,
    ssa_blake3: String,
    #[serde(skip)]
    canonical_callee_ssa_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    behavioral_contract_blake3: Option<String>,
    stmt_blake3: String,
    semantics_blake3: String,
    impl_cert_blake3: String,
    receipt_envelope_blake3: String,
    receipt_schema: String,
    receipt_blake3: String,
    checker_id: String,
    tier: VerifyTier,
    verified: bool,
    independent_kernel_recheck: bool,
    #[serde(skip)]
    v2_release_receipt_validated: bool,
    trust_model: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_stack_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_caller_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bounded_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_scope: Option<ProofScope>,
    receipt_proved_isa_required: BTreeSet<String>,
    proved_isa_required: BTreeSet<String>,
    clobbers: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    embedded_callees: Vec<VerifiedEmbeddedCallee>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    verified_call_sites: Vec<VerifiedCallSiteInfo>,
    #[serde(skip)]
    origin: ReceiptVerificationOrigin,
}

/// Offline JSON consistency result for an unanchored `PccReceiptBundle` or raw receipt JSON.
///
/// **Compile-Time Authority Separation (R18 P0-1):**
/// - Offline JSON without an external consumer-trusted commitment or in-process verifier witness
///   CANNOT establish live admission (`admitted: true, certificate_bundles_verified: true`).
/// - Passing `OfflineNodeReceiptConsistency` to `check_locked_with_receipts` or
///   `authorize_now_with_receipts` is a **Rust compile error**; it can only be passed to
///   `check_locked_with_offline_bundles` / `authorize_now_with_offline_bundles`, which ALWAYS
///   report `admitted: false, certificate_bundles_verified: false, offline_receipt_consistency_ok: true`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OfflineNodeReceiptConsistency {
    #[serde(flatten)]
    core: VerifiedReceiptCore,
    #[serde(skip)]
    _sealed: (),
}

impl OfflineNodeReceiptConsistency {
    pub fn impl_id(&self) -> &str {
        &self.core.impl_id
    }

    pub fn derived_impl_id(&self) -> &str {
        &self.core.derived_impl_id
    }

    pub fn contract_id(&self) -> &str {
        &self.core.contract_id
    }

    pub fn abi_id(&self) -> &str {
        &self.core.abi_id
    }

    pub fn target_fabric(&self) -> TargetFabric {
        self.core.target_fabric
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.core.artifact_blake3
    }

    pub fn code_blake3(&self) -> &str {
        &self.core.code_blake3
    }

    pub fn verified_artifact_bytes(&self) -> u64 {
        self.core.verified_artifact_bytes
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.core.ssa_blake3
    }

    pub fn behavioral_contract_blake3(&self) -> Option<&str> {
        self.core.behavioral_contract_blake3.as_deref()
    }

    pub fn stmt_blake3(&self) -> &str {
        &self.core.stmt_blake3
    }

    pub fn semantics_blake3(&self) -> &str {
        &self.core.semantics_blake3
    }

    pub fn impl_cert_blake3(&self) -> &str {
        &self.core.impl_cert_blake3
    }

    pub fn receipt_envelope_blake3(&self) -> &str {
        &self.core.receipt_envelope_blake3
    }

    pub fn receipt_schema(&self) -> &str {
        &self.core.receipt_schema
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.core.receipt_blake3
    }

    pub fn checker_id(&self) -> &str {
        &self.core.checker_id
    }

    pub fn tier(&self) -> VerifyTier {
        self.core.tier
    }

    pub fn verified(&self) -> bool {
        self.core.verified
    }

    pub fn independent_kernel_recheck(&self) -> bool {
        self.core.independent_kernel_recheck
    }

    pub fn trust_model(&self) -> &str {
        &self.core.trust_model
    }

    pub fn proved_stack_bound(&self) -> Option<u64> {
        self.core.proved_stack_bound
    }

    pub fn proved_step_bound(&self) -> Option<u64> {
        self.core.proved_step_bound
    }

    pub fn proved_caller_step_bound(&self) -> Option<u64> {
        self.core.proved_caller_step_bound
    }

    pub fn bounded_step_bound(&self) -> Option<u64> {
        self.core.bounded_step_bound
    }

    pub fn proof_scope(&self) -> Option<&ProofScope> {
        self.core.proof_scope.as_ref()
    }

    pub fn proved_isa_required(&self) -> &BTreeSet<String> {
        &self.core.proved_isa_required
    }

    pub fn clobbers(&self) -> &[String] {
        &self.core.clobbers
    }

    #[cfg(test)]
    pub(crate) fn embedded_callees(&self) -> &[VerifiedEmbeddedCallee] {
        &self.core.embedded_callees
    }

    /// Check structural, digest, axiom, pin, and canonical leaf/ISA/resource consistency of an
    /// unanchored `PccReceiptBundle` JSON string.
    ///
    /// Returns `OfflineNodeReceiptConsistency` ONLY — NEVER a live `NodeReceiptAttestation`.
    pub fn verify_offline_receipt_bundle_json(
        bundle_json: &str,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        let bundle: PccReceiptBundle = serde_json::from_str(bundle_json).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("invalid PCC receipt bundle JSON: {e}"),
            )
        })?;
        Self::verify_offline_pcc_receipt_bundle(&bundle, require_independent_kernel)
    }

    /// Check offline consistency of an unanchored `PccReceiptBundle`.
    ///
    /// Returns `OfflineNodeReceiptConsistency` ONLY — NEVER a live `NodeReceiptAttestation`.
    pub fn verify_offline_pcc_receipt_bundle(
        bundle: &PccReceiptBundle,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        let core = verify_pcc_receipt_bundle_core(bundle, None, require_independent_kernel)?;
        Ok(Self { core, _sealed: () })
    }

    /// Check offline consistency of a raw `noble-pcc` verification receipt JSON against a
    /// `NodeReceiptBinding`.
    ///
    /// Returns `OfflineNodeReceiptConsistency` ONLY — NEVER a live `NodeReceiptAttestation`.
    pub fn verify_offline_receipt_json(
        receipt_json: &str,
        binding: &NodeReceiptBinding,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        let pcc_receipt: serde_json::Value = serde_json::from_str(receipt_json).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("invalid PCC verification receipt JSON: {e}"),
            )
        })?;
        let core =
            verify_pcc_receipt_value_with_binding(&pcc_receipt, binding, None, require_independent_kernel)?;
        Ok(Self { core, _sealed: () })
    }
}

/// Top-level convenience helper for offline JSON receipt-bundle consistency checking.
pub fn verify_offline_receipt_bundle_json(
    bundle_json: &str,
    require_independent_kernel: bool,
) -> Result<OfflineNodeReceiptConsistency, LinksetError> {
    OfflineNodeReceiptConsistency::verify_offline_receipt_bundle_json(
        bundle_json,
        require_independent_kernel,
    )
}

/// Top-level convenience helper for offline raw PCC receipt JSON consistency checking.
pub fn verify_offline_receipt_json(
    receipt_json: &str,
    binding: &NodeReceiptBinding,
    require_independent_kernel: bool,
) -> Result<OfflineNodeReceiptConsistency, LinksetError> {
    OfflineNodeReceiptConsistency::verify_offline_receipt_json(
        receipt_json,
        binding,
        require_independent_kernel,
    )
}

/// Inputs for minting a live [`NodeReceiptAttestation`] directly from sealed in-process v2
/// triple-kernel [`ReleaseEvidence`] + [`ReleaseReceipt`] (zero legacy `Deserialize` adapters,
/// zero fabricated boolean fields).
pub(crate) struct LiveReleaseEvidenceAttestationInput<'a> {
    pub(crate) impl_id: &'a str,
    pub(crate) evidence: &'a ReleaseEvidence,
    pub(crate) receipt: &'a ReleaseReceipt,
    pub(crate) artifact_bytes: &'a [u8],
    pub(crate) caller_len: usize,
    pub(crate) proved_stack_bound: u64,
    pub(crate) embedded_callees: Vec<VerifiedEmbeddedCallee>,
    pub(crate) call_sites: Vec<VerifiedCallSiteInfo>,
}

/// Cryptographically validated PCC receipt attestation authorized for **live linkset admission**
/// (`admitted: true, certificate_bundles_verified: true`).
///
/// **Make Invalid States Unrepresentable (`AGENTS.md §3`, R18 P0-1):**
/// - All fields are private and `Deserialize` is intentionally NOT implemented.
/// - Can ONLY be constructed via:
///   1. `NodeReceiptAttestation::from_in_process_verified` (requiring a `pub(crate)`-constructible
///      `InProcessVerifiedWitness` from an in-process `noble-pcc` verifier), OR
///   2. `NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json` /
///      `verify_from_trusted_commitment_bundle` (requiring a REQUIRED non-optional consumer-pinned
///      `expected_receipt_envelope_blake3: &str` AND `expected_node_binding: &TrustedNodeCommitment`).
/// - Unanchored offline JSON bundles CANNOT construct a `NodeReceiptAttestation`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NodeReceiptAttestation {
    #[serde(flatten)]
    core: VerifiedReceiptCore,
    authority: AttestationAuthority,
    #[serde(skip)]
    _sealed: (),
}

impl NodeReceiptAttestation {
    pub fn impl_id(&self) -> &str {
        &self.core.impl_id
    }

    pub fn derived_impl_id(&self) -> &str {
        &self.core.derived_impl_id
    }

    pub fn contract_id(&self) -> &str {
        &self.core.contract_id
    }

    pub fn abi_id(&self) -> &str {
        &self.core.abi_id
    }

    pub fn target_fabric(&self) -> TargetFabric {
        self.core.target_fabric
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.core.artifact_blake3
    }

    pub fn code_blake3(&self) -> &str {
        &self.core.code_blake3
    }

    pub fn verified_artifact_bytes(&self) -> u64 {
        self.core.verified_artifact_bytes
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.core.ssa_blake3
    }

    pub fn behavioral_contract_blake3(&self) -> Option<&str> {
        self.core.behavioral_contract_blake3.as_deref()
    }

    pub fn stmt_blake3(&self) -> &str {
        &self.core.stmt_blake3
    }

    pub fn semantics_blake3(&self) -> &str {
        &self.core.semantics_blake3
    }

    pub fn impl_cert_blake3(&self) -> &str {
        &self.core.impl_cert_blake3
    }

    pub fn receipt_envelope_blake3(&self) -> &str {
        &self.core.receipt_envelope_blake3
    }

    pub fn receipt_schema(&self) -> &str {
        &self.core.receipt_schema
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.core.receipt_blake3
    }

    pub fn checker_id(&self) -> &str {
        &self.core.checker_id
    }

    pub fn tier(&self) -> VerifyTier {
        self.core.tier
    }

    pub fn verified(&self) -> bool {
        self.core.verified
    }

    pub fn independent_kernel_recheck(&self) -> bool {
        self.core.independent_kernel_recheck
    }

    pub fn trust_model(&self) -> &str {
        &self.core.trust_model
    }

    pub fn proved_stack_bound(&self) -> Option<u64> {
        self.core.proved_stack_bound
    }

    pub fn proved_step_bound(&self) -> Option<u64> {
        self.core.proved_step_bound
    }

    pub fn proved_caller_step_bound(&self) -> Option<u64> {
        self.core.proved_caller_step_bound
    }

    pub fn bounded_step_bound(&self) -> Option<u64> {
        self.core.bounded_step_bound
    }

    pub fn proof_scope(&self) -> Option<&ProofScope> {
        self.core.proof_scope.as_ref()
    }

    pub fn proved_isa_required(&self) -> &BTreeSet<String> {
        &self.core.proved_isa_required
    }

    pub fn clobbers(&self) -> &[String] {
        &self.core.clobbers
    }

    #[cfg(test)]
    pub(crate) fn embedded_callees(&self) -> &[VerifiedEmbeddedCallee] {
        &self.core.embedded_callees
    }

    #[cfg(test)]
    pub(crate) fn verified_call_sites(&self) -> &[VerifiedCallSiteInfo] {
        &self.core.verified_call_sites
    }

    pub fn authority(&self) -> AttestationAuthority {
        self.authority
    }

    /// Construct a live `NodeReceiptAttestation` from an in-process `noble-pcc` verifier witness
    /// (`InProcessVerifiedWitness`, constructible ONLY inside `noble-pcc`).
    ///
    /// **R19 P0 #1 Verifier-Owned Identity Authentication:**
    /// Never trusts arbitrary caller-supplied `contract_id`, `abi_id`, `impl_cert_blake3`, or
    /// `clobbers`: derives canonical verifier-owned identity deterministically from the proved
    /// receipt's cryptographic digests (`ssa_blake3`, `stmt_blake3`, `semantics_blake3`,
    /// `artifact_blake3`, `target_fabric`, `proved_stack_bound`, `proved_isa_required`, and
    /// System V x86_64 ABI caller-saved clobbers) and rejects ANY mismatch fail-closed with
    /// `E_LINKSET_BINDING_MISMATCH` (or `E_LINKSET_TARGET_FABRIC_MISMATCH`).
    pub fn from_in_process_verified(
        witness: InProcessVerifiedWitness,
        binding: &NodeReceiptBinding,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        let InProcessVerifiedWitness {
            receipt_json,
            _sealed: (),
        } = witness;
        let parsed = verify_pcc_receipt_value(&receipt_json, require_independent_kernel)?;
        let derived = derive_in_process_node_identity_from_parsed(&parsed)?;
        if binding.target_fabric != derived.target_fabric {
            return Err(LinksetError::new(
                E_LINKSET_TARGET_FABRIC_MISMATCH,
                format!(
                    "in-process node `{}` binding target_fabric `{}` != verified receipt target_fabric `{}`",
                    binding.impl_id,
                    binding.target_fabric.as_str(),
                    derived.target_fabric.as_str()
                ),
            ));
        }
        let mut canon_binding_clobbers = binding.clobbers.clone();
        canon_binding_clobbers.sort();
        canon_binding_clobbers.dedup();
        if binding.contract_id != derived.contract_id
            || binding.abi_id != derived.abi_id
            || binding.impl_cert_blake3 != derived.impl_cert_blake3
            || canon_binding_clobbers != derived.clobbers
        {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "in-process node `{}` caller-supplied binding (contract_id=`{}`, abi_id=`{}`, impl_cert_blake3=`{}`, clobbers={:?}) disagrees with verifier-derived receipt identity (contract_id=`{}`, abi_id=`{}`, impl_cert_blake3=`{}`, clobbers={:?})",
                    binding.impl_id,
                    binding.contract_id,
                    binding.abi_id,
                    binding.impl_cert_blake3,
                    canon_binding_clobbers,
                    derived.contract_id,
                    derived.abi_id,
                    derived.impl_cert_blake3,
                    derived.clobbers
                ),
            ));
        }
        let core = verify_pcc_receipt_value_with_binding_origin(
            &receipt_json,
            binding,
            None,
            require_independent_kernel,
            ReceiptVerificationOrigin::InProcess,
        )?;
        let rederived = derive_in_process_node_identity(&core)?;
        if rederived != derived {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "in-process node `{}` internal derived identity invariant check failed",
                    binding.impl_id
                ),
            ));
        }
        Ok(Self {
            core,
            authority: AttestationAuthority::InProcessVerified,
            _sealed: (),
        })
    }

    /// Construct a live [`NodeReceiptAttestation`] directly from sealed in-process v2 triple-kernel
    /// [`ReleaseEvidence`] and [`ReleaseReceipt`] — ZERO legacy `VerifyStoreWorldPccReceipt`
    /// adapters, ZERO `Deserialize` structs, ZERO fabricated booleans, and ZERO `..` wildcards.
    pub(crate) fn from_live_release_evidence(
        input: LiveReleaseEvidenceAttestationInput<'_>,
    ) -> Result<Self, LinksetError> {
        let LiveReleaseEvidenceAttestationInput {
            impl_id,
            evidence,
            receipt,
            artifact_bytes,
            caller_len,
            proved_stack_bound,
            embedded_callees,
            call_sites,
        } = input;

        if impl_id.trim().is_empty() {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                "from_live_release_evidence requires non-empty impl_id",
            ));
        }
        if artifact_bytes.is_empty() {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!("live release node `{impl_id}` has empty artifact_bytes"),
            ));
        }
        let Some(ev_stack_bound) = evidence.certified_max_stack_bytes() else {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "live release node `{impl_id}` ReleaseEvidence lacks structurally certified_max_stack_bytes"
                ),
            ));
        };
        if ev_stack_bound == 0 || ev_stack_bound % 8 != 0 {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "live release node `{impl_id}` ReleaseEvidence has invalid certified_max_stack_bytes {ev_stack_bound}"
                ),
            ));
        }
        if proved_stack_bound != ev_stack_bound {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "live release node `{impl_id}` caller proved_stack_bound {proved_stack_bound} != ReleaseEvidence.certified_max_stack_bytes {ev_stack_bound}"
                ),
            ));
        }

        let raw_art_hash = *blake3::hash(artifact_bytes).as_bytes();
        if raw_art_hash != *evidence.artifact_blake3() {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "live release node `{impl_id}` artifact_bytes BLAKE3 disagrees with ReleaseEvidence.artifact_blake3"
                ),
            ));
        }
        if evidence.trust_model() != RELEASE_TRUST_MODEL
            || evidence.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES
            || evidence.con_ron_declarations_checked() == 0
            || receipt.schema() != RELEASE_RECEIPT_SCHEMA
        {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "live release node `{impl_id}` lacks required triple-kernel v2 release provenance"
                ),
            ));
        }
        for ax in evidence.axioms() {
            if !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "live release node `{impl_id}` carries forbidden axiom `{ax}`"
                    ),
                ));
            }
        }

        let rec_json = serde_json::to_string(receipt).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed serializing live v2 ReleaseReceipt for `{impl_id}`: {e}"),
            )
        })?;
        let untrusted: UntrustedReceipt = serde_json::from_str(&rec_json).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("failed parsing live v2 ReleaseReceipt for `{impl_id}`: {e}"),
            )
        })?;
        let reval = untrusted
            .revalidate_against(
                &ReleasePolicy::pinned_435(),
                *evidence.artifact_blake3(),
                *evidence.claim_id(),
            )
            .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, e.to_string()))?;
        if reval.trust_model() != RELEASE_TRUST_MODEL
            || reval.subject_kind() != evidence.subject().kind_tag()
            || reval.receipt_blake3() != receipt.receipt_blake3()
        {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "live v2 ReleaseReceipt for `{impl_id}` disagreed with ReleaseEvidence after revalidation"
                ),
            ));
        }

        let hex32 = |b: &[u8; 32]| blake3::Hash::from_bytes(*b).to_hex().to_string();
        let (receipt_kind, fn_name, ssa_hex, stmt_hex, semantics_hex) = match evidence.subject() {
            Subject::StoreWorld {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                if elf_text_blake3 != &raw_art_hash {
                    return Err(LinksetError::new(
                        E_LINKSET_RECEIPT_MISMATCH,
                        format!(
                            "live StoreWorld node `{impl_id}` Subject.elf_text_blake3 disagrees with artifact_bytes"
                        ),
                    ));
                }
                let expected_closure =
                    ApprovedSourceClosure::StoreWorld.pinned_source_closure_blake3();
                if reval.source_closure_blake3() != expected_closure {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "live StoreWorld node `{impl_id}` source_closure_blake3 `{}` != pinned `{expected_closure}`",
                            reval.source_closure_blake3()
                        ),
                    ));
                }
                (
                    "ReleaseEvidence::StoreWorld",
                    fn_name.as_str(),
                    hex32(ssa_blake3),
                    hex32(stmt_blake3),
                    expected_closure.to_string(),
                )
            }
            Subject::ComposedNvmeAuthE2E {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                connected_theorem,
                callee_count,
            } => {
                if elf_text_blake3 != &raw_art_hash {
                    return Err(LinksetError::new(
                        E_LINKSET_RECEIPT_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthE2E node `{impl_id}` Subject.elf_text_blake3 disagrees with artifact_bytes"
                        ),
                    ));
                }
                if connected_theorem != COMPOSED_NVME_AUTH_E2E_THEOREM {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "live ComposedNvmeAuthE2E node `{impl_id}` theorem `{connected_theorem}` != `{COMPOSED_NVME_AUTH_E2E_THEOREM}`"
                        ),
                    ));
                }
                if ev_stack_bound != 1112 {
                    return Err(LinksetError::new(
                        E_LINKSET_BINDING_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthE2E node `{impl_id}` certified_max_stack_bytes {ev_stack_bound} != 1112"
                        ),
                    ));
                }
                if embedded_callees.len() != *callee_count {
                    return Err(LinksetError::new(
                        E_LINKSET_CALL_SITE_COUNT_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthE2E node `{impl_id}` embedded_callees.len() {} != Subject.callee_count {}",
                            embedded_callees.len(),
                            callee_count
                        ),
                    ));
                }
                let expected_closure =
                    ApprovedSourceClosure::ComposedNvmeAuthE2E.pinned_source_closure_blake3();
                if reval.source_closure_blake3() != expected_closure {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "live ComposedNvmeAuthE2E node `{impl_id}` source_closure_blake3 `{}` != pinned `{expected_closure}`",
                            reval.source_closure_blake3()
                        ),
                    ));
                }
                (
                    "ReleaseEvidence::ComposedNvmeAuthE2E",
                    fn_name.as_str(),
                    hex32(ssa_blake3),
                    hex32(stmt_blake3),
                    expected_closure.to_string(),
                )
            }
            Subject::ComposedNvmeAuthParametric {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                cand_nvme_ssa_blake3,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3,
                cand_nvme_stack_bytes,
                root_peak_stack_bytes,
                connected_theorem,
                callee_count,
            } => {
                if elf_text_blake3 != &raw_art_hash {
                    return Err(LinksetError::new(
                        E_LINKSET_RECEIPT_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` Subject.elf_text_blake3 disagrees with artifact_bytes"
                        ),
                    ));
                }
                if connected_theorem != COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` theorem `{connected_theorem}` != `{COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM}`"
                        ),
                    ));
                }
                let expected_peak =
                    COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES as u64
                        + (COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES as u64)
                            .max(*cand_nvme_stack_bytes);
                if *cand_nvme_stack_bytes == 0
                    || *cand_nvme_stack_bytes % 8 != 0
                    || *cand_nvme_stack_bytes
                        > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES as u64
                    || *root_peak_stack_bytes != expected_peak
                    || *root_peak_stack_bytes > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64
                    || ev_stack_bound != *root_peak_stack_bytes
                {
                    return Err(LinksetError::new(
                        E_LINKSET_BINDING_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` dynamic stack bound invalid (cand_stack={cand_nvme_stack_bytes}, root_peak={root_peak_stack_bytes}, expected_peak={expected_peak}, certified={ev_stack_bound})"
                        ),
                    ));
                }
                if embedded_callees.len() != *callee_count || embedded_callees.len() != 4 {
                    return Err(LinksetError::new(
                        E_LINKSET_CALL_SITE_COUNT_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` embedded_callees.len() {} != Subject.callee_count {} (required 4)",
                            embedded_callees.len(),
                            callee_count
                        ),
                    ));
                }
                let child3 = &embedded_callees[3];
                let expected_c3_code = hex32(cand_nvme_bytes_blake3);
                let expected_c3_ssa = hex32(cand_nvme_ssa_blake3);
                if child3.text_offset != Some(COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64)
                    || child3.code_blake3 != expected_c3_code
                    || child3.ssa_blake3 != expected_c3_ssa
                {
                    return Err(LinksetError::new(
                        E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` Child 3 embedded descriptor (off={:?}, code={}, ssa={}) disagrees with Subject (off={}, code={expected_c3_code}, ssa={expected_c3_ssa})",
                            child3.text_offset,
                            child3.code_blake3,
                            child3.ssa_blake3,
                            COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
                        ),
                    ));
                }
                let expected_closure =
                    ApprovedSourceClosure::ComposedNvmeAuthParametric.pinned_source_closure_blake3();
                if reval.source_closure_blake3() != expected_closure {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "live ComposedNvmeAuthParametric node `{impl_id}` source_closure_blake3 `{}` != pinned `{expected_closure}`",
                            reval.source_closure_blake3()
                        ),
                    ));
                }
                (
                    "ReleaseEvidence::ComposedNvmeAuthParametric",
                    fn_name.as_str(),
                    hex32(ssa_blake3),
                    hex32(stmt_blake3),
                    expected_closure.to_string(),
                )
            }
            Subject::Leaf {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            }
            | Subject::Linked {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                callee_count: _,
            }
            | Subject::StoreWorldConnectedNvme {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            }
            | Subject::GpuConnectedE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            }
            | Subject::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            }
            | Subject::StoreWorldRegallocLinked {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                callee_count: _,
            }
            | Subject::TransitionSpec {
                spec_name: _,
                spec_blake3: _,
                stmt_blake3: _,
            } => {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "from_live_release_evidence does not support subject kind `{}` for node `{impl_id}`",
                        evidence.subject().kind_tag()
                    ),
                ));
            }
        };

        validate_embedded_callee_geometry(
            receipt_kind,
            fn_name,
            caller_len,
            artifact_bytes,
            &embedded_callees,
        )?;
        let validated_call_sites = validate_receipt_call_sites(
            receipt_kind,
            fn_name,
            &call_sites,
            &embedded_callees,
            false,
        )?;

        let code_blake3 = hex32(&raw_art_hash);
        let proved_isa_required: BTreeSet<String> = BTreeSet::new();
        let derived = derive_in_process_node_identity_from_inputs(VerifierIdentityInputs {
            ssa_blake3: &ssa_hex,
            stmt_blake3: &stmt_hex,
            semantics_blake3: &semantics_hex,
            artifact_blake3: &code_blake3,
            target_fabric: TargetFabric::X86_64,
            proved_stack_bound: Some(ev_stack_bound),
            proved_step_bound: None,
            proved_isa_required: &proved_isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1,
            tier: VerifyTier::T1NativeBytes,
        })?;

        let binding = NodeReceiptBinding {
            impl_id: impl_id.to_string(),
            contract_id: derived.contract_id.clone(),
            abi_id: derived.abi_id.clone(),
            target_fabric: derived.target_fabric,
            expected_artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: derived.impl_cert_blake3.clone(),
            isa_required: derived.isa_required.clone(),
            max_stack_bytes: ev_stack_bound,
            clobbers: derived.clobbers.clone(),
            step_grade: None,
        };
        let receipt_envelope_blake3 = compute_receipt_envelope_blake3(
            &binding,
            &code_blake3,
            receipt.schema(),
            receipt.receipt_blake3(),
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )?;

        let core = VerifiedReceiptCore {
            impl_id: impl_id.to_string(),
            derived_impl_id: derived.derived_impl_id.clone(),
            contract_id: derived.contract_id.clone(),
            abi_id: derived.abi_id.clone(),
            target_fabric: derived.target_fabric,
            artifact_blake3: code_blake3.clone(),
            code_blake3,
            verified_artifact_bytes: artifact_bytes.len() as u64,
            ssa_blake3: ssa_hex,
            canonical_callee_ssa_blake3: None,
            behavioral_contract_blake3: None,
            stmt_blake3: stmt_hex,
            semantics_blake3: semantics_hex,
            impl_cert_blake3: derived.impl_cert_blake3.clone(),
            receipt_envelope_blake3,
            receipt_schema: receipt.schema().to_string(),
            receipt_blake3: receipt.receipt_blake3().to_string(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            tier: VerifyTier::T1NativeBytes,
            verified: true,
            independent_kernel_recheck: true,
            v2_release_receipt_validated: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            proved_stack_bound: Some(ev_stack_bound),
            proved_step_bound: None,
            proved_caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            receipt_proved_isa_required: proved_isa_required.clone(),
            proved_isa_required,
            clobbers: derived.clobbers.clone(),
            embedded_callees,
            verified_call_sites: validated_call_sites,
            origin: ReceiptVerificationOrigin::InProcess,
        };
        let rederived = derive_in_process_node_identity(&core)?;
        if rederived != derived {
            return Err(LinksetError::new(
                E_LINKSET_BINDING_MISMATCH,
                format!(
                    "live release node `{impl_id}` internal derived identity invariant check failed"
                ),
            ));
        }

        Ok(Self {
            core,
            authority: AttestationAuthority::InProcessVerified,
            _sealed: (),
        })
    }

    /// Authenticate a `PccReceiptBundle` JSON string against a REQUIRED consumer-trusted external
    /// commitment (`expected_receipt_envelope_blake3: &str` AND `expected_node_binding:
    /// &TrustedNodeCommitment`) into a live `NodeReceiptAttestation`.
    pub fn verify_from_trusted_commitment_bundle_json(
        bundle_json: &str,
        expected_receipt_envelope_blake3: &str,
        expected_node_binding: &TrustedNodeCommitment,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        let bundle: PccReceiptBundle = serde_json::from_str(bundle_json).map_err(|e| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("invalid PCC receipt bundle JSON: {e}"),
            )
        })?;
        Self::verify_from_trusted_commitment_bundle(
            &bundle,
            expected_receipt_envelope_blake3,
            expected_node_binding,
            require_independent_kernel,
        )
    }

    /// Authenticate a `PccReceiptBundle` against a REQUIRED consumer-trusted external commitment
    /// (`expected_receipt_envelope_blake3: &str` AND `expected_node_binding:
    /// &TrustedNodeCommitment`) into a live `NodeReceiptAttestation`.
    pub fn verify_from_trusted_commitment_bundle(
        bundle: &PccReceiptBundle,
        expected_receipt_envelope_blake3: &str,
        expected_node_binding: &TrustedNodeCommitment,
        require_independent_kernel: bool,
    ) -> Result<Self, LinksetError> {
        validate_non_placeholder_digest_linkset(
            expected_receipt_envelope_blake3,
            "expected_receipt_envelope_blake3",
        )?;
        let TrustedNodeCommitment {
            impl_id: exp_impl_id,
            contract_id: exp_contract_id,
            abi_id: exp_abi_id,
            artifact_blake3: exp_artifact_blake3,
        } = expected_node_binding;
        if exp_impl_id.trim().is_empty()
            || exp_contract_id.trim().is_empty()
            || exp_abi_id.trim().is_empty()
        {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                "TrustedNodeCommitment requires non-empty impl_id, contract_id, and abi_id",
            ));
        }
        validate_non_placeholder_digest_linkset(
            exp_artifact_blake3,
            "expected_node_binding.artifact_blake3",
        )?;

        if bundle.impl_id != *exp_impl_id
            || bundle.contract_id != *exp_contract_id
            || bundle.abi_id != *exp_abi_id
            || bundle.artifact_blake3 != *exp_artifact_blake3
        {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "bundle node binding ({}, {}, {}, {}) disagrees with consumer TrustedNodeCommitment ({exp_impl_id}, {exp_contract_id}, {exp_abi_id}, {exp_artifact_blake3})",
                    bundle.impl_id, bundle.contract_id, bundle.abi_id, bundle.artifact_blake3
                ),
            ));
        }

        if bundle.receipt_envelope_blake3 != expected_receipt_envelope_blake3 {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "bundle receipt_envelope_blake3 `{}` != consumer-trusted expected `{expected_receipt_envelope_blake3}`",
                    bundle.receipt_envelope_blake3
                ),
            ));
        }

        let core = verify_pcc_receipt_bundle_core(
            bundle,
            Some(expected_receipt_envelope_blake3),
            require_independent_kernel,
        )?;
        Ok(Self {
            core,
            authority: AttestationAuthority::ConsumerTrustedCommitment,
            _sealed: (),
        })
    }
}

/// Run `verify-linked-pcc` in-process and bind the freshly verified receipt into a live
/// `NodeReceiptAttestation` via `InProcessVerifiedWitness`.
pub fn verify_linked_in_process_for_linkset(
    args: &VerifyLinkedPccArgs,
    target_profile: TargetIsaProfile,
    binding: &NodeReceiptBinding,
) -> Result<NodeReceiptAttestation, LinksetError> {
    let receipt = run_verify_linked_pcc_with_profile(args, target_profile)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, format!("{}: {}", e.code, e.message)))?;
    let witness = InProcessVerifiedWitness::from_linked_receipt(&receipt)?;
    NodeReceiptAttestation::from_in_process_verified(witness, binding, args.independent_kernel)
}

/// Run `verify-store-world-pcc` in-process and bind the freshly verified receipt into a live
/// `NodeReceiptAttestation` via `InProcessVerifiedWitness`.
pub fn verify_store_world_in_process_for_linkset(
    args: &VerifyStoreWorldPccArgs,
    binding: &NodeReceiptBinding,
) -> Result<NodeReceiptAttestation, LinksetError> {
    let receipt = run_verify_store_world_pcc(args)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, format!("{}: {}", e.code, e.message)))?;
    let witness = InProcessVerifiedWitness::from_store_world_receipt(&receipt)?;
    NodeReceiptAttestation::from_in_process_verified(witness, binding, args.independent_kernel)
}

/// Run `verify-leaf-pcc` in-process and bind the freshly verified receipt into a live
/// `NodeReceiptAttestation` via `InProcessVerifiedWitness`.
pub fn verify_leaf_in_process_for_linkset(
    args: &VerifyLeafPccArgs,
    binding: &NodeReceiptBinding,
) -> Result<NodeReceiptAttestation, LinksetError> {
    let receipt = run_verify_leaf_pcc(args)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, format!("{}: {}", e.code, e.message)))?;
    let witness = InProcessVerifiedWitness::from_leaf_receipt(&receipt)?;
    NodeReceiptAttestation::from_in_process_verified(witness, binding, args.independent_kernel)
}

/// Run `verify-mem-pcc` in-process and bind the freshly verified receipt into a live
/// `NodeReceiptAttestation` via `InProcessVerifiedWitness`.
pub fn verify_mem_in_process_for_linkset(
    args: &VerifyMemPccArgs,
    binding: &NodeReceiptBinding,
) -> Result<NodeReceiptAttestation, LinksetError> {
    let receipt = run_verify_mem_pcc(args)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, format!("{}: {}", e.error.code, e.error.message)))?;
    let witness = InProcessVerifiedWitness::from_mem_receipt(&receipt)?;
    NodeReceiptAttestation::from_in_process_verified(witness, binding, args.independent_kernel)
}

fn verify_tier_to_identity_tier(tier: VerifyTier) -> noble_ssa::identity::VerificationTier {
    match tier {
        VerifyTier::T1NativeBytes => noble_ssa::identity::VerificationTier::T1NativeBytes,
        VerifyTier::T1RtlHardware => noble_ssa::identity::VerificationTier::T1RtlHardware,
        VerifyTier::T2PortableBytecode => noble_ssa::identity::VerificationTier::T2PortableBytecode,
        VerifyTier::T3AccelIr => noble_ssa::identity::VerificationTier::T3AccelIr,
    }
}

fn canonical_abi_clobbers_for_fabric(
    target_fabric: TargetFabric,
    proved_isa_required: &BTreeSet<String>,
) -> Result<(&'static str, Vec<String>), LinksetError> {
    match target_fabric {
        TargetFabric::X86_64 => Ok((
            "sysv_amd64",
            derive_sysv_x86_64_clobbers(proved_isa_required),
        )),
        other => Err(LinksetError::new(
            E_LINKSET_TARGET_FABRIC_MISMATCH,
            format!(
                "in-process verifier identity derivation unsupported for target_fabric `{}`",
                other.as_str()
            ),
        )),
    }
}

struct VerifierIdentityInputs<'a> {
    ssa_blake3: &'a str,
    stmt_blake3: &'a str,
    semantics_blake3: &'a str,
    artifact_blake3: &'a str,
    target_fabric: TargetFabric,
    proved_stack_bound: Option<u64>,
    proved_step_bound: Option<u64>,
    proved_isa_required: &'a BTreeSet<String>,
    checker_id: &'a str,
    tier: VerifyTier,
}

fn derive_in_process_node_identity_from_inputs(
    inputs: VerifierIdentityInputs<'_>,
) -> Result<DerivedInProcessNodeIdentity, LinksetError> {
    let VerifierIdentityInputs {
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        artifact_blake3,
        target_fabric,
        proved_stack_bound,
        proved_step_bound,
        proved_isa_required,
        checker_id,
        tier,
    } = inputs;

    let (calling_conv, clobbers) =
        canonical_abi_clobbers_for_fabric(target_fabric, proved_isa_required)?;
    let isa_required: Vec<String> = proved_isa_required.iter().cloned().collect();

    #[derive(Serialize)]
    struct DerivedContractPayload<'a> {
        ssa_blake3: &'a str,
        stmt_blake3: &'a str,
        semantics_blake3: &'a str,
        #[serde(skip_serializing_if = "Option::is_none")]
        proved_step_bound: Option<u64>,
    }
    let contract_payload = DerivedContractPayload {
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        proved_step_bound,
    };
    let contract_bytes = canonical_json_bytes(&contract_payload).map_err(|e| {
        LinksetError::new(
            E_LINKSET_BINDING_MISMATCH,
            format!("failed canonicalizing derived contract payload: {e}"),
        )
    })?;
    let contract_id = blake3_domain(PCC_RECEIPT_CONTRACT_DOMAIN, &contract_bytes);

    #[derive(Serialize)]
    struct DerivedAbiPayload<'a> {
        contract_id: &'a str,
        target_fabric: TargetFabric,
        calling_conv: &'a str,
        #[serde(skip_serializing_if = "Option::is_none")]
        max_stack_bytes: Option<u64>,
        allowed_clobbers: &'a [String],
    }
    let abi_payload = DerivedAbiPayload {
        contract_id: &contract_id,
        target_fabric,
        calling_conv,
        max_stack_bytes: proved_stack_bound,
        allowed_clobbers: &clobbers,
    };
    let abi_bytes = canonical_json_bytes(&abi_payload).map_err(|e| {
        LinksetError::new(
            E_LINKSET_BINDING_MISMATCH,
            format!("failed canonicalizing derived ABI payload: {e}"),
        )
    })?;
    let abi_id = blake3_domain(PCC_RECEIPT_ABI_DOMAIN, &abi_bytes);

    #[derive(Serialize)]
    struct DerivedCertPayload<'a> {
        abi_id: &'a str,
        artifact_blake3: &'a str,
        core_sem_id: &'a str,
        target_sem_id: &'a str,
        checker_id: &'a str,
        verification_tier: noble_ssa::identity::VerificationTier,
        isa_required: &'a [String],
        target: &'a str,
    }
    let cert_payload = DerivedCertPayload {
        abi_id: &abi_id,
        artifact_blake3,
        core_sem_id: semantics_blake3,
        target_sem_id: semantics_blake3,
        checker_id,
        verification_tier: verify_tier_to_identity_tier(tier),
        isa_required: &isa_required,
        target: target_fabric.as_str(),
    };
    let cert_bytes = canonical_json_bytes(&cert_payload).map_err(|e| {
        LinksetError::new(
            E_LINKSET_BINDING_MISMATCH,
            format!("failed canonicalizing derived receipt cert payload: {e}"),
        )
    })?;
    let impl_cert_blake3 = blake3_domain(PCC_RECEIPT_CERT_DOMAIN, &cert_bytes);

    #[derive(Serialize)]
    struct DerivedImplIdPayload<'a> {
        contract_id: &'a str,
        abi_id: &'a str,
        impl_cert_blake3: &'a str,
        artifact_blake3: &'a str,
        ssa_blake3: &'a str,
        stmt_blake3: &'a str,
        semantics_blake3: &'a str,
    }
    let impl_id_payload = DerivedImplIdPayload {
        contract_id: &contract_id,
        abi_id: &abi_id,
        impl_cert_blake3: &impl_cert_blake3,
        artifact_blake3,
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
    };
    let impl_id_bytes = canonical_json_bytes(&impl_id_payload).map_err(|e| {
        LinksetError::new(
            E_LINKSET_BINDING_MISMATCH,
            format!("failed canonicalizing derived impl identity payload: {e}"),
        )
    })?;
    let derived_impl_id = blake3_domain(PCC_RECEIPT_DERIVED_IMPL_DOMAIN, &impl_id_bytes);

    Ok(DerivedInProcessNodeIdentity {
        derived_impl_id,
        contract_id,
        abi_id,
        impl_cert_blake3,
        target_fabric,
        isa_required,
        clobbers,
    })
}

fn derive_in_process_node_identity_from_parsed(
    parsed: &ParsedVerifiedPccReceipt,
) -> Result<DerivedInProcessNodeIdentity, LinksetError> {
    derive_in_process_node_identity_from_inputs(VerifierIdentityInputs {
        ssa_blake3: &parsed.ssa_blake3,
        stmt_blake3: &parsed.stmt_blake3,
        semantics_blake3: &parsed.semantics_blake3,
        artifact_blake3: &parsed.code_blake3,
        target_fabric: parsed.target_fabric,
        proved_stack_bound: parsed.proved_stack_bound,
        proved_step_bound: parsed.proved_step_bound,
        proved_isa_required: &parsed.proved_isa_required,
        checker_id: PCC_CHECKER_ID_LEAN435_V1,
        tier: VerifyTier::T1NativeBytes,
    })
}

/// Deterministic verifier-owned identity derivation from a `VerifiedReceiptCore`'s proved
/// cryptographic digests ONLY (never reading caller-supplied `contract_id`, `abi_id`,
/// `impl_cert_blake3`, or `clobbers`; R19 P0 #1, R20 P1 #1/#2, R20 P2 #1).
fn derive_in_process_node_identity(
    core: &VerifiedReceiptCore,
) -> Result<DerivedInProcessNodeIdentity, LinksetError> {
    let VerifiedReceiptCore {
        impl_id: _,
        derived_impl_id: _,
        contract_id: _,
        abi_id: _,
        target_fabric,
        artifact_blake3: _,
        code_blake3,
        verified_artifact_bytes: _,
        ssa_blake3,
        canonical_callee_ssa_blake3: _,
        behavioral_contract_blake3: _,
        stmt_blake3,
        semantics_blake3,
        impl_cert_blake3: _,
        receipt_envelope_blake3: _,
        receipt_schema: _,
        receipt_blake3: _,
        checker_id,
        tier,
        verified: _,
        independent_kernel_recheck: _,
        v2_release_receipt_validated: _,
        trust_model: _,
        proved_stack_bound,
        proved_step_bound,
        proved_caller_step_bound: _,
        bounded_step_bound: _,
        proof_scope: _,
        receipt_proved_isa_required,
        proved_isa_required: _,
        clobbers: _,
        embedded_callees: _,
        verified_call_sites: _,
        origin: _,
    } = core;

    derive_in_process_node_identity_from_inputs(VerifierIdentityInputs {
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        artifact_blake3: code_blake3,
        target_fabric: *target_fabric,
        proved_stack_bound: *proved_stack_bound,
        proved_step_bound: *proved_step_bound,
        proved_isa_required: receipt_proved_isa_required,
        checker_id,
        tier: *tier,
    })
}

/// Canonical domain-separated BLAKE3 digest (`noble-pcc-receipt/v1`) of a `noble-pcc` receipt JSON.
pub fn compute_pcc_receipt_blake3(pcc_receipt: &serde_json::Value) -> Result<String, LinksetError> {
    let bytes = canonical_json_bytes(pcc_receipt).map_err(|e| {
        LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!("failed canonicalizing PCC receipt JSON: {e}"),
        )
    })?;
    Ok(blake3_domain(PCC_RECEIPT_CANON_DOMAIN, &bytes))
}

/// Canonical domain-separated `noble-linkset-receipt-envelope/v1` commitment binding a linkset
/// node's metadata AND canonical Layer-4 `impl_cert_blake3` (`noble-impl-cert/v1`) to a concrete
/// verified PCC receipt (`receipt_schema`, `receipt_blake3`, `code_blake3`).
///
/// Uses dedicated domain tag `PCC_RECEIPT_ENVELOPE_DOMAIN` (`"noble-linkset-receipt-envelope/v1"`),
/// strictly disjoint from canonical Layer-4 `noble_ssa::identity::DOMAIN_IMPL_CERT`
/// (`"noble-impl-cert/v1"`).
pub fn compute_receipt_envelope_blake3(
    binding: &NodeReceiptBinding,
    code_blake3: &str,
    receipt_schema: &str,
    receipt_blake3: &str,
    checker_id: &str,
    tier: VerifyTier,
) -> Result<String, LinksetError> {
    let NodeReceiptBinding {
        impl_id,
        contract_id,
        abi_id,
        target_fabric,
        expected_artifact_blake3,
        impl_cert_blake3,
        isa_required,
        max_stack_bytes,
        clobbers,
        step_grade,
    } = binding;

    validate_non_placeholder_digest_linkset(impl_cert_blake3, "impl_cert_blake3")?;

    let mut canon_isa = isa_required.clone();
    canon_isa.sort();
    canon_isa.dedup();
    let mut canon_clobbers = clobbers.clone();
    canon_clobbers.sort();
    canon_clobbers.dedup();

    #[derive(Serialize)]
    struct ReceiptEnvelopeDigestPayload<'a> {
        impl_id: &'a str,
        contract_id: &'a str,
        abi_id: &'a str,
        target_fabric: TargetFabric,
        artifact_blake3: &'a str,
        code_blake3: &'a str,
        impl_cert_blake3: &'a str,
        receipt_schema: &'a str,
        receipt_blake3: &'a str,
        checker_id: &'a str,
        tier: VerifyTier,
        isa_required: &'a [String],
        max_stack_bytes: u64,
        clobbers: &'a [String],
        #[serde(skip_serializing_if = "Option::is_none")]
        step_grade: Option<u64>,
    }

    let payload = ReceiptEnvelopeDigestPayload {
        impl_id,
        contract_id,
        abi_id,
        target_fabric: *target_fabric,
        artifact_blake3: expected_artifact_blake3,
        code_blake3,
        impl_cert_blake3,
        receipt_schema,
        receipt_blake3,
        checker_id,
        tier,
        isa_required: &canon_isa,
        max_stack_bytes: *max_stack_bytes,
        clobbers: &canon_clobbers,
        step_grade: *step_grade,
    };
    let bytes = canonical_json_bytes(&payload).map_err(|e| {
        LinksetError::new(
            E_LINKSET_RECEIPT_MISMATCH,
            format!("failed canonicalizing receipt envelope payload: {e}"),
        )
    })?;
    Ok(blake3_domain(PCC_RECEIPT_ENVELOPE_DOMAIN, &bytes))
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinksetError {
    pub code: String,
    pub message: String,
}

impl LinksetError {
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockedCheckReceipt {
    pub status: String,
    pub verified: bool,
    pub schema: String,
    pub linkset_blake3: String,
    pub root_idx: usize,
    pub node_count: usize,
    pub edge_count: usize,
    pub distinct_rx_pages: u64,
    pub rx_page_budget: u64,
    pub total_rx_bytes: u64,
    pub root_peak_stack_bytes: u64,
    pub root_max_stack_bytes: u64,
    pub total_arena_bytes: u64,
    pub heap_budget: u64,
    pub max_instances: usize,
    pub coherent_state_origins: usize,
    /// Number of nodes backed by live `NodeReceiptAttestation`s (`0` for structural-only or
    /// offline JSON consistency checks).
    pub receipt_backed_nodes: usize,
    /// Number of nodes verified by offline JSON receipt consistency (`0` for structural-only or
    /// live attested admission).
    #[serde(default)]
    pub offline_consistent_nodes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdmitReceipt {
    /// - `"structural_policy_ok"`: structural C1–C7 + C5 policy only (`admitted: false`).
    /// - `"offline_receipt_consistency_ok"`: offline JSON receipt bundles checked for internal
    ///   consistency ONLY without an external consumer-trusted commitment (`admitted: false`,
    ///   `certificate_bundles_verified: false`, `offline_receipt_consistency_ok: true`).
    /// - `"admitted"`: EVERY node backed by a live `NodeReceiptAttestation` (in-process verified
    ///   or consumer-trusted external commitment).
    pub status: String,
    /// `true` ONLY when `status == "admitted"` (live `NodeReceiptAttestation` for every node).
    pub admitted: bool,
    /// `true` whenever C1–C7 structural + C5 live policy rules passed.
    pub structural_policy_ok: bool,
    /// `true` ONLY when every node resolved to a live `NodeReceiptAttestation` (NEVER `true` for
    /// unanchored offline JSON bundles!).
    pub certificate_bundles_verified: bool,
    /// `true` when offline JSON receipt bundles passed internal consistency + manifest/resource
    /// checks without establishing live admission authority.
    #[serde(default)]
    pub offline_receipt_consistency_ok: bool,
    /// Explicit authority disclosure (`"structural-policy-only"`,
    /// `"offline-json-consistency-only"`, `"live-in-process-verified"`,
    /// `"live-consumer-trusted-commitment"`, or `"live-in-process-and-trusted-commitment"`).
    pub admission_authority: String,
    pub linkset_blake3: String,
    pub policy_blake3: String,
    pub locked: LockedCheckReceipt,
}

// ---------------------------------------------------------------------------
// Canonical Sorted-Key Domain-Separated BLAKE3 Hashing (`noble-linkset/v1` & `noble-policy/v1`)
// ---------------------------------------------------------------------------

#[derive(Serialize)]
struct CanonicalLinksetPayload<'a> {
    schema: &'a str,
    root_idx: usize,
    nodes: &'a [LinkNode],
    edges: &'a [LinkEdge],
    rx_page_budget: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    rx_page_size: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rx_byte_budget: Option<u64>,
    heap_budget: u64,
    max_instances: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    root_max_stack_bytes: Option<u64>,
    #[serde(skip_serializing_if = "<[[u64; 2]]>::is_empty")]
    state_token_aliases: &'a [[u64; 2]],
}

/// Computes the immutable domain-separated BLAKE3 digest `noble-linkset/v1` over canonical
/// sorted-key JSON — bit-for-bit identical to `tools/noble-linkset/solve.mjs:computeLinksetBlake3`!
///
/// Explicitly excludes `linkset_blake3` itself and any runtime `AdmitPolicy` fields
/// (revocations, banned checkers, hardware ISA profile, policy epoch).
pub fn compute_linkset_blake3(manifest: &LinksetManifest) -> String {
    let payload = CanonicalLinksetPayload {
        schema: &manifest.schema,
        root_idx: manifest.root_idx,
        nodes: &manifest.nodes,
        edges: &manifest.edges,
        rx_page_budget: manifest.rx_page_budget,
        rx_page_size: manifest.rx_page_size,
        rx_byte_budget: manifest.rx_byte_budget,
        heap_budget: manifest.heap_budget,
        max_instances: manifest.max_instances,
        root_max_stack_bytes: manifest.root_max_stack_bytes,
        state_token_aliases: &manifest.state_token_aliases,
    };
    let bytes = canonical_json_bytes(&payload)
        .expect("CanonicalLinksetPayload canonical JSON serialization is infallible");
    blake3_domain(LINKSET_HASH_DOMAIN, &bytes)
}

/// Computes a canonical domain-separated BLAKE3 digest `noble-policy/v1` for an `AdmitPolicy`
/// snapshot — bit-for-bit identical to `tools/noble-linkset/solve.mjs:computeAdmitPolicyBlake3`!
pub fn compute_policy_blake3(policy: &AdmitPolicy) -> String {
    let mut tiers = policy.allowed_tiers.clone();
    tiers.sort();
    tiers.dedup();
    let mut banned = policy.banned_checkers.clone();
    banned.sort();
    banned.dedup();
    let mut revoked = policy.revoked_impls.clone();
    revoked.sort();
    revoked.dedup();
    let mut isa = policy.isa_profile.clone();
    isa.sort();
    isa.dedup();
    let canon = AdmitPolicy {
        allowed_tiers: tiers,
        banned_checkers: banned,
        revoked_impls: revoked,
        isa_profile: isa,
    };
    let bytes =
        canonical_json_bytes(&canon).expect("AdmitPolicy canonical JSON serialization is infallible");
    blake3_domain(POLICY_HASH_DOMAIN, &bytes)
}

// ---------------------------------------------------------------------------
// Helpers for Strict Canonical Ordering (C7), Subsumption (C2) & Union-Find (C4)
// ---------------------------------------------------------------------------

fn is_strictly_sorted_str(xs: &[String]) -> bool {
    xs.windows(2).all(|w| w[0] < w[1])
}

fn is_strictly_sorted_u64(xs: &[u64]) -> bool {
    xs.windows(2).all(|w| w[0] < w[1])
}

fn is_subset_str(sub: &[String], sup: &[String]) -> bool {
    sub.iter().all(|s| sup.iter().any(|t| t == s))
}

fn is_valid_non_placeholder_hex64(s: &str) -> bool {
    if s.len() != 64 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return false;
    }
    let first = s.as_bytes()[0];
    !s.bytes().all(|b| b == first)
}

struct TokenUnionFind {
    parent: BTreeMap<u64, u64>,
}

impl TokenUnionFind {
    fn new() -> Self {
        Self {
            parent: BTreeMap::new(),
        }
    }

    fn find(&mut self, mut x: u64) -> u64 {
        self.parent.entry(x).or_insert(x);
        while let Some(&p) = self.parent.get(&x) {
            if p == x {
                break;
            }
            x = p;
        }
        x
    }

    fn union(&mut self, a: u64, b: u64) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            if ra < rb {
                self.parent.insert(rb, ra);
            } else {
                self.parent.insert(ra, rb);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// `check_locked`: Rules C1–C4, C6–C7 + Structural Hash Integrity
// ---------------------------------------------------------------------------

fn edge_contract_matches_or_subsumed(
    edge: &LinkEdge,
    callee_contract_id: &str,
    assumed_contract_id: &str,
    approved_subsumptions: Option<&BTreeMap<String, (String, String)>>,
) -> bool {
    if assumed_contract_id.trim().is_empty() {
        return false;
    }
    if callee_contract_id == assumed_contract_id {
        return true;
    }
    if let (Some(map), Some(sub_digest)) = (
        approved_subsumptions,
        edge.subsumption_blake3.as_deref(),
    ) {
        if let Some((certified_callee, certified_assumed)) = map.get(sub_digest) {
            return certified_callee == callee_contract_id
                && certified_assumed == assumed_contract_id;
        }
    }
    false
}

/// Independently verifies a locked `LinksetManifest` against rules C1–C4, C6–C7 and
/// structural BLAKE3 hash integrity — strictly WITHOUT consulting any runtime policy or
/// revocation list.
pub fn check_locked(manifest: &LinksetManifest) -> Result<LockedCheckReceipt, LinksetError> {
    check_locked_inner(manifest, None)
}

fn check_locked_inner(
    manifest: &LinksetManifest,
    approved_subsumptions: Option<&BTreeMap<String, (String, String)>>,
) -> Result<LockedCheckReceipt, LinksetError> {
    // 0. Schema & hash integrity
    if manifest.schema != LINKSET_SCHEMA {
        return Err(LinksetError::new(
            E_LINKSET_SCHEMA,
            format!(
                "expected schema `{LINKSET_SCHEMA}`, got `{}`",
                manifest.schema
            ),
        ));
    }

    let rx_page_size = manifest.rx_page_size.unwrap_or(DEFAULT_RX_PAGE_SIZE);
    if rx_page_size == 0 {
        return Err(LinksetError::new(
            E_LINKSET_SCHEMA,
            "rx_page_size must be > 0",
        ));
    }

    let computed_hash = compute_linkset_blake3(manifest);
    if let Some(claimed) = &manifest.linkset_blake3 {
        if claimed != &computed_hash {
            return Err(LinksetError::new(
                E_LINKSET_HASH_MISMATCH,
                format!(
                    "linkset_blake3 mismatch: claimed `{claimed}`, computed `{computed_hash}`"
                ),
            ));
        }
    }

    // Verify any embedded `ReprDescriptor` matches `repr_id`
    for (i, node) in manifest.nodes.iter().enumerate() {
        if let Some(desc) = &node.repr_descriptor {
            let expected = compute_repr_id(desc)?;
            if node.repr_id.as_deref() != Some(expected.as_str()) {
                return Err(LinksetError::new(
                    E_LINKSET_REPR_HASH_MISMATCH,
                    format!(
                        "node[{i}] (`{}`) repr_id `{:?}` does not match canonical noble-repr/v1 `{expected}`",
                        node.impl_id, node.repr_id
                    ),
                ));
            }
        }
    }

    // C7. Canonicalization: strictly sorted, duplicate-free nodes, edges, sites, and sets
    for w in manifest.nodes.windows(2) {
        if w[0].impl_id >= w[1].impl_id {
            return Err(LinksetError::new(
                E_LINKSET_UNSORTED_NODES,
                format!(
                    "nodes not strictly sorted/duplicate-free by impl_id: `{}` >= `{}`",
                    w[0].impl_id, w[1].impl_id
                ),
            ));
        }
    }

    for w in manifest.edges.windows(2) {
        let k0 = (w[0].caller_idx, w[0].site_id);
        let k1 = (w[1].caller_idx, w[1].site_id);
        if k0 >= k1 {
            return Err(LinksetError::new(
                E_LINKSET_UNSORTED_EDGES,
                format!(
                    "edges not strictly sorted/duplicate-free by (caller_idx, site_id): {:?} >= {:?}",
                    k0, k1
                ),
            ));
        }
    }

    for (i, node) in manifest.nodes.iter().enumerate() {
        for w in node.callee_assumptions.windows(2) {
            if w[0].site_id >= w[1].site_id {
                return Err(LinksetError::new(
                    E_LINKSET_UNSORTED_SITES,
                    format!(
                        "node[{i}] (`{}`) callee_assumptions not strictly sorted by site_id: {} >= {}",
                        node.impl_id, w[0].site_id, w[1].site_id
                    ),
                ));
            }
        }
        if !is_strictly_sorted_str(&node.clobbers)
            || !is_strictly_sorted_str(&node.caps)
            || !is_strictly_sorted_str(&node.isa_required)
            || !is_strictly_sorted_u64(&node.rx_pages)
        {
            return Err(LinksetError::new(
                E_LINKSET_NON_CANONICAL,
                format!(
                    "node[{i}] (`{}`) contains unsorted or duplicate clobbers/caps/isa_required/rx_pages",
                    node.impl_id
                ),
            ));
        }
        for site in &node.callee_assumptions {
            if !is_strictly_sorted_str(&site.allowed_clobbers)
                || !is_strictly_sorted_str(&site.caps)
            {
                return Err(LinksetError::new(
                    E_LINKSET_NON_CANONICAL,
                    format!(
                        "node[{i}] site {} contains unsorted or duplicate allowed_clobbers/caps",
                        site.site_id
                    ),
                ));
            }
        }
    }

    // C1a. Root bounds & exact 1-to-1 site-to-edge closure
    if manifest.nodes.is_empty() || manifest.root_idx >= manifest.nodes.len() {
        return Err(LinksetError::new(
            E_LINKSET_INVALID_ROOT,
            format!(
                "root_idx {} out of range for {} nodes",
                manifest.root_idx,
                manifest.nodes.len()
            ),
        ));
    }

    let mut edge_by_site: BTreeMap<(usize, u64), &LinkEdge> = BTreeMap::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); manifest.nodes.len()];
    for edge in &manifest.edges {
        if edge.caller_idx >= manifest.nodes.len() || edge.callee_idx >= manifest.nodes.len() {
            return Err(LinksetError::new(
                E_LINKSET_DANGLING_EDGE,
                format!(
                    "edge ({}, site={}) -> {} references out-of-range node index",
                    edge.caller_idx, edge.site_id, edge.callee_idx
                ),
            ));
        }
        let caller = &manifest.nodes[edge.caller_idx];
        if !caller
            .callee_assumptions
            .iter()
            .any(|s| s.site_id == edge.site_id)
        {
            return Err(LinksetError::new(
                E_LINKSET_DANGLING_EDGE,
                format!(
                    "edge ({}, site={}) has no matching call site on caller `{}`",
                    edge.caller_idx, edge.site_id, caller.impl_id
                ),
            ));
        }
        if edge_by_site
            .insert((edge.caller_idx, edge.site_id), edge)
            .is_some()
        {
            return Err(LinksetError::new(
                E_LINKSET_UNSORTED_EDGES,
                format!(
                    "duplicate edge for ({}, site={})",
                    edge.caller_idx, edge.site_id
                ),
            ));
        }
        adj[edge.caller_idx].push(edge.callee_idx);
    }

    for (u_idx, node) in manifest.nodes.iter().enumerate() {
        for site in &node.callee_assumptions {
            if !edge_by_site.contains_key(&(u_idx, site.site_id)) {
                return Err(LinksetError::new(
                    E_LINKSET_UNBOUND_SITE,
                    format!(
                        "node[{u_idx}] (`{}`) call site {} has no outgoing edge",
                        node.impl_id, site.site_id
                    ),
                ));
            }
        }
    }

    // C1b. Exact reachability from root (ZERO unreachable extra nodes!)
    let mut visited = vec![false; manifest.nodes.len()];
    let mut queue = VecDeque::new();
    visited[manifest.root_idx] = true;
    queue.push_back(manifest.root_idx);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                queue.push_back(v);
            }
        }
    }
    for (i, &seen) in visited.iter().enumerate() {
        if !seen {
            return Err(LinksetError::new(
                E_LINKSET_UNREACHABLE_NODE,
                format!(
                    "node[{i}] (`{}`) is unreachable from root_idx {}",
                    manifest.nodes[i].impl_id, manifest.root_idx
                ),
            ));
        }
    }

    // C2 (Subsumption + Caller/Callee Fabric Equality + Delegated Caps),
    // C3 (Strict Rank Acyclicity), C4 (Stateful Coherence with Token Aliases)
    let mut token_uf = TokenUnionFind::new();
    for &[a, b] in &manifest.state_token_aliases {
        token_uf.union(a, b);
    }

    let mut origin_reprs: BTreeMap<u64, String> = BTreeMap::new();
    for edge in &manifest.edges {
        let caller = &manifest.nodes[edge.caller_idx];
        let callee = &manifest.nodes[edge.callee_idx];
        let assumed = caller
            .callee_assumptions
            .iter()
            .find(|s| s.site_id == edge.site_id)
            .expect("site existence checked in C1");

        // C3: Strict rank acyclicity
        if callee.rank >= caller.rank {
            return Err(LinksetError::new(
                E_LINKSET_CYCLE,
                format!(
                    "strict rank violated on edge `{}` (rank {}) -> `{}` (rank {})",
                    caller.impl_id, caller.rank, callee.impl_id, callee.rank
                ),
            ));
        }

        // C2: Behavioral spec / contract identity match (structural mode; live receipt-backed
        // admission in `check_locked_with_verified_cores` ALWAYS enforces attested
        // `expected_contract_id == callee.contract_id == att_callee.contract_id()` even when
        // `expected_spec_id` is `Some(...)`!).
        if let Some(exp_spec) = &assumed.expected_spec_id {
            if callee.spec_id.as_deref() != Some(exp_spec.as_str()) {
                return Err(LinksetError::new(
                    E_LINKSET_CONTRACT_MISMATCH,
                    format!(
                        "edge `{}`[site {}] expects spec_id `{exp_spec}`, callee `{}` provides `{:?}`",
                        caller.impl_id, edge.site_id, callee.impl_id, callee.spec_id
                    ),
                ));
            }
        } else if !edge_contract_matches_or_subsumed(
            edge,
            &callee.contract_id,
            &assumed.expected_contract_id,
            approved_subsumptions,
        ) {
            return Err(LinksetError::new(
                E_LINKSET_CONTRACT_MISMATCH,
                format!(
                    "edge `{}`[site {}] expects contract `{}`, callee `{}` provides `{}`",
                    caller.impl_id,
                    edge.site_id,
                    assumed.expected_contract_id,
                    callee.impl_id,
                    callee.contract_id
                ),
            ));
        }

        // C2: Caller-node, call-site assumption, AND callee-node target fabric MUST ALL match!
        if caller.target_fabric != callee.target_fabric
            || callee.target_fabric != assumed.target_fabric
        {
            return Err(LinksetError::new(
                E_LINKSET_CROSS_FABRIC_CALL,
                format!(
                    "cross-fabric call rejected on `{}` ({:?})[site {}] (assumed {:?}) -> `{}` ({:?})",
                    caller.impl_id,
                    caller.target_fabric,
                    edge.site_id,
                    assumed.target_fabric,
                    callee.impl_id,
                    callee.target_fabric
                ),
            ));
        }

        // C2: Callee max stack <= assumed max stack
        if callee.max_stack_bytes > assumed.max_stack_bytes {
            return Err(LinksetError::new(
                E_LINKSET_STACK_EXCEEDED,
                format!(
                    "callee `{}` max_stack_bytes={} exceeds assumed {} at `{}`[site {}]",
                    callee.impl_id,
                    callee.max_stack_bytes,
                    assumed.max_stack_bytes,
                    caller.impl_id,
                    edge.site_id
                ),
            ));
        }

        // C2: Clobbers subset
        if !is_subset_str(&callee.clobbers, &assumed.allowed_clobbers) {
            return Err(LinksetError::new(
                E_LINKSET_EXTRA_CLOBBER,
                format!(
                    "callee `{}` clobbers {:?} exceed allowed {:?} at `{}`[site {}]",
                    callee.impl_id,
                    callee.clobbers,
                    assumed.allowed_clobbers,
                    caller.impl_id,
                    edge.site_id
                ),
            ));
        }

        // C2: Sparse step grade (absent guarantee `None` = unconstrained `⊤`, NEVER `0`!)
        if let Some(req_steps) = assumed.step_grade {
            match callee.step_grade {
                None => {
                    return Err(LinksetError::new(
                        E_LINKSET_ABSENT_STEP_GRADE,
                        format!(
                            "callee `{}` has absent step_grade (None = unconstrained ⊤) where `{}`[site {}] requires <= {}",
                            callee.impl_id, caller.impl_id, edge.site_id, req_steps
                        ),
                    ));
                }
                Some(actual_steps) if actual_steps > req_steps => {
                    return Err(LinksetError::new(
                        E_LINKSET_STEP_GRADE_EXCEEDED,
                        format!(
                            "callee `{}` step_grade={} exceeds required {} at `{}`[site {}]",
                            callee.impl_id, actual_steps, req_steps, caller.impl_id, edge.site_id
                        ),
                    ));
                }
                Some(_) => {}
            }
        }

        // C2: Per-edge delegated capabilities (callee ⊆ assumed AND assumed ⊆ caller — NEVER unioned across arms!)
        if !is_subset_str(&callee.caps, &assumed.caps) {
            return Err(LinksetError::new(
                E_LINKSET_CAP_LEAK,
                format!(
                    "callee `{}` requires caps {:?} not granted by edge caps {:?} at `{}`[site {}]",
                    callee.impl_id, callee.caps, assumed.caps, caller.impl_id, edge.site_id
                ),
            ));
        }
        if !is_subset_str(&assumed.caps, &caller.caps) {
            return Err(LinksetError::new(
                E_LINKSET_CAP_LEAK,
                format!(
                    "caller `{}` (caps {:?}) attempts to delegate unheld caps {:?} at site {}",
                    caller.impl_id, caller.caps, assumed.caps, edge.site_id
                ),
            ));
        }

        // C2: OOM success region subsumption (callee ⊇ assumed)
        if !callee.oom_success_region.subsumes(&assumed.oom_success_region) {
            return Err(LinksetError::new(
                E_LINKSET_OOM_REGION_SHRUNK,
                format!(
                    "callee `{}` oom_success_region={:?} narrower than assumed {:?} at `{}`[site {}]",
                    callee.impl_id,
                    callee.oom_success_region,
                    assumed.oom_success_region,
                    caller.impl_id,
                    edge.site_id
                ),
            ));
        }

        // C2: Optional site-pinned repr_id check
        if let Some(exp_repr) = &assumed.expected_repr_id {
            if callee.repr_id.as_deref() != Some(exp_repr.as_str()) {
                return Err(LinksetError::new(
                    E_LINKSET_REPR_MISMATCH,
                    format!(
                        "edge `{}`[site {}] pins repr_id `{exp_repr}`, callee `{}` has `{:?}`",
                        caller.impl_id, edge.site_id, callee.impl_id, callee.repr_id
                    ),
                ));
            }
        }

        // C4: Stateful coherence (`repr_id` across shared/aliased `StateOrigin` token)
        if let Some(tok) = edge.state_token {
            let root_tok = token_uf.find(tok);
            let Some(callee_repr) = &callee.repr_id else {
                return Err(LinksetError::new(
                    E_LINKSET_REPR_MISMATCH,
                    format!(
                        "stateful edge token {tok} targets `{}` with missing repr_id",
                        callee.impl_id
                    ),
                ));
            };
            if let Some(existing) = origin_reprs.get(&root_tok) {
                if existing != callee_repr {
                    return Err(LinksetError::new(
                        E_LINKSET_REPR_MISMATCH,
                        format!(
                            "state_origin {tok} (root {root_tok}) incoherence: expected repr_id `{existing}`, callee `{}` has `{callee_repr}`",
                            callee.impl_id
                        ),
                    ));
                }
            } else {
                origin_reprs.insert(root_tok, callee_repr.clone());
            }
        }
    }

    // C6: Resource Sums — distinct RX pages/bytes, nested-sum/sibling-max stack, arena sum, instance cap
    if manifest.nodes.len() > manifest.max_instances {
        return Err(LinksetError::new(
            E_LINKSET_INSTANCE_LIMIT_EXCEEDED,
            format!(
                "node count {} exceeds max_instances {}",
                manifest.nodes.len(),
                manifest.max_instances
            ),
        ));
    }

    let mut distinct_rx: BTreeSet<u64> = BTreeSet::new();
    let mut unpaged_rx_bytes: u64 = 0;
    let mut total_rx_bytes: u64 = 0;
    let mut total_arena: u64 = 0;
    for node in &manifest.nodes {
        total_rx_bytes = total_rx_bytes.checked_add(node.rx_bytes).ok_or_else(|| {
            LinksetError::new(E_LINKSET_RX_BUDGET_EXCEEDED, "rx_bytes sum overflowed u64")
        })?;
        if node.rx_pages.is_empty() {
            unpaged_rx_bytes = unpaged_rx_bytes.checked_add(node.rx_bytes).ok_or_else(|| {
                LinksetError::new(
                    E_LINKSET_RX_BUDGET_EXCEEDED,
                    "unpaged rx_bytes sum overflowed u64",
                )
            })?;
        } else {
            for &pg in &node.rx_pages {
                distinct_rx.insert(pg);
            }
        }
        total_arena = total_arena.checked_add(node.arena_bytes).ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_HEAP_BUDGET_EXCEEDED,
                "arena_bytes sum overflowed u64",
            )
        })?;
    }

    let unpaged_pages = if unpaged_rx_bytes == 0 {
        0
    } else {
        unpaged_rx_bytes.div_ceil(rx_page_size)
    };
    let distinct_rx_count = (distinct_rx.len() as u64)
        .checked_add(unpaged_pages)
        .ok_or_else(|| {
            LinksetError::new(E_LINKSET_RX_BUDGET_EXCEEDED, "rx page count overflowed u64")
        })?;

    if distinct_rx_count > manifest.rx_page_budget {
        return Err(LinksetError::new(
            E_LINKSET_RX_BUDGET_EXCEEDED,
            format!(
                "distinct RX pages {distinct_rx_count} exceeds rx_page_budget {}",
                manifest.rx_page_budget
            ),
        ));
    }

    if let Some(byte_budget) = manifest.rx_byte_budget {
        if total_rx_bytes > byte_budget {
            return Err(LinksetError::new(
                E_LINKSET_RX_BUDGET_EXCEEDED,
                format!("total RX bytes {total_rx_bytes} exceeds rx_byte_budget {byte_budget}"),
            ));
        }
    }

    if total_arena > manifest.heap_budget {
        return Err(LinksetError::new(
            E_LINKSET_HEAP_BUDGET_EXCEEDED,
            format!(
                "total arena_bytes {total_arena} exceeds heap_budget {}",
                manifest.heap_budget
            ),
        ));
    }

    // Bottom-up exact DAG peak stack in ascending rank order (nested calls add, siblings take max!)
    let mut order: Vec<usize> = (0..manifest.nodes.len()).collect();
    order.sort_by_key(|&i| manifest.nodes[i].rank);
    let mut peak_stack = vec![0u64; manifest.nodes.len()];
    for u_idx in order {
        let node = &manifest.nodes[u_idx];
        let mut peak = node.live_stack_bytes;
        for site in &node.callee_assumptions {
            let edge = edge_by_site
                .get(&(u_idx, site.site_id))
                .expect("edge checked in C1");
            let callee_peak = peak_stack[edge.callee_idx];
            let call_total = site
                .caller_live_stack
                .checked_add(site.call_overhead)
                .and_then(|x| x.checked_add(callee_peak))
                .ok_or_else(|| {
                    LinksetError::new(
                        E_LINKSET_STACK_EXCEEDED,
                        format!(
                            "stack arithmetic overflow at `{}`[site {}]",
                            node.impl_id, site.site_id
                        ),
                    )
                })?;
            if call_total > peak {
                peak = call_total;
            }
        }
        if peak > node.max_stack_bytes {
            return Err(LinksetError::new(
                E_LINKSET_STACK_EXCEEDED,
                format!(
                    "node `{}` peak stack {peak} exceeds max_stack_bytes {}",
                    node.impl_id, node.max_stack_bytes
                ),
            ));
        }
        peak_stack[u_idx] = peak;
    }

    let root_peak = peak_stack[manifest.root_idx];
    let root_max = manifest
        .root_max_stack_bytes
        .map_or(manifest.nodes[manifest.root_idx].max_stack_bytes, |b| {
            b.min(manifest.nodes[manifest.root_idx].max_stack_bytes)
        });
    if root_peak > root_max {
        return Err(LinksetError::new(
            E_LINKSET_STACK_EXCEEDED,
            format!("root peak stack {root_peak} exceeds root max_stack_bytes {root_max}"),
        ));
    }

    Ok(LockedCheckReceipt {
        status: "ok".to_string(),
        verified: true,
        schema: manifest.schema.clone(),
        linkset_blake3: computed_hash,
        root_idx: manifest.root_idx,
        node_count: manifest.nodes.len(),
        edge_count: manifest.edges.len(),
        distinct_rx_pages: distinct_rx_count,
        rx_page_budget: manifest.rx_page_budget,
        total_rx_bytes,
        root_peak_stack_bytes: root_peak,
        root_max_stack_bytes: root_max,
        total_arena_bytes: total_arena,
        heap_budget: manifest.heap_budget,
        max_instances: manifest.max_instances,
        coherent_state_origins: origin_reprs.len(),
        receipt_backed_nodes: 0,
        offline_consistent_nodes: 0,
    })
}

// ---------------------------------------------------------------------------
// Genuine Consumer PCC Receipt Bundle Verification (`NodeReceiptAttestation`)
// ---------------------------------------------------------------------------

fn validate_pure_standard_axioms(axioms: &[String], context: &str) -> Result<(), LinksetError> {
    for ax in axioms {
        if !matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound") {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "{context} declares forbidden non-standard axiom `{ax}` (allowed: propext, Classical.choice, Quot.sound)"
                ),
            ));
        }
    }
    Ok(())
}

fn validate_non_placeholder_digest_linkset(val: &str, field_name: &str) -> Result<(), LinksetError> {
    validate_non_placeholder_digest(val, field_name)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, e.message))
}

struct IndKernelProvenance<'a> {
    nanoda_passed: bool,
    leanchecker_paranoid_passed: bool,
    nanoda_declarations_checked: usize,
    nanoda_stack_size_bytes: u64,
    export_blake3: &'a str,
    leanexport_sha256: &'a str,
    nanoda_sha256: &'a str,
    leanchecker_paranoid_sha256: &'a str,
    axioms: &'a [String],
}

struct ReceiptTrustCheck<'a> {
    receipt_kind: &'a str,
    fn_name: &'a str,
    trust_model: &'a str,
    lean_binary_sha256: &'a str,
    semantics_pinned: bool,
    semantics_blake3: &'a str,
    ind_recheck: Option<IndKernelProvenance<'a>>,
    v2_release_receipt: Option<&'a OwnedV2ReleaseReceiptCheck>,
    require_independent_kernel: bool,
}

fn verify_receipt_trust_and_independent_kernel(
    check: ReceiptTrustCheck<'_>,
) -> Result<(bool, bool), LinksetError> {
    let ReceiptTrustCheck {
        receipt_kind,
        fn_name,
        trust_model,
        lean_binary_sha256,
        semantics_pinned,
        semantics_blake3,
        ind_recheck,
        v2_release_receipt,
        require_independent_kernel,
    } = check;
    if lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256 {
        return Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "{receipt_kind} receipt for `{fn_name}` carries unpinned lean_binary_sha256 `{lean_binary_sha256}`"
            ),
        ));
    }
    if !semantics_pinned {
        return Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "{receipt_kind} receipt for `{fn_name}` carries unpinned semantics_blake3 `{semantics_blake3}`"
            ),
        ));
    }

    let mut ind_verified = false;
    let mut v2_validated = false;
    if let Some(ind) = ind_recheck {
        let IndKernelProvenance {
            nanoda_passed,
            leanchecker_paranoid_passed,
            nanoda_declarations_checked,
            nanoda_stack_size_bytes,
            export_blake3,
            leanexport_sha256,
            nanoda_sha256,
            leanchecker_paranoid_sha256,
            axioms,
        } = ind;

        validate_non_placeholder_digest_linkset(
            export_blake3,
            "independent_kernel_recheck.export_blake3",
        )?;
        validate_non_placeholder_digest_linkset(
            leanexport_sha256,
            "independent_kernel_recheck.leanexport_sha256",
        )?;
        validate_non_placeholder_digest_linkset(
            nanoda_sha256,
            "independent_kernel_recheck.nanoda_sha256",
        )?;
        validate_non_placeholder_digest_linkset(
            leanchecker_paranoid_sha256,
            "independent_kernel_recheck.leanchecker_paranoid_sha256",
        )?;
        validate_pure_standard_axioms(
            axioms,
            &format!("{receipt_kind} independent_kernel_recheck for `{fn_name}`"),
        )?;

        if nanoda_stack_size_bytes != REQUIRED_NANODA_STACK_BYTES {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "{receipt_kind} receipt for `{fn_name}` reports nanoda_stack_size_bytes={nanoda_stack_size_bytes} (required strict 8 MiB = {REQUIRED_NANODA_STACK_BYTES})"
                ),
            ));
        }
        if leanexport_sha256 != PINNED_LEANEXPORT_435_SHA256
            || nanoda_sha256 != PINNED_NANODA_435_SHA256
            || leanchecker_paranoid_sha256 != PINNED_LEANCHECKER_PARANOID_435_SHA256
        {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "{receipt_kind} receipt for `{fn_name}` carries unpinned independent-kernel tool SHA-256 digest(s)"
                ),
            ));
        }
        if !nanoda_passed || !leanchecker_paranoid_passed || nanoda_declarations_checked == 0 {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "{receipt_kind} receipt for `{fn_name}` did not pass both nanoda_bin (>0 decls) and leanchecker-paranoid"
                ),
            ));
        }
        if let Some(v2) = v2_release_receipt {
            let validated = validate_v2_release_receipt_against_outer(
                receipt_kind,
                fn_name,
                trust_model,
                export_blake3,
                axioms,
                v2,
            )
            .map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("{}: {}", e.code, e.message),
                )
            })?;
            if validated.con_ron_declarations_checked() == 0 {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "{receipt_kind} receipt for `{fn_name}` v2 release_receipt reports 0 con-ron declarations checked"
                    ),
                ));
            }
            ind_verified = true;
            v2_validated = true;
        } else {
            // Strictly dual-only for legacy v1 records without a v2 `release_receipt`!
            if trust_model != PCC_TRUST_MODEL_DUAL_KERNEL {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "{receipt_kind} receipt for `{fn_name}` has non-release trust_model `{trust_model}` (legacy dual-kernel record requires `{PCC_TRUST_MODEL_DUAL_KERNEL}`)"
                    ),
                ));
            }
            ind_verified = true;
        }
    } else if v2_release_receipt.is_some() {
        return Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "{receipt_kind} receipt for `{fn_name}` carries v2 release_receipt without independent_kernel_recheck"
            ),
        ));
    }

    if require_independent_kernel {
        if !ind_verified {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!(
                    "{receipt_kind} receipt for `{fn_name}` lacks required verified independent_kernel_recheck (`{PCC_TRUST_MODEL_DUAL_KERNEL}` or validated v2 `{RELEASE_TRUST_MODEL}`)"
                ),
            ));
        }
    } else if !ind_verified && trust_model != PCC_TRUST_MODEL_LEAN_ONLY {
        return Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "{receipt_kind} receipt for `{fn_name}` carries disallowed/unpinned trust_model `{trust_model}`"
            ),
        ));
    }

    Ok((ind_verified, v2_validated))
}

fn is_pinned_mem_semantics(proof_mode: ProofMode, semantics_blake3: &str) -> bool {
    match proof_mode {
        ProofMode::Bounded => semantics_blake3 == PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
        ProofMode::Unbounded => ANCHORED_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::Avx2Unbounded => ANCHORED_AVX2_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::Avx512Unbounded => ANCHORED_AVX512_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::RespIndexAvx512 => semantics_blake3 == PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
    }
}

fn insert_isa_requirement(dst: &mut BTreeSet<String>, req: IsaRequirement) {
    match req {
        IsaRequirement::BaselineX86_64 => {}
        IsaRequirement::Avx2YmmXcr0 => {
            dst.insert("avx2".to_string());
            dst.insert("popcnt".to_string());
            dst.insert("xcr0_ymm".to_string());
        }
        IsaRequirement::Avx512BwZmmXcr0 => {
            dst.insert("avx512bw".to_string());
            dst.insert("avx512f".to_string());
            dst.insert("xcr0_opmask".to_string());
            dst.insert("xcr0_ymm".to_string());
            dst.insert("xcr0_zmm".to_string());
        }
    }
}

/// Close a verified receipt's ISA feature set under OS XCR0 vector-state requirements (R20 P1 #3,
/// matching `X86_64CheckEnvSem.lean:50-65`):
/// - AVX2 requires OS-enabled YMM state (`xcr0_ymm`).
/// - AVX-512 (`avx512*`) requires OS-enabled YMM + ZMM + opmask state (`xcr0_ymm`, `xcr0_zmm`, `xcr0_opmask`).
fn close_xcr0_isa_requirements(dst: &mut BTreeSet<String>) {
    let needs_avx512 = dst.iter().any(|f| f.starts_with("avx512"));
    let needs_avx2 = needs_avx512 || dst.contains("avx2");
    if needs_avx2 {
        dst.insert("xcr0_ymm".to_string());
    }
    if needs_avx512 {
        dst.insert("xcr0_opmask".to_string());
        dst.insert("xcr0_ymm".to_string());
        dst.insert("xcr0_zmm".to_string());
    }
}

fn insert_builtin_callee_isa(dst: &mut BTreeSet<String>, kind: BuiltinCalleeKind) {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8
        | BuiltinCalleeKind::Rfc1071CksumU8
        | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask => {}
        BuiltinCalleeKind::K1Avx2Lut => {
            insert_isa_requirement(dst, IsaRequirement::Avx2YmmXcr0);
        }
        BuiltinCalleeKind::BytesEqAvx512 => {
            insert_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
        }
        BuiltinCalleeKind::RespIndexLfAvx512 => {
            insert_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
            dst.insert("bmi1".to_string());
            dst.insert("bmi2".to_string());
        }
    }
}

fn insert_known_callee_name_isa(dst: &mut BTreeSet<String>, name: &str) {
    match name {
        "bytes_eq_avx512" => insert_builtin_callee_isa(dst, BuiltinCalleeKind::BytesEqAvx512),
        "resp_index_lf_avx512" => {
            insert_builtin_callee_isa(dst, BuiltinCalleeKind::RespIndexLfAvx512)
        }
        "k1_avx2_lut" => insert_builtin_callee_isa(dst, BuiltinCalleeKind::K1Avx2Lut),
        _ => {}
    }
}

fn leaf_proved_isa(leaf: LeafKernel) -> BTreeSet<String> {
    let mut isa = BTreeSet::new();
    match leaf {
        LeafKernel::Fnv1aHashU8
        | LeafKernel::Rfc1071CksumU8
        | LeafKernel::VirtioRxConsumeValidate
        | LeafKernel::VirtioRxRecycleAvail
        | LeafKernel::VirtioTxReclaimUsed
        | LeafKernel::VirtioTxSubmitAvail => {}
        LeafKernel::BytesEqAvx512 => {
            insert_builtin_callee_isa(&mut isa, BuiltinCalleeKind::BytesEqAvx512);
        }
        LeafKernel::RespIndexLfAvx512 => {
            insert_builtin_callee_isa(&mut isa, BuiltinCalleeKind::RespIndexLfAvx512);
        }
    }
    isa
}

/// Look up the canonical `CalleeRegistry` SSA digest (`noble-pcc-ssa/v1`) for one of the 4
/// HW-56 proved leaf kernels registered as built-in callees (`fnv1a_hash_u8`, `bytes_eq_avx512`,
/// `rfc1071_cksum_u8`, `resp_index_lf_avx512`).
///
/// `VerifyLeafPccReceipt.ssa_blake3` uses `noble-pcc-leaf-spec/v1`, whereas callers verified by
/// `VerifyLinkedPccReceipt` / `VerifyStoreWorldPccReceipt` embed the canonical `CalleeRegistry`
/// SSA digest (`noble-pcc-ssa/v1`). Returning `Some(...)` strictly for these 4 fixed proved
/// leaves preserves an exact 1-to-1 bijection without relaxing semantic binding for StoreWorld,
/// Linked, Mem, or VirtIO receipts.
fn canonical_builtin_ssa_for_leaf(leaf: LeafKernel) -> Option<String> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let name = leaf.canonical_name();
    let mut matches = reg.all().iter().filter(|rec| rec.canonical_name == name);
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first.ssa_blake3.clone())
}

/// Look up the canonical `noble-pcc-contract/v1` behavioral contract BLAKE3 for one of the
/// proved leaf kernels registered in `ContractRegistry::builtin_contracts()`.
fn canonical_builtin_behavioral_contract_for_leaf(leaf: LeafKernel) -> Option<String> {
    let contracts = ContractRegistry::builtin_contracts();
    let name = leaf.canonical_name();
    let mut matches = contracts
        .all()
        .iter()
        .filter(|c| ContractRegistry::admits_impl(c, name));
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first.contract_blake3.clone())
}

/// Derive the canonical `noble-pcc-contract/v1` behavioral contract BLAKE3 for an attested
/// implementation ONLY when its verified machine bytes (`raw_code_blake3`), its verified
/// canonical SSA digest (`ssa_blake3`), and (when proved) its static stack bound EXACTLY match
/// a single canonical proved kernel in `CalleeRegistry::with_builtin_proved_kernels()` admitted
/// by a unique abstract contract in `ContractRegistry::builtin_contracts()`.
fn canonical_builtin_behavioral_contract_for_proved_impl(
    raw_code_blake3: &str,
    ssa_blake3: &str,
    proved_stack_bound: Option<u64>,
) -> Option<String> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut rec_matches = reg.all().iter().filter(|rec| {
        rec.raw_text_blake3 == raw_code_blake3
            && rec.ssa_blake3 == ssa_blake3
            && proved_stack_bound.is_none_or(|sb| sb == rec.static_stack_bytes as u64)
    });
    let rec = rec_matches.next()?;
    if rec_matches.next().is_some() {
        return None;
    }
    let contracts = ContractRegistry::builtin_contracts();
    let mut ctr_matches = contracts
        .all()
        .iter()
        .filter(|c| ContractRegistry::admits_impl(c, &rec.canonical_name));
    let ctr = ctr_matches.next()?;
    if ctr_matches.next().is_some() {
        return None;
    }
    Some(ctr.contract_blake3.clone())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReceiptVerificationOrigin {
    InProcess,
    ExternalOfflineOrCommitment,
}

fn insert_isa_feature_list(dst: &mut BTreeSet<String>, features: &[String]) {
    for feat in features {
        let trimmed = feat.trim();
        if !trimmed.is_empty() {
            dst.insert(trimmed.to_string());
        }
    }
}

#[derive(Debug)]
struct ParsedVerifiedPccReceipt {
    schema: String,
    target_fabric: TargetFabric,
    code_blake3: String,
    verified_artifact_bytes: u64,
    ssa_blake3: String,
    canonical_callee_ssa_blake3: Option<String>,
    behavioral_contract_blake3: Option<String>,
    stmt_blake3: String,
    semantics_blake3: String,
    trust_model: String,
    independent_kernel_recheck: bool,
    v2_release_receipt_validated: bool,
    proved_stack_bound: Option<u64>,
    proved_step_bound: Option<u64>,
    proved_caller_step_bound: Option<u64>,
    bounded_step_bound: Option<u64>,
    proof_scope: Option<ProofScope>,
    proved_isa_required: BTreeSet<String>,
    embedded_callees: Vec<VerifiedEmbeddedCallee>,
    verified_call_sites: Vec<VerifiedCallSiteInfo>,
}

fn canonical_site_id_label(site_id: u64) -> String {
    format!("site_{site_id}")
}

/// Validate verifier-emitted `call_sites` on `VerifyLinkedPccReceipt` / `VerifyStoreWorldPccReceipt`
/// against `embedded_callees` (R23 P1 #1 + R24 P2 #1):
/// - Rejects missing/stripped `call_sites` whenever `!embedded_callees.is_empty()`,
/// - Requires exact sequential producer ordinal `site.site_id == format!("site_{idx}")`
///   (`E_LINKSET_INVALID_CALL_SITE_ORDINAL` on sparse, out-of-order, duplicate, or non-canonical labels),
/// - Rejects out-of-bounds `callee_index` or hash/fn/contract disagreement against `embedded_callees`,
/// - Requires every entry in `embedded_callees` to be referenced by at least one verified call site.
fn validate_receipt_call_sites(
    receipt_kind: &str,
    fn_name: &str,
    raw_sites: &[VerifiedCallSiteInfo],
    embedded_callees: &[VerifiedEmbeddedCallee],
    allow_contract_blake3: bool,
) -> Result<Vec<VerifiedCallSiteInfo>, LinksetError> {
    if !embedded_callees.is_empty() && raw_sites.is_empty() {
        return Err(LinksetError::new(
            E_LINKSET_CALL_SITE_COUNT_MISMATCH,
            format!(
                "{receipt_kind} `{fn_name}` embeds {} callee(s) but carries empty `call_sites` (fail-closed R23 P1 #1)",
                embedded_callees.len()
            ),
        ));
    }
    if embedded_callees.is_empty() && !raw_sites.is_empty() {
        return Err(LinksetError::new(
            E_LINKSET_CALL_SITE_COUNT_MISMATCH,
            format!(
                "{receipt_kind} `{fn_name}` embeds 0 callees but declares {} `call_sites`",
                raw_sites.len()
            ),
        ));
    }

    let mut referenced_callees: BTreeSet<usize> = BTreeSet::new();
    let mut validated: Vec<VerifiedCallSiteInfo> = Vec::with_capacity(raw_sites.len());

    for (idx, site) in raw_sites.iter().enumerate() {
        let VerifiedCallSiteInfo {
            site_id,
            callee_index,
            callee_fn,
            callee_code_blake3,
            callee_ssa_blake3,
            callee_contract_blake3,
        } = site;

        let expected_site_id = canonical_site_id_label(idx as u64);
        if site_id != &expected_site_id {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_CALL_SITE_ORDINAL,
                format!(
                    "{receipt_kind} `{fn_name}` call_sites[{idx}] has site_id `{site_id}` (expected exact sequential ordinal `{expected_site_id}`)"
                ),
            ));
        }
        if callee_fn.trim().is_empty() {
            return Err(LinksetError::new(
                E_LINKSET_CALL_SITE_MISMATCH,
                format!(
                    "{receipt_kind} `{fn_name}` call site `{site_id}` has empty `callee_fn`"
                ),
            ));
        }
        validate_non_placeholder_digest_linkset(callee_code_blake3, "call_site.callee_code_blake3")?;
        validate_non_placeholder_digest_linkset(callee_ssa_blake3, "call_site.callee_ssa_blake3")?;
        if let Some(ch) = callee_contract_blake3 {
            if !allow_contract_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "{receipt_kind} `{fn_name}` call site `{site_id}` unexpectedly carries callee_contract_blake3"
                    ),
                ));
            }
            validate_non_placeholder_digest_linkset(ch, "call_site.callee_contract_blake3")?;
        }

        let Some(emb) = embedded_callees.get(*callee_index) else {
            return Err(LinksetError::new(
                E_LINKSET_CALL_SITE_MISMATCH,
                format!(
                    "{receipt_kind} `{fn_name}` call site `{site_id}` references out-of-bounds callee_index {callee_index} (callees.len() = {})",
                    embedded_callees.len()
                ),
            ));
        };
        if callee_fn != &emb.fn_name
            || callee_code_blake3 != &emb.code_blake3
            || callee_ssa_blake3 != &emb.ssa_blake3
            || callee_contract_blake3 != &emb.contract_blake3
        {
            return Err(LinksetError::new(
                E_LINKSET_CALL_SITE_MISMATCH,
                format!(
                    "{receipt_kind} `{fn_name}` call site `{site_id}` disagrees with embedded callees[{callee_index}] (`{}`)",
                    emb.fn_name
                ),
            ));
        }
        referenced_callees.insert(*callee_index);
        validated.push(site.clone());
    }

    for (idx, emb) in embedded_callees.iter().enumerate() {
        if !referenced_callees.contains(&idx) {
            return Err(LinksetError::new(
                E_LINKSET_CALL_SITE_MISMATCH,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{}`) is not referenced by any verified entry in `call_sites`",
                    emb.fn_name
                ),
            ));
        }
    }

    Ok(validated)
}

/// Enforce physically realizable embedded-callee geometry in production on
/// `VerifyLinkedPccReceipt` and `VerifyStoreWorldPccReceipt` (R25 P2 #1 + R26 P2 #2 + R31 P2):
/// 0. Caller prefix `caller_len` satisfies `0 < caller_len <= parent_bytes.len()` (when
///    `!parent_bytes.is_empty()`), equals `parent_bytes.len()` when `embedded_callees.is_empty()`,
///    and EVERY embedded callee has `text_offset >= caller_len` so no child span intersects the
///    caller prefix `[0, caller_len)` (`E_LINKSET_INVALID_EMBEDDED_GEOMETRY`),
/// 1. Every embedded child `(text_offset, text_size_bytes)` has non-zero size and checked
///    `end = text_offset + text_size_bytes <= parent_bytes.len()` (`E_LINKSET_INVALID_EMBEDDED_GEOMETRY`),
/// 2. Sort and reject ANY pairwise overlapping child intervals in `O(n log n)` time
///    (`E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES`) BEFORE hashing child slices (so total hashed
///    bytes across all children is strictly bounded by `parent_bytes.len()`),
/// 3. `blake3(&parent_bytes[off..end]) == callee.code_blake3` and
///    `hash_pcc_text_bytes(&parent_bytes[off..end]) == callee.text_blake3`
///    (`E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH`).
fn validate_embedded_callee_geometry(
    receipt_kind: &str,
    fn_name: &str,
    caller_len: usize,
    parent_bytes: &[u8],
    embedded_callees: &[VerifiedEmbeddedCallee],
) -> Result<(), LinksetError> {
    let parent_len = parent_bytes.len();
    if parent_len > 0 {
        if caller_len == 0 || caller_len > parent_len {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` caller_len ({caller_len}) outside [1, {parent_len}]"
                ),
            ));
        }
        if embedded_callees.is_empty() && caller_len != parent_len {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` declares 0 embedded callees but caller_len ({caller_len}) != linked_text_len ({parent_len})"
                ),
            ));
        }
    } else if caller_len != 0 {
        return Err(LinksetError::new(
            E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
            format!(
                "{receipt_kind} `{fn_name}` caller_len ({caller_len}) exceeds empty parent_bytes"
            ),
        ));
    }
    let caller_len_u64 = u64::try_from(caller_len).map_err(|_| {
        LinksetError::new(
            E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
            format!("{receipt_kind} `{fn_name}` caller_len ({caller_len}) overflows u64"),
        )
    })?;

    struct CheckedEmbeddedSpan<'a> {
        off_u64: u64,
        end_u64: u64,
        off: usize,
        end: usize,
        idx: usize,
        callee_name: &'a str,
        code_blake3: &'a str,
        text_blake3: &'a str,
    }

    let mut intervals: Vec<CheckedEmbeddedSpan<'_>> = Vec::with_capacity(embedded_callees.len());
    for (idx, callee) in embedded_callees.iter().enumerate() {
        let VerifiedEmbeddedCallee {
            fn_name: callee_name,
            code_blake3,
            text_blake3,
            ssa_blake3: _,
            contract_blake3: _,
            text_offset,
            text_size_bytes,
            body_subranges,
        } = callee;

        let (off_u64, size_usize) = match (*text_offset, *text_size_bytes) {
            (Some(off), Some(sz)) => (off, sz),
            (None, None) => continue,
            _ => {
                return Err(LinksetError::new(
                    E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                    format!(
                        "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) has half-present (text_offset, text_size_bytes)"
                    ),
                ));
            }
        };

        if size_usize == 0 {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) has zero text_size_bytes"
                ),
            ));
        }

        if off_u64 < caller_len_u64 {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) target_offset ({off_u64}) overlaps caller prefix [0..{caller_len_u64})"
                ),
            ));
        }

        let size_u64 = u64::try_from(size_usize).map_err(|_| {
            LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) text_size_bytes overflows u64"
                ),
            )
        })?;
        validate_code_body_subranges(
            body_subranges,
            size_u64,
            &format!("{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`)"),
        )
        .map_err(|e| LinksetError::new(E_LINKSET_INVALID_EMBEDDED_GEOMETRY, e.message))?;
        let end_u64 = off_u64.checked_add(size_u64).ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) text_offset + text_size_bytes overflow"
                ),
            )
        })?;
        if end_u64 > parent_bytes.len() as u64 {
            return Err(LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) slice [{off_u64}..{end_u64}) exceeds parent linked_text_len ({})",
                    parent_bytes.len()
                ),
            ));
        }
        let off = usize::try_from(off_u64).map_err(|_| {
            LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) text_offset overflows usize"
                ),
            )
        })?;
        let end = usize::try_from(end_u64).map_err(|_| {
            LinksetError::new(
                E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{idx}] (`{callee_name}`) slice end overflows usize"
                ),
            )
        })?;

        intervals.push(CheckedEmbeddedSpan {
            off_u64,
            end_u64,
            off,
            end,
            idx,
            callee_name: callee_name.as_str(),
            code_blake3: code_blake3.as_str(),
            text_blake3: text_blake3.as_str(),
        });
    }

    // Sort and reject overlapping child intervals BEFORE hashing each child slice (R26 P2 #2).
    intervals.sort_unstable_by_key(|span| (span.off_u64, span.end_u64, span.idx));
    for win in intervals.windows(2) {
        if win[0].end_u64 > win[1].off_u64 {
            return Err(LinksetError::new(
                E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{}] (`{}`) [{}..{}) overlaps embedded callee[{}] (`{}`) [{}..{})",
                    win[0].idx,
                    win[0].callee_name,
                    win[0].off_u64,
                    win[0].end_u64,
                    win[1].idx,
                    win[1].callee_name,
                    win[1].off_u64,
                    win[1].end_u64
                ),
            ));
        }
    }

    for span in &intervals {
        let slice = &parent_bytes[span.off..span.end];
        let actual_raw = blake3::hash(slice).to_hex().to_string();
        let actual_dom = hash_pcc_text_bytes(slice);
        if actual_raw != span.code_blake3 || actual_dom != span.text_blake3 {
            return Err(LinksetError::new(
                E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH,
                format!(
                    "{receipt_kind} `{fn_name}` embedded callee[{}] (`{}`) slice [{}..{}) hash disagrees with receipt (actual raw=`{actual_raw}`, declared raw=`{}`)",
                    span.idx, span.callee_name, span.off, span.end, span.code_blake3
                ),
            ));
        }
    }

    Ok(())
}

fn verify_pcc_receipt_value(
    val: &serde_json::Value,
    require_independent_kernel: bool,
) -> Result<ParsedVerifiedPccReceipt, LinksetError> {
    let schema = val
        .get("schema")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                "PCC receipt missing `schema` string field (unsigned manifests are forbidden)",
            )
        })?;

    match schema {
        PCC_LINKED_RECEIPT_SCHEMA => {
            let receipt: VerifyLinkedPccReceipt =
                serde_json::from_value(val.clone()).map_err(|e| {
                    LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!("malformed VerifyLinkedPccReceipt JSON: {e}"),
                    )
                })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "linked PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            validate_non_placeholder_digest_linkset(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest_linkset(
                &receipt.lean_binary_sha256,
                "lean_binary_sha256",
            )?;
            validate_pure_standard_axioms(
                &receipt.axioms,
                &format!("linked PCC receipt for `{}`", receipt.fn_name),
            )?;

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                val.get("release_receipt").cloned(),
                receipt.release_receipt_blake3.as_deref(),
                "linked PCC",
                &receipt.fn_name,
            )
            .map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("{}: {}", e.code, e.message),
                )
            })?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes =
                        hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("invalid verified_linked_text_hex in linked receipt: {e}"),
                            )
                        })?;
                    let ssa_b3 = decode_hex_32(&receipt.ssa_blake3, "ssa_blake3").map_err(|e| {
                        LinksetError::new(
                            E_LINKSET_UNVERIFIED_RECEIPT,
                            format!("{}: {}", e.code, e.message),
                        )
                    })?;
                    let stmt_b3 =
                        decode_hex_32(&receipt.stmt_blake3, "stmt_blake3").map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(
                        build_v2_release_receipt_check(
                            untrusted,
                            receipt.release_receipt_blake3.clone(),
                            receipt.axioms.clone(),
                            ApprovedSourceClosure::Linked,
                            Subject::Linked {
                                fn_name: receipt.fn_name.clone(),
                                ssa_blake3: ssa_b3,
                                elf_text_blake3,
                                stmt_blake3: stmt_b3,
                                callee_count: receipt.callees.len(),
                            },
                        )
                        .map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?,
                    )
                }
                None => None,
            };

            let (ind_ok, v2_validated) =
                verify_receipt_trust_and_independent_kernel(ReceiptTrustCheck {
                    receipt_kind: "linked PCC",
                    fn_name: &receipt.fn_name,
                    trust_model: &receipt.trust_model,
                    lean_binary_sha256: &receipt.lean_binary_sha256,
                    semantics_pinned: receipt.semantics_blake3 == PINNED_CALL_LINK_SEMANTICS_BLAKE3,
                    semantics_blake3: &receipt.semantics_blake3,
                    ind_recheck: receipt
                        .independent_kernel_recheck
                        .as_ref()
                        .map(|ind| IndKernelProvenance {
                            nanoda_passed: ind.nanoda_passed,
                            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                            nanoda_declarations_checked: ind.nanoda_declarations_checked,
                            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                            export_blake3: &ind.export_blake3,
                            leanexport_sha256: &ind.leanexport_sha256,
                            nanoda_sha256: &ind.nanoda_sha256,
                            leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                            axioms: &ind.axioms,
                        }),
                    v2_release_receipt: v2_release_check.as_ref(),
                    require_independent_kernel,
                })?;

            let code_bytes = hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("invalid verified_linked_text_hex in linked receipt: {e}"),
                )
            })?;
            if code_bytes.is_empty() || code_bytes.len() != receipt.linked_text_len {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "linked receipt `{}` linked_text_len ({}) disagrees with decoded byte length ({})",
                        receipt.fn_name,
                        receipt.linked_text_len,
                        code_bytes.len()
                    ),
                ));
            }
            let raw_code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();
            if raw_code_blake3 != receipt.raw_linked_text_blake3
                || hash_pcc_text_bytes(&code_bytes) != receipt.linked_text_blake3
            {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "linked receipt `{}` failed internal machine-code BLAKE3 self-check",
                        receipt.fn_name
                    ),
                ));
            }

            let mut proved_isa_required = BTreeSet::new();
            insert_isa_feature_list(&mut proved_isa_required, &receipt.transitive_isa_required);
            let mut embedded_callees = Vec::with_capacity(receipt.callees.len());
            for callee in &receipt.callees {
                if callee.name.trim().is_empty() {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "linked receipt `{}` contains embedded callee with empty name",
                            receipt.fn_name
                        ),
                    ));
                }
                validate_non_placeholder_digest_linkset(
                    &callee.raw_text_blake3,
                    "callee.raw_text_blake3",
                )?;
                validate_non_placeholder_digest_linkset(&callee.text_blake3, "callee.text_blake3")?;
                validate_non_placeholder_digest_linkset(&callee.ssa_blake3, "callee.ssa_blake3")?;
                if let Some(ch) = &callee.contract_blake3 {
                    validate_non_placeholder_digest_linkset(ch, "callee.contract_blake3")?;
                }
                if let Some(sh) = &callee.selected_impl_ssa_blake3 {
                    validate_non_placeholder_digest_linkset(sh, "callee.selected_impl_ssa_blake3")?;
                    if sh != &callee.ssa_blake3 {
                        return Err(LinksetError::new(
                            E_LINKSET_UNVERIFIED_RECEIPT,
                            format!(
                                "linked receipt `{}` embedded callee `{}` selected_impl_ssa_blake3 `{sh}` != ssa_blake3 `{}`",
                                receipt.fn_name, callee.name, callee.ssa_blake3
                            ),
                        ));
                    }
                }
                if let Some(th) = &callee.selected_impl_text_blake3 {
                    validate_non_placeholder_digest_linkset(
                        th,
                        "callee.selected_impl_text_blake3",
                    )?;
                    if th != &callee.text_blake3 {
                        return Err(LinksetError::new(
                            E_LINKSET_UNVERIFIED_RECEIPT,
                            format!(
                                "linked receipt `{}` embedded callee `{}` selected_impl_text_blake3 `{th}` != text_blake3 `{}`",
                                receipt.fn_name, callee.name, callee.text_blake3
                            ),
                        ));
                    }
                }
                validate_code_body_subranges(
                    &callee.body_subranges,
                    callee.byte_len as u64,
                    &format!(
                        "linked receipt `{}` embedded callee `{}`",
                        receipt.fn_name, callee.name
                    ),
                )
                .map_err(|e| LinksetError::new(E_LINKSET_INVALID_EMBEDDED_GEOMETRY, e.message))?;
                insert_isa_requirement(&mut proved_isa_required, callee.isa_required);
                insert_known_callee_name_isa(&mut proved_isa_required, &callee.name);
                embedded_callees.push(VerifiedEmbeddedCallee {
                    fn_name: callee.name.clone(),
                    code_blake3: callee.raw_text_blake3.clone(),
                    text_blake3: callee.text_blake3.clone(),
                    ssa_blake3: callee.ssa_blake3.clone(),
                    contract_blake3: callee.contract_blake3.clone(),
                    text_offset: Some(callee.target_offset as u64),
                    text_size_bytes: Some(callee.byte_len),
                    body_subranges: callee.body_subranges.clone(),
                });
            }
            insert_known_callee_name_isa(&mut proved_isa_required, &receipt.fn_name);
            close_xcr0_isa_requirements(&mut proved_isa_required);

            // R19 P1 #1: `static_step_bound` on `VerifyLinkedPccReceipt` bounds ONLY the caller's
            // own instructions (not arbitrary callee execution!). Only promote it to an
            // unconditional whole-call `proved_step_bound` when `receipt.callees.is_empty()`.
            let proved_caller_step_bound = if receipt.inclusive_resource_verified {
                receipt.static_step_bound
            } else {
                None
            };
            let proved_step_bound =
                if receipt.inclusive_resource_verified && receipt.callees.is_empty() {
                    receipt.static_step_bound
                } else {
                    None
                };

            let behavioral_contract_blake3 = if receipt.callees.is_empty() {
                canonical_builtin_behavioral_contract_for_proved_impl(
                    &raw_code_blake3,
                    &receipt.ssa_blake3,
                    Some(receipt.static_stack_bound_bytes as u64),
                )
            } else {
                None
            };

            validate_embedded_callee_geometry(
                "linked PCC receipt",
                &receipt.fn_name,
                receipt.caller_len,
                &code_bytes,
                &embedded_callees,
            )?;

            let verified_call_sites = validate_receipt_call_sites(
                "linked PCC receipt",
                &receipt.fn_name,
                &receipt.call_sites,
                &embedded_callees,
                true,
            )?;

            Ok(ParsedVerifiedPccReceipt {
                schema: receipt.schema,
                target_fabric: TargetFabric::X86_64,
                code_blake3: raw_code_blake3,
                verified_artifact_bytes: code_bytes.len() as u64,
                ssa_blake3: receipt.ssa_blake3,
                canonical_callee_ssa_blake3: None,
                behavioral_contract_blake3,
                stmt_blake3: receipt.stmt_blake3,
                semantics_blake3: receipt.semantics_blake3,
                trust_model: receipt.trust_model,
                independent_kernel_recheck: ind_ok,
                v2_release_receipt_validated: v2_validated,
                proved_stack_bound: Some(receipt.static_stack_bound_bytes as u64),
                proved_step_bound,
                proved_caller_step_bound,
                bounded_step_bound: None,
                proof_scope: None,
                proved_isa_required,
                embedded_callees,
                verified_call_sites,
            })
        }
        PCC_STORE_WORLD_RECEIPT_SCHEMA => {
            let receipt: VerifyStoreWorldPccReceipt =
                serde_json::from_value(val.clone()).map_err(|e| {
                    LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!("malformed VerifyStoreWorldPccReceipt JSON: {e}"),
                    )
                })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "StoreWorld PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            if let Some(ssa_h) = &receipt.ssa_blake3 {
                validate_non_placeholder_digest_linkset(ssa_h, "ssa_blake3")?;
            }
            validate_non_placeholder_digest_linkset(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest_linkset(
                &receipt.lean_binary_sha256,
                "lean_binary_sha256",
            )?;
            validate_pure_standard_axioms(
                &receipt.axioms,
                &format!("StoreWorld PCC receipt for `{}`", receipt.fn_name),
            )?;

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                val.get("release_receipt").cloned(),
                receipt.release_receipt_blake3.as_deref(),
                "StoreWorld PCC",
                &receipt.fn_name,
            )
            .map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("{}: {}", e.code, e.message),
                )
            })?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes =
                        hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!(
                                    "invalid verified_linked_text_hex in StoreWorld receipt: {e}"
                                ),
                            )
                        })?;
                    let ssa_b3 = match receipt.ssa_blake3.as_deref() {
                        Some(h) => decode_hex_32(h, "ssa_blake3").map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?,
                        None => [0u8; 32],
                    };
                    let stmt_b3 =
                        decode_hex_32(&receipt.stmt_blake3, "stmt_blake3").map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(
                        build_v2_release_receipt_check(
                            untrusted,
                            receipt.release_receipt_blake3.clone(),
                            receipt.axioms.clone(),
                            ApprovedSourceClosure::StoreWorld,
                            Subject::StoreWorld {
                                fn_name: receipt.fn_name.clone(),
                                ssa_blake3: ssa_b3,
                                elf_text_blake3,
                                stmt_blake3: stmt_b3,
                            },
                        )
                        .map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?,
                    )
                }
                None => None,
            };

            let (ind_ok, v2_validated) =
                verify_receipt_trust_and_independent_kernel(ReceiptTrustCheck {
                    receipt_kind: "StoreWorld PCC",
                    fn_name: &receipt.fn_name,
                    trust_model: &receipt.trust_model,
                    lean_binary_sha256: &receipt.lean_binary_sha256,
                    semantics_pinned: receipt.semantics_blake3
                        == PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
                    semantics_blake3: &receipt.semantics_blake3,
                    ind_recheck: receipt
                        .independent_kernel_recheck
                        .as_ref()
                        .map(|ind| IndKernelProvenance {
                            nanoda_passed: ind.nanoda_passed,
                            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                            nanoda_declarations_checked: ind.nanoda_declarations_checked,
                            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                            export_blake3: &ind.export_blake3,
                            leanexport_sha256: &ind.leanexport_sha256,
                            nanoda_sha256: &ind.nanoda_sha256,
                            leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                            axioms: &ind.axioms,
                        }),
                    v2_release_receipt: v2_release_check.as_ref(),
                    require_independent_kernel,
                })?;

            let code_bytes = hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("invalid verified_linked_text_hex in StoreWorld receipt: {e}"),
                )
            })?;
            if code_bytes.is_empty() || code_bytes.len() != receipt.linked_text_len {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "StoreWorld receipt `{}` linked_text_len ({}) disagrees with decoded byte length ({})",
                        receipt.fn_name,
                        receipt.linked_text_len,
                        code_bytes.len()
                    ),
                ));
            }
            let raw_code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();
            if raw_code_blake3 != receipt.raw_linked_text_blake3
                || hash_pcc_text_bytes(&code_bytes) != receipt.linked_text_blake3
            {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "StoreWorld receipt `{}` failed internal machine-code BLAKE3 self-check",
                        receipt.fn_name
                    ),
                ));
            }

            let mut proved_isa_required = BTreeSet::new();
            insert_isa_feature_list(&mut proved_isa_required, &receipt.transitive_isa_required);
            let mut embedded_callees = Vec::with_capacity(receipt.callees.len());
            for callee in &receipt.callees {
                if callee.name.trim().is_empty() {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "StoreWorld receipt `{}` contains embedded callee with empty name",
                            receipt.fn_name
                        ),
                    ));
                }
                validate_non_placeholder_digest_linkset(
                    &callee.raw_text_blake3,
                    "callee.raw_text_blake3",
                )?;
                validate_non_placeholder_digest_linkset(&callee.text_blake3, "callee.text_blake3")?;
                validate_non_placeholder_digest_linkset(&callee.ssa_blake3, "callee.ssa_blake3")?;
                validate_code_body_subranges(
                    &callee.body_subranges,
                    callee.byte_len as u64,
                    &format!(
                        "StoreWorld receipt `{}` embedded callee `{}`",
                        receipt.fn_name, callee.name
                    ),
                )
                .map_err(|e| LinksetError::new(E_LINKSET_INVALID_EMBEDDED_GEOMETRY, e.message))?;
                insert_isa_feature_list(&mut proved_isa_required, &callee.isa_required);
                if let Some(kind) = callee.builtin_kind {
                    insert_builtin_callee_isa(&mut proved_isa_required, kind);
                }
                insert_known_callee_name_isa(&mut proved_isa_required, &callee.name);
                embedded_callees.push(VerifiedEmbeddedCallee {
                    fn_name: callee.name.clone(),
                    code_blake3: callee.raw_text_blake3.clone(),
                    text_blake3: callee.text_blake3.clone(),
                    ssa_blake3: callee.ssa_blake3.clone(),
                    contract_blake3: None,
                    text_offset: Some(callee.target_offset as u64),
                    text_size_bytes: Some(callee.byte_len),
                    body_subranges: callee.body_subranges.clone(),
                });
            }
            let builtin_prog = StoreWorldProgram::parse_cli(&receipt.program)
                .ok()
                .filter(|prog| prog.canonical_name() == receipt.program);
            if let Some(prog) = builtin_prog {
                for expected_name in prog.expected_callee_names() {
                    insert_known_callee_name_isa(&mut proved_isa_required, expected_name);
                }
            }
            close_xcr0_isa_requirements(&mut proved_isa_required);
            // R22 P0 #1: Require explicit non-placeholder 64-hex `ssa_blake3` for EVERY `ssa:...`
            // or non-builtin StoreWorld program. Fallback program-label derivation is allowed ONLY
            // for explicitly allowlisted canonical compiled-in `StoreWorldProgram` names.
            let effective_ssa_blake3 = match receipt.ssa_blake3 {
                Some(ssa_h) => {
                    validate_non_placeholder_digest_linkset(&ssa_h, "ssa_blake3")?;
                    ssa_h
                }
                None => match builtin_prog {
                    Some(prog) => blake3_domain(
                        "noble-sw-builtin-spec/v1",
                        format!("{}:{}", prog.canonical_name(), receipt.semantics_blake3).as_bytes(),
                    ),
                    None => {
                        return Err(LinksetError::new(
                            E_LINKSET_MISSING_SSA_BLAKE3,
                            format!(
                                "StoreWorld PCC receipt `{}` (program=`{}`) missing required `ssa_blake3` (fallback builtin spec derivation is allowed ONLY for canonical built-in StoreWorldProgram names)",
                                receipt.fn_name, receipt.program
                            ),
                        ));
                    }
                },
            };
            validate_embedded_callee_geometry(
                "StoreWorld PCC receipt",
                &receipt.fn_name,
                receipt.caller_len,
                &code_bytes,
                &embedded_callees,
            )?;

            let verified_call_sites = validate_receipt_call_sites(
                "StoreWorld PCC receipt",
                &receipt.fn_name,
                &receipt.call_sites,
                &embedded_callees,
                false,
            )?;

            Ok(ParsedVerifiedPccReceipt {
                schema: receipt.schema,
                target_fabric: TargetFabric::X86_64,
                code_blake3: raw_code_blake3,
                verified_artifact_bytes: code_bytes.len() as u64,
                ssa_blake3: effective_ssa_blake3,
                canonical_callee_ssa_blake3: None,
                behavioral_contract_blake3: None,
                stmt_blake3: receipt.stmt_blake3,
                semantics_blake3: receipt.semantics_blake3,
                trust_model: receipt.trust_model,
                independent_kernel_recheck: ind_ok,
                v2_release_receipt_validated: v2_validated,
                proved_stack_bound: Some(receipt.static_stack_bound_bytes as u64),
                proved_step_bound: None,
                proved_caller_step_bound: None,
                bounded_step_bound: None,
                proof_scope: None,
                proved_isa_required,
                embedded_callees,
                verified_call_sites,
            })
        }
        PCC_LEAF_RECEIPT_SCHEMA => {
            let receipt: VerifyLeafPccReceipt =
                serde_json::from_value(val.clone()).map_err(|e| {
                    LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!("malformed VerifyLeafPccReceipt JSON: {e}"),
                    )
                })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            let leaf = LeafKernel::parse_cli(&receipt.leaf_name).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf PCC receipt has unknown leaf_name `{}`: {}",
                        receipt.leaf_name, e.message
                    ),
                )
            })?;
            if receipt.leaf_name != leaf.canonical_name() {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf PCC receipt leaf_name `{}` is not exact canonical `{}`",
                        receipt.leaf_name,
                        leaf.canonical_name()
                    ),
                ));
            }
            validate_non_placeholder_digest_linkset(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.elf_blake3, "elf_blake3")?;
            validate_non_placeholder_digest_linkset(
                &receipt.lean_binary_sha256,
                "lean_binary_sha256",
            )?;
            validate_pure_standard_axioms(
                &receipt.axioms,
                &format!("leaf PCC receipt for `{}`", receipt.fn_name),
            )?;

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                val.get("release_receipt").cloned(),
                receipt.release_receipt_blake3.as_deref(),
                "leaf PCC",
                &receipt.fn_name,
            )
            .map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("{}: {}", e.code, e.message),
                )
            })?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes = hex_to_bytes(&receipt.text_bytes_hex).map_err(|e| {
                        LinksetError::new(
                            E_LINKSET_UNVERIFIED_RECEIPT,
                            format!("invalid text_bytes_hex in leaf receipt: {e}"),
                        )
                    })?;
                    let ssa_b3 = decode_hex_32(&receipt.ssa_blake3, "ssa_blake3").map_err(|e| {
                        LinksetError::new(
                            E_LINKSET_UNVERIFIED_RECEIPT,
                            format!("{}: {}", e.code, e.message),
                        )
                    })?;
                    let stmt_b3 =
                        decode_hex_32(&receipt.stmt_blake3, "stmt_blake3").map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(
                        build_v2_release_receipt_check(
                            untrusted,
                            receipt.release_receipt_blake3.clone(),
                            receipt.axioms.clone(),
                            ApprovedSourceClosure::Leaf(leaf),
                            Subject::Leaf {
                                fn_name: receipt.fn_name.clone(),
                                ssa_blake3: ssa_b3,
                                elf_text_blake3,
                                stmt_blake3: stmt_b3,
                            },
                        )
                        .map_err(|e| {
                            LinksetError::new(
                                E_LINKSET_UNVERIFIED_RECEIPT,
                                format!("{}: {}", e.code, e.message),
                            )
                        })?,
                    )
                }
                None => None,
            };

            let (ind_ok, v2_validated) =
                verify_receipt_trust_and_independent_kernel(ReceiptTrustCheck {
                    receipt_kind: "leaf PCC",
                    fn_name: &receipt.fn_name,
                    trust_model: &receipt.trust_model,
                    lean_binary_sha256: &receipt.lean_binary_sha256,
                    semantics_pinned: is_pinned_leaf_semantics(
                        &receipt.leaf_name,
                        &receipt.semantics_blake3,
                    ),
                    semantics_blake3: &receipt.semantics_blake3,
                    ind_recheck: receipt
                        .independent_kernel_recheck
                        .as_ref()
                        .map(|ind| IndKernelProvenance {
                            nanoda_passed: ind.nanoda_passed,
                            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                            nanoda_declarations_checked: ind.nanoda_declarations_checked,
                            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                            export_blake3: &ind.export_blake3,
                            leanexport_sha256: &ind.leanexport_sha256,
                            nanoda_sha256: &ind.nanoda_sha256,
                            leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                            axioms: &ind.axioms,
                        }),
                    v2_release_receipt: v2_release_check.as_ref(),
                    require_independent_kernel,
                })?;

            // Canonical leaf length, byte-identity, vaddr span, stack bound, SSA spec digest,
            // and consumer-rendered Lean statement digest checks (matching `pcc_leaf.rs` &
            // `pcc_report.rs:1755-1805`; closes R18 P0-1 fake 8-byte leaf fixture bypass!).
            if receipt.text_size_bytes != leaf.expected_len() {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` text_size_bytes ({}) disagrees with canonical `{}` length ({})",
                        receipt.fn_name,
                        receipt.text_size_bytes,
                        leaf.canonical_name(),
                        leaf.expected_len()
                    ),
                ));
            }
            let code_bytes = hex_to_bytes(&receipt.text_bytes_hex).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("invalid text_bytes_hex in leaf receipt: {e}"),
                )
            })?;
            if code_bytes.len() != leaf.expected_len()
                || code_bytes.len() != receipt.text_size_bytes
            {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` decoded byte length ({}) disagrees with canonical `{}` length ({})",
                        receipt.fn_name,
                        code_bytes.len(),
                        leaf.canonical_name(),
                        leaf.expected_len()
                    ),
                ));
            }
            if hash_pcc_text_bytes(&code_bytes) != receipt.text_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` failed internal machine-code BLAKE3 self-check",
                        receipt.fn_name
                    ),
                ));
            }
            if let Some(ref mode) = receipt.extraction_mode {
                if mode != LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR
                    && mode != LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL
                {
                    return Err(LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!(
                            "leaf receipt `{}` carries unrecognized extraction_mode `{mode}`",
                            receipt.fn_name
                        ),
                    ));
                }
            }
            let expected_bytes = hex_to_bytes(canonical_leaf_text_hex(leaf)).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_LEAF_NONCANONICAL_BYTES,
                    format!("internal canonical leaf hex decode error: {e}"),
                )
            })?;
            if code_bytes != expected_bytes {
                return Err(LinksetError::new(
                    E_LINKSET_LEAF_NONCANONICAL_BYTES,
                    format!(
                        "leaf receipt `{}` machine-code bytes disagree with canonical proved `{}` bytes",
                        receipt.fn_name,
                        leaf.canonical_name()
                    ),
                ));
            }
            if receipt.vaddr_end.checked_sub(receipt.vaddr_start) != Some(leaf.expected_len() as u64)
            {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` vaddr range [0x{:x}, 0x{:x}) disagrees with canonical length ({})",
                        receipt.fn_name,
                        receipt.vaddr_start,
                        receipt.vaddr_end,
                        leaf.expected_len()
                    ),
                ));
            }
            if receipt.static_stack_bound_bytes != leaf.static_stack_bound_bytes() {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` static_stack_bound_bytes ({}) disagrees with canonical `{}` bound ({})",
                        receipt.fn_name,
                        receipt.static_stack_bound_bytes,
                        leaf.canonical_name(),
                        leaf.static_stack_bound_bytes()
                    ),
                ));
            }
            let expected_ssa = compute_leaf_ssa_blake3(leaf, &receipt.semantics_blake3);
            if receipt.ssa_blake3 != expected_ssa {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` ssa_blake3 (`{}`) disagrees with canonical leaf spec digest (`{expected_ssa}`)",
                        receipt.fn_name, receipt.ssa_blake3
                    ),
                ));
            }
            let expected_stmt =
                compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &code_bytes));
            if receipt.stmt_blake3 != expected_stmt {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "leaf receipt `{}` stmt_blake3 (`{}`) disagrees with recomputed consumer Lean statement digest (`{expected_stmt}`)",
                        receipt.fn_name, receipt.stmt_blake3
                    ),
                ));
            }
            let raw_code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();
            let canonical_callee_ssa_blake3 = canonical_builtin_ssa_for_leaf(leaf);
            let behavioral_contract_blake3 = canonical_builtin_behavioral_contract_for_leaf(leaf);

            Ok(ParsedVerifiedPccReceipt {
                schema: receipt.schema,
                target_fabric: TargetFabric::X86_64,
                code_blake3: raw_code_blake3,
                verified_artifact_bytes: code_bytes.len() as u64,
                ssa_blake3: receipt.ssa_blake3,
                canonical_callee_ssa_blake3,
                behavioral_contract_blake3,
                stmt_blake3: receipt.stmt_blake3,
                semantics_blake3: receipt.semantics_blake3,
                trust_model: receipt.trust_model,
                independent_kernel_recheck: ind_ok,
                v2_release_receipt_validated: v2_validated,
                proved_stack_bound: Some(leaf.static_stack_bound_bytes()),
                proved_step_bound: None,
                proved_caller_step_bound: None,
                bounded_step_bound: None,
                proof_scope: None,
                proved_isa_required: leaf_proved_isa(leaf),
                embedded_callees: Vec::new(),
                verified_call_sites: Vec::new(),
            })
        }
        PCC_MEM_PROOF_SCHEMA | PCC_MEM_PROOF_SCHEMA_V3 => {
            let receipt: VerifyMemPccReceipt =
                serde_json::from_value(val.clone()).map_err(|e| {
                    LinksetError::new(
                        E_LINKSET_UNVERIFIED_RECEIPT,
                        format!("malformed VerifyMemPccReceipt JSON: {e}"),
                    )
                })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "mem PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            if receipt.consumer_native_axioms_count != 0 || receipt.library_native_axioms_count != 0
            {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "mem PCC receipt for `{}` reports non-zero native axioms (consumer={}, library={})",
                        receipt.fn_name,
                        receipt.consumer_native_axioms_count,
                        receipt.library_native_axioms_count
                    ),
                ));
            }
            validate_non_placeholder_digest_linkset(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest_linkset(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest_linkset(
                &receipt.lean_binary_sha256,
                "lean_binary_sha256",
            )?;
            validate_pure_standard_axioms(
                &receipt.axioms,
                &format!("mem PCC receipt for `{}`", receipt.fn_name),
            )?;

            let (ind_ok, v2_validated) =
                verify_receipt_trust_and_independent_kernel(ReceiptTrustCheck {
                    receipt_kind: "mem PCC",
                    fn_name: &receipt.fn_name,
                    trust_model: &receipt.trust_model,
                    lean_binary_sha256: &receipt.lean_binary_sha256,
                    semantics_pinned: is_pinned_mem_semantics(
                        receipt.proof_mode,
                        &receipt.semantics_blake3,
                    ),
                    semantics_blake3: &receipt.semantics_blake3,
                    ind_recheck: receipt
                        .independent_kernel_recheck
                        .as_ref()
                        .map(|ind| IndKernelProvenance {
                            nanoda_passed: ind.nanoda_passed,
                            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                            nanoda_declarations_checked: ind.nanoda_declarations_checked,
                            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                            export_blake3: &ind.export_blake3,
                            leanexport_sha256: &ind.leanexport_sha256,
                            nanoda_sha256: &ind.nanoda_sha256,
                            leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                            axioms: &ind.axioms,
                        }),
                    v2_release_receipt: None,
                    require_independent_kernel,
                })?;

            let code_bytes = hex_to_bytes(&receipt.verified_text_bytes_hex).map_err(|e| {
                LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("invalid verified_text_bytes_hex in mem receipt: {e}"),
                )
            })?;
            if code_bytes.is_empty() || code_bytes.len() != receipt.text_size_bytes {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "mem receipt `{}` text_size_bytes ({}) disagrees with decoded byte length ({})",
                        receipt.fn_name,
                        receipt.text_size_bytes,
                        code_bytes.len()
                    ),
                ));
            }
            if hash_pcc_text_bytes(&code_bytes) != receipt.text_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!(
                        "mem receipt `{}` failed internal machine-code BLAKE3 self-check",
                        receipt.fn_name
                    ),
                ));
            }
            let raw_code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();

            let mut proved_isa_required = BTreeSet::new();
            if receipt.requires_avx2_popcnt || receipt.proof_mode.requires_avx2_popcnt() {
                insert_isa_requirement(&mut proved_isa_required, IsaRequirement::Avx2YmmXcr0);
            }
            if receipt.requires_avx512bw || receipt.proof_mode.requires_avx512bw() {
                proved_isa_required.insert("avx512bw".to_string());
                proved_isa_required.insert("xcr0_opmask".to_string());
                proved_isa_required.insert("xcr0_ymm".to_string());
                proved_isa_required.insert("xcr0_zmm".to_string());
            }
            if receipt.proof_mode == ProofMode::RespIndexAvx512 {
                insert_isa_requirement(&mut proved_isa_required, IsaRequirement::Avx512BwZmmXcr0);
                proved_isa_required.insert("bmi1".to_string());
                proved_isa_required.insert("bmi2".to_string());
            }
            close_xcr0_isa_requirements(&mut proved_isa_required);

            let (proved_step_bound, bounded_step_bound) =
                if receipt.proof_mode == ProofMode::Bounded && receipt.fuel > 0 {
                    match &receipt.proof_scope {
                        ProofScope::LoopFree => (Some(receipt.fuel as u64), None),
                        ProofScope::Bounded { lengths: _ } => (None, Some(receipt.fuel as u64)),
                        ProofScope::Unbounded {
                            max_admissible_len: _,
                        } => (None, None),
                    }
                } else {
                    (None, None)
                };

            let behavioral_contract_blake3 = match &receipt.proof_scope {
                ProofScope::Unbounded {
                    max_admissible_len: _,
                } => canonical_builtin_behavioral_contract_for_proved_impl(
                    &raw_code_blake3,
                    &receipt.ssa_blake3,
                    None,
                ),
                ProofScope::LoopFree | ProofScope::Bounded { lengths: _ } => None,
            };

            Ok(ParsedVerifiedPccReceipt {
                schema: receipt.schema,
                target_fabric: TargetFabric::X86_64,
                code_blake3: raw_code_blake3,
                verified_artifact_bytes: code_bytes.len() as u64,
                ssa_blake3: receipt.ssa_blake3,
                canonical_callee_ssa_blake3: None,
                behavioral_contract_blake3,
                stmt_blake3: receipt.stmt_blake3,
                semantics_blake3: receipt.semantics_blake3,
                trust_model: receipt.trust_model,
                independent_kernel_recheck: ind_ok,
                v2_release_receipt_validated: v2_validated,
                // Balanced RSP on return in `X86_64MemSem` does NOT prove peak stack usage.
                proved_stack_bound: None,
                proved_step_bound,
                proved_caller_step_bound: None,
                bounded_step_bound,
                proof_scope: Some(receipt.proof_scope),
                proved_isa_required,
                embedded_callees: Vec::new(),
                verified_call_sites: Vec::new(),
            })
        }
        other => Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "unsupported PCC receipt schema `{other}` (expected a verified noble-pcc receipt schema)"
            ),
        )),
    }
}

fn verify_pcc_receipt_bundle_core(
    bundle: &PccReceiptBundle,
    external_expected_envelope_blake3: Option<&str>,
    require_independent_kernel: bool,
) -> Result<VerifiedReceiptCore, LinksetError> {
    let PccReceiptBundle {
        schema,
        impl_id,
        contract_id,
        abi_id,
        target_fabric,
        artifact_blake3,
        impl_cert_blake3,
        receipt_envelope_blake3,
        isa_required,
        max_stack_bytes,
        clobbers,
        step_grade,
        pcc_receipt,
    } = bundle;

    if schema != PCC_RECEIPT_BUNDLE_SCHEMA {
        return Err(LinksetError::new(
            E_LINKSET_UNVERIFIED_RECEIPT,
            format!(
                "unsupported PCC receipt bundle schema `{schema}` (expected `{PCC_RECEIPT_BUNDLE_SCHEMA}`)"
            ),
        ));
    }

    if let Some(ext_env) = external_expected_envelope_blake3 {
        if receipt_envelope_blake3 != ext_env {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "bundle receipt_envelope_blake3 `{receipt_envelope_blake3}` != consumer-trusted `{ext_env}`"
                ),
            ));
        }
    }

    let binding = NodeReceiptBinding {
        impl_id: impl_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        target_fabric: *target_fabric,
        expected_artifact_blake3: artifact_blake3.clone(),
        impl_cert_blake3: impl_cert_blake3.clone(),
        isa_required: isa_required.clone(),
        max_stack_bytes: *max_stack_bytes,
        clobbers: clobbers.clone(),
        step_grade: *step_grade,
    };

    verify_pcc_receipt_value_with_binding_origin(
        pcc_receipt,
        &binding,
        Some(receipt_envelope_blake3.as_str()),
        require_independent_kernel,
        ReceiptVerificationOrigin::ExternalOfflineOrCommitment,
    )
}

fn verify_pcc_receipt_value_with_binding(
    pcc_receipt: &serde_json::Value,
    binding: &NodeReceiptBinding,
    expected_receipt_envelope_blake3: Option<&str>,
    require_independent_kernel: bool,
) -> Result<VerifiedReceiptCore, LinksetError> {
    verify_pcc_receipt_value_with_binding_origin(
        pcc_receipt,
        binding,
        expected_receipt_envelope_blake3,
        require_independent_kernel,
        ReceiptVerificationOrigin::ExternalOfflineOrCommitment,
    )
}

fn verify_pcc_receipt_value_with_binding_origin(
    pcc_receipt: &serde_json::Value,
    binding: &NodeReceiptBinding,
    expected_receipt_envelope_blake3: Option<&str>,
    require_independent_kernel: bool,
    origin: ReceiptVerificationOrigin,
) -> Result<VerifiedReceiptCore, LinksetError> {
    let NodeReceiptBinding {
        impl_id,
        contract_id,
        abi_id,
        target_fabric,
        expected_artifact_blake3,
        impl_cert_blake3,
        isa_required,
        max_stack_bytes,
        clobbers,
        step_grade,
    } = binding;

    if impl_id.trim().is_empty() || contract_id.trim().is_empty() || abi_id.trim().is_empty() {
        return Err(LinksetError::new(
            E_LINKSET_RECEIPT_MISMATCH,
            "PCC receipt binding requires non-empty impl_id, contract_id, and abi_id",
        ));
    }
    validate_non_placeholder_digest_linkset(expected_artifact_blake3, "artifact_blake3")?;
    validate_non_placeholder_digest_linkset(impl_cert_blake3, "impl_cert_blake3")?;

    let ParsedVerifiedPccReceipt {
        schema: verified_schema,
        target_fabric: verified_target_fabric,
        code_blake3: verified_code_blake3,
        verified_artifact_bytes,
        ssa_blake3: verified_ssa_blake3,
        canonical_callee_ssa_blake3,
        behavioral_contract_blake3,
        stmt_blake3: verified_stmt_blake3,
        semantics_blake3: verified_semantics_blake3,
        trust_model: verified_trust_model,
        independent_kernel_recheck: verified_ind_recheck,
        v2_release_receipt_validated: verified_v2_release_receipt,
        proved_stack_bound,
        proved_step_bound,
        proved_caller_step_bound,
        bounded_step_bound,
        proof_scope,
        proved_isa_required: receipt_proved_isa_required,
        embedded_callees,
        verified_call_sites,
    } = verify_pcc_receipt_value(pcc_receipt, require_independent_kernel)?;
    let receipt_blake3 = compute_pcc_receipt_blake3(pcc_receipt)?;

    if *target_fabric != verified_target_fabric {
        return Err(LinksetError::new(
            E_LINKSET_TARGET_FABRIC_MISMATCH,
            format!(
                "node `{impl_id}` binding target_fabric `{}` != verified receipt target_fabric `{}`",
                target_fabric.as_str(),
                verified_target_fabric.as_str()
            ),
        ));
    }

    if expected_artifact_blake3 != &verified_code_blake3 {
        return Err(LinksetError::new(
            E_LINKSET_RECEIPT_MISMATCH,
            format!(
                "node `{impl_id}` artifact_blake3 `{expected_artifact_blake3}` != verified receipt code_blake3 `{verified_code_blake3}`"
            ),
        ));
    }

    // If the inner receipt proves a stack/step bound, reject any disagreeing bundle claim.
    // If the inner receipt does NOT prove a stack/step bound (`None`), NEVER backfill it from
    // bundle claims — `proved_stack_bound` / `proved_step_bound` remain `None` on the sealed core!
    if let Some(proved_stack) = proved_stack_bound {
        if *max_stack_bytes != proved_stack {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "node `{impl_id}` binding max_stack_bytes={max_stack_bytes} != receipt proved static_stack_bound_bytes={proved_stack}"
                ),
            ));
        }
    }

    if let Some(proved_step) = proved_step_bound {
        if let Some(claimed_step) = *step_grade {
            if claimed_step != proved_step {
                return Err(LinksetError::new(
                    E_LINKSET_RECEIPT_MISMATCH,
                    format!(
                        "node `{impl_id}` binding step_grade={claimed_step} != receipt proved static_step_bound={proved_step}"
                    ),
                ));
            }
        }
    }

    let mut binding_isa_set: BTreeSet<String> = BTreeSet::new();
    for feat in isa_required {
        if feat.trim().is_empty() {
            return Err(LinksetError::new(
                E_LINKSET_ISA_UNPROVED_OR_MISMATCH,
                format!("node `{impl_id}` binding isa_required contains an empty feature string"),
            ));
        }
        binding_isa_set.insert(feat.clone());
    }
    if !receipt_proved_isa_required.is_subset(&binding_isa_set) {
        let missing: Vec<&String> = receipt_proved_isa_required
            .difference(&binding_isa_set)
            .collect();
        return Err(LinksetError::new(
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH,
            format!(
                "node `{impl_id}` binding isa_required {:?} omits proved receipt ISA requirement(s) {missing:?}",
                binding_isa_set
            ),
        ));
    }
    // R19 P1 #2: Keep the UNION of inner receipt ISA and authenticated envelope/binding ISA so a
    // stronger committed ISA requirement on the envelope is NEVER silently dropped!
    let proved_isa_required: BTreeSet<String> = receipt_proved_isa_required
        .union(&binding_isa_set)
        .cloned()
        .collect();

    let mut canon_clobbers = clobbers.clone();
    canon_clobbers.sort();
    canon_clobbers.dedup();

    let checker_id = PCC_CHECKER_ID_LEAN435_V1.to_string();
    let tier = VerifyTier::T1NativeBytes;
    let derived_identity = derive_in_process_node_identity_from_inputs(VerifierIdentityInputs {
        ssa_blake3: &verified_ssa_blake3,
        stmt_blake3: &verified_stmt_blake3,
        semantics_blake3: &verified_semantics_blake3,
        artifact_blake3: &verified_code_blake3,
        target_fabric: verified_target_fabric,
        proved_stack_bound,
        proved_step_bound,
        proved_isa_required: &receipt_proved_isa_required,
        checker_id: &checker_id,
        tier,
    })?;
    let computed_envelope_blake3 = compute_receipt_envelope_blake3(
        binding,
        &verified_code_blake3,
        &verified_schema,
        &receipt_blake3,
        &checker_id,
        tier,
    )?;

    if let Some(exp_env) = expected_receipt_envelope_blake3 {
        validate_non_placeholder_digest_linkset(exp_env, "receipt_envelope_blake3")?;
        if exp_env != computed_envelope_blake3 {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "node `{impl_id}` receipt_envelope_blake3 `{exp_env}` != computed `{computed_envelope_blake3}`"
                ),
            ));
        }
    }

    Ok(VerifiedReceiptCore {
        impl_id: impl_id.clone(),
        derived_impl_id: derived_identity.derived_impl_id,
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        target_fabric: verified_target_fabric,
        artifact_blake3: expected_artifact_blake3.clone(),
        code_blake3: verified_code_blake3,
        verified_artifact_bytes,
        ssa_blake3: verified_ssa_blake3,
        canonical_callee_ssa_blake3,
        behavioral_contract_blake3,
        stmt_blake3: verified_stmt_blake3,
        semantics_blake3: verified_semantics_blake3,
        impl_cert_blake3: impl_cert_blake3.clone(),
        receipt_envelope_blake3: computed_envelope_blake3,
        receipt_schema: verified_schema,
        receipt_blake3,
        checker_id,
        tier,
        verified: true,
        independent_kernel_recheck: verified_ind_recheck,
        v2_release_receipt_validated: verified_v2_release_receipt,
        trust_model: verified_trust_model,
        proved_stack_bound,
        proved_step_bound,
        proved_caller_step_bound,
        bounded_step_bound,
        proof_scope,
        receipt_proved_isa_required,
        proved_isa_required,
        clobbers: canon_clobbers,
        embedded_callees,
        verified_call_sites,
        origin,
    })
}

/// Exact integer max-flow (Edmonds-Karp) check for capacitated RX page assignment (R21 P1-1).
///
/// Bipartite flow network:
/// - `Source -> Node_i` with capacity `eff_rx_bytes[i]`
/// - `Node_i -> Page_p` (for each `p` in `node_i.rx_pages`) with capacity `eff_rx_bytes[i]`
/// - `Page_p -> Sink` with capacity `rx_page_size`
///
/// By max-flow min-cut / generalized Hall's theorem, `max_flow == sum(eff_rx_bytes)` is BOTH
/// necessary and sufficient for a feasible byte-capacity assignment across EVERY subset of RX
/// pages simultaneously (closing Astra R21 P1-1 where connected-component sums passed infeasible
/// subsets like 3 x 3072 B on `{P0, P1}` + 1 x 1024 B on `{P1, P2}`).
fn check_rx_page_capacitated_assignment(
    paged_nodes: &[(&[u64], u64)],
    rx_page_size: u64,
) -> Result<(), LinksetError> {
    if paged_nodes.is_empty() {
        return Ok(());
    }
    if rx_page_size == 0 {
        return Err(LinksetError::new(
            E_LINKSET_RX_PAGE_OVERCOMMIT,
            "rx_page_size must be > 0 for capacitated RX page assignment",
        ));
    }

    let mut distinct_pages: BTreeSet<u64> = BTreeSet::new();
    let mut total_demand: u64 = 0;
    for &(pages, demand) in paged_nodes {
        total_demand = total_demand.checked_add(demand).ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_RX_PAGE_OVERCOMMIT,
                "verified paged rx_bytes sum overflowed u64",
            )
        })?;
        for &pg in pages {
            distinct_pages.insert(pg);
        }
    }
    if total_demand == 0 {
        return Ok(());
    }

    let num_nodes = paged_nodes.len();
    let num_pages = distinct_pages.len();
    let total_page_capacity = (num_pages as u64)
        .checked_mul(rx_page_size)
        .ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_RX_PAGE_OVERCOMMIT,
                "global paged RX capacity overflowed u64",
            )
        })?;
    if total_demand > total_page_capacity {
        return Err(LinksetError::new(
            E_LINKSET_RX_PAGE_OVERCOMMIT,
            format!(
                "verified paged RX bytes {total_demand} B exceeds {num_pages} unique page(s) capacity ({total_page_capacity} B)"
            ),
        ));
    }

    let page_to_idx: BTreeMap<u64, usize> = distinct_pages
        .into_iter()
        .enumerate()
        .map(|(idx, pg)| (pg, idx))
        .collect();

    #[derive(Clone, Debug)]
    struct FlowEdge {
        to: usize,
        rev: usize,
        cap: u64,
    }

    fn add_edge(graph: &mut [Vec<FlowEdge>], from: usize, to: usize, cap: u64) {
        let rev_from = graph[to].len();
        let rev_to = graph[from].len();
        graph[from].push(FlowEdge {
            to,
            rev: rev_from,
            cap,
        });
        graph[to].push(FlowEdge {
            to: from,
            rev: rev_to,
            cap: 0,
        });
    }

    let source: usize = 0;
    let node_offset: usize = 1;
    let page_offset: usize = 1 + num_nodes;
    let sink: usize = page_offset + num_pages;
    let total_vertices: usize = sink + 1;

    let mut graph: Vec<Vec<FlowEdge>> = vec![Vec::new(); total_vertices];
    for (i, &(pages, demand)) in paged_nodes.iter().enumerate() {
        let u = node_offset + i;
        add_edge(&mut graph, source, u, demand);
        let mut seen_pages: BTreeSet<u64> = BTreeSet::new();
        for &pg in pages {
            if seen_pages.insert(pg) {
                let p_v = page_offset + page_to_idx[&pg];
                add_edge(&mut graph, u, p_v, demand);
            }
        }
    }
    for p_idx in 0..num_pages {
        add_edge(&mut graph, page_offset + p_idx, sink, rx_page_size);
    }

    let mut max_flow: u64 = 0;
    loop {
        let mut visited = vec![false; total_vertices];
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; total_vertices];
        let mut queue = VecDeque::new();
        visited[source] = true;
        queue.push_back(source);

        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            for (edge_idx, edge) in graph[u].iter().enumerate() {
                if !visited[edge.to] && edge.cap > 0 {
                    visited[edge.to] = true;
                    parent[edge.to] = Some((u, edge_idx));
                    if edge.to == sink {
                        break;
                    }
                    queue.push_back(edge.to);
                }
            }
        }

        if !visited[sink] {
            break;
        }

        let mut bottleneck = u64::MAX;
        let mut cur = sink;
        while cur != source {
            let (prev, edge_idx) = parent[cur].expect("BFS parent exists for visited sink");
            bottleneck = bottleneck.min(graph[prev][edge_idx].cap);
            cur = prev;
        }

        let mut cur = sink;
        while cur != source {
            let (prev, edge_idx) = parent[cur].expect("BFS parent exists for visited sink");
            let rev_idx = graph[prev][edge_idx].rev;
            graph[prev][edge_idx].cap -= bottleneck;
            graph[cur][rev_idx].cap = graph[cur][rev_idx]
                .cap
                .checked_add(bottleneck)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_LINKSET_RX_PAGE_OVERCOMMIT,
                        "RX page max-flow residual capacity overflowed u64",
                    )
                })?;
            cur = prev;
        }

        max_flow = max_flow.checked_add(bottleneck).ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_RX_PAGE_OVERCOMMIT,
                "RX page max-flow total flow overflowed u64",
            )
        })?;
    }

    if max_flow < total_demand {
        return Err(LinksetError::new(
            E_LINKSET_RX_PAGE_OVERCOMMIT,
            format!(
                "RX page capacitated assignment infeasible: max assignable verified bytes {max_flow} B < required {total_demand} B across {num_nodes} paged node(s) and {num_pages} unique page(s) (page_size={rx_page_size} B)"
            ),
        ));
    }

    Ok(())
}

fn embedded_callee_code_matches(
    emb: &VerifiedEmbeddedCallee,
    callee_rec: &VerifiedReceiptCore,
) -> bool {
    emb.code_blake3 == callee_rec.code_blake3 && emb.code_blake3 == callee_rec.artifact_blake3
}

/// Exact semantic `ssa_blake3` match between an embedded callee record and an attested callee
/// receipt core (R22 P0 #1).
///
/// Requires valid non-placeholder 64-hex digests on both sides and exact equality against
/// `callee_rec.ssa_blake3` (or, strictly for the 4 fixed proved `VerifyLeafPccReceipt` built-ins,
/// their unique 1-to-1 `CalleeRegistry` canonical `ssa_blake3`).
fn embedded_callee_ssa_matches(
    emb: &VerifiedEmbeddedCallee,
    callee_rec: &VerifiedReceiptCore,
) -> bool {
    if !is_valid_non_placeholder_hex64(&emb.ssa_blake3)
        || !is_valid_non_placeholder_hex64(&callee_rec.ssa_blake3)
    {
        return false;
    }
    if emb.ssa_blake3 == callee_rec.ssa_blake3 {
        return true;
    }
    if let Some(canon_ssa) = callee_rec.canonical_callee_ssa_blake3.as_deref() {
        if is_valid_non_placeholder_hex64(canon_ssa) && emb.ssa_blake3 == canon_ssa {
            return true;
        }
    }
    false
}

/// Exact behavioral contract match when an embedded callee is contract-bound via
/// `call @contract#<contract_blake3>` (`noble-pcc-contract/v1`, R22 P1 #3).
///
/// - For in-process cores (whose `contract_id` is in `noble-linkset-receipt-contract/v1`),
///   STRICTLY requires `callee_rec.behavioral_contract_blake3 == Some(expected_cb)`.
/// - For external trusted-commitment / offline cores, accepts either proved
///   `behavioral_contract_blake3 == Some(expected_cb)` or explicit committed `contract_id == expected_cb`.
/// - Never skips or weakens the contract check when `emb.contract_blake3` is `Some(...)`.
fn embedded_callee_contract_matches(
    emb: &VerifiedEmbeddedCallee,
    callee_rec: &VerifiedReceiptCore,
) -> bool {
    let Some(expected_cb) = emb.contract_blake3.as_deref() else {
        return true;
    };
    if !is_valid_non_placeholder_hex64(expected_cb) {
        return false;
    }
    match callee_rec.origin {
        ReceiptVerificationOrigin::InProcess => {
            callee_rec.behavioral_contract_blake3.as_deref() == Some(expected_cb)
        }
        ReceiptVerificationOrigin::ExternalOfflineOrCommitment => {
            callee_rec.behavioral_contract_blake3.as_deref() == Some(expected_cb)
                || callee_rec.contract_id == expected_cb
        }
    }
}

fn verified_call_site_matches_core(
    site: &VerifiedCallSiteInfo,
    callee_rec: &VerifiedReceiptCore,
) -> bool {
    let VerifiedCallSiteInfo {
        site_id: _,
        callee_index: _,
        callee_fn: _,
        callee_code_blake3,
        callee_ssa_blake3,
        callee_contract_blake3,
    } = site;

    if callee_code_blake3 != &callee_rec.code_blake3
        || callee_code_blake3 != &callee_rec.artifact_blake3
    {
        return false;
    }
    if !is_valid_non_placeholder_hex64(callee_ssa_blake3)
        || !is_valid_non_placeholder_hex64(&callee_rec.ssa_blake3)
    {
        return false;
    }
    let ssa_matches = callee_ssa_blake3 == &callee_rec.ssa_blake3
        || callee_rec
            .canonical_callee_ssa_blake3
            .as_deref()
            .is_some_and(|canon_ssa| {
                is_valid_non_placeholder_hex64(canon_ssa) && callee_ssa_blake3 == canon_ssa
            });
    if !ssa_matches {
        return false;
    }
    if let Some(expected_cb) = callee_contract_blake3.as_deref() {
        if !is_valid_non_placeholder_hex64(expected_cb) {
            return false;
        }
        let contract_matches = match callee_rec.origin {
            ReceiptVerificationOrigin::InProcess => {
                callee_rec.behavioral_contract_blake3.as_deref() == Some(expected_cb)
            }
            ReceiptVerificationOrigin::ExternalOfflineOrCommitment => {
                callee_rec.behavioral_contract_blake3.as_deref() == Some(expected_cb)
                    || callee_rec.contract_id == expected_cb
            }
        };
        if !contract_matches {
            return false;
        }
    }
    true
}

/// Checks whether a caller receipt's embedded callee entry matches a declared outgoing edge's
/// attested callee receipt core on ALL THREE bindings:
/// 1. `code_blake3` == `callee_rec.code_blake3` == `callee_rec.artifact_blake3`,
/// 2. `ssa_blake3` exact semantic match (R22 P0 #1 — prevents substituting distinct StoreWorld or
///    Linked preconditions that share identical machine bytes!), AND
/// 3. `contract_blake3` when `Some(...)` (R22 P1 #3 — supports canonical `noble-pcc-contract/v1`
///    behavioral contracts on the all-in-process admission path without weakening checks).
fn embedded_callee_matches_core(
    emb: &VerifiedEmbeddedCallee,
    callee_rec: &VerifiedReceiptCore,
) -> bool {
    embedded_callee_code_matches(emb, callee_rec)
        && embedded_callee_ssa_matches(emb, callee_rec)
        && embedded_callee_contract_matches(emb, callee_rec)
}

/// Enforces exact bidirectional dependency graph closure between `manifest.edges` and every
/// caller receipt's verified `embedded_callees` (R21 P0-1, R22 P0 #1, R22 P1 #3):
/// 1. Every `embedded_callee` in `caller_rec.embedded_callees` MUST match an outgoing edge's
///    attested callee node on `(code_blake3, ssa_blake3, contract_blake3)` — failing closed with
///    `E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH` if `code_blake3` matches but `ssa_blake3`
///    disagrees, or `E_LINKSET_UNDECLARED_EMBEDDED_CALLEE` otherwise.
/// 2. Every outgoing edge `caller -> callee` in `manifest.edges` MUST correspond to a matching
///    verified `embedded_callee` in `caller_rec.embedded_callees` — failing closed with
///    `E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH` if `code_blake3` matches but `ssa_blake3`
///    disagrees, or `E_LINKSET_UNVERIFIED_MANIFEST_EDGE` otherwise.
/// 3. Embedded-entry multiplicity (total, per-`code_blake3`, per-`(code_blake3, ssa_blake3)`, and
///    per-`(code_blake3, ssa_blake3, contract_blake3)`) MUST NOT exceed matching declared outgoing
///    edge multiplicity (while preserving legitimate reuse of one callee across several call sites).
fn check_bidirectional_depgraph_closure(
    manifest: &LinksetManifest,
    by_impl: &BTreeMap<&str, &VerifiedReceiptCore>,
) -> Result<(), LinksetError> {
    let mut outgoing_by_caller: Vec<Vec<&LinkEdge>> = vec![Vec::new(); manifest.nodes.len()];
    for edge in &manifest.edges {
        outgoing_by_caller[edge.caller_idx].push(edge);
    }

    for (caller_idx, caller_node) in manifest.nodes.iter().enumerate() {
        let caller_rec = by_impl
            .get(caller_node.impl_id.as_str())
            .expect("caller receipt presence checked above");
        let outgoing = &outgoing_by_caller[caller_idx];

        let mut outgoing_callees: Vec<(&LinkEdge, &LinkNode, &VerifiedReceiptCore)> =
            Vec::with_capacity(outgoing.len());
        for &edge in outgoing {
            let callee_node = &manifest.nodes[edge.callee_idx];
            let callee_rec = by_impl
                .get(callee_node.impl_id.as_str())
                .expect("callee receipt presence checked above");
            outgoing_callees.push((edge, callee_node, callee_rec));
        }

        // Direction 1 (Receipt -> Manifest): every verified embedded callee MUST match a declared
        // outgoing edge's attested callee node (`code_blake3`, `ssa_blake3`, and `contract_blake3`
        // when `Some`).
        let mut emb_code_counts: BTreeMap<&str, usize> = BTreeMap::new();
        let mut emb_code_ssa_groups: BTreeMap<(&str, &str), (&VerifiedEmbeddedCallee, usize)> =
            BTreeMap::new();
        let mut emb_full_groups: BTreeMap<
            (&str, &str, Option<&str>),
            (&VerifiedEmbeddedCallee, usize),
        > = BTreeMap::new();
        for emb in &caller_rec.embedded_callees {
            let matched = outgoing_callees
                .iter()
                .any(|&(_, _, callee_rec)| embedded_callee_matches_core(emb, callee_rec));
            if !matched {
                let code_matched_any = outgoing_callees
                    .iter()
                    .any(|&(_, _, callee_rec)| embedded_callee_code_matches(emb, callee_rec));
                let code_and_ssa_matched_any = outgoing_callees.iter().any(|&(_, _, callee_rec)| {
                    embedded_callee_code_matches(emb, callee_rec)
                        && embedded_callee_ssa_matches(emb, callee_rec)
                });
                if code_matched_any && !code_and_ssa_matched_any {
                    return Err(LinksetError::new(
                        E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH,
                        format!(
                            "node `{}` receipt embeds verified callee `{}` (code_blake3=`{}`, ssa_blake3=`{}`) matching code bytes of a declared outgoing edge but disagreeing on ssa_blake3",
                            caller_node.impl_id, emb.fn_name, emb.code_blake3, emb.ssa_blake3
                        ),
                    ));
                }
                return Err(LinksetError::new(
                    E_LINKSET_UNDECLARED_EMBEDDED_CALLEE,
                    format!(
                        "node `{}` receipt embeds verified callee `{}` (code_blake3=`{}`, ssa_blake3=`{}`, contract_blake3={:?}) with no matching declared outgoing edge in manifest.edges",
                        caller_node.impl_id,
                        emb.fn_name,
                        emb.code_blake3,
                        emb.ssa_blake3,
                        emb.contract_blake3
                    ),
                ));
            }
            *emb_code_counts.entry(emb.code_blake3.as_str()).or_insert(0) += 1;
            emb_code_ssa_groups
                .entry((emb.code_blake3.as_str(), emb.ssa_blake3.as_str()))
                .and_modify(|(_, c)| *c += 1)
                .or_insert((emb, 1));
            emb_full_groups
                .entry((
                    emb.code_blake3.as_str(),
                    emb.ssa_blake3.as_str(),
                    emb.contract_blake3.as_deref(),
                ))
                .and_modify(|(_, c)| *c += 1)
                .or_insert((emb, 1));
        }

        // Direction 2 (Manifest -> Receipt): every declared outgoing edge MUST correspond to a
        // verified embedded callee in the caller's receipt.
        let mut edge_code_counts: BTreeMap<&str, usize> = BTreeMap::new();
        for &(edge, callee_node, callee_rec) in &outgoing_callees {
            let matched = caller_rec
                .embedded_callees
                .iter()
                .any(|emb| embedded_callee_matches_core(emb, callee_rec));
            if !matched {
                let code_matched_any = caller_rec
                    .embedded_callees
                    .iter()
                    .any(|emb| embedded_callee_code_matches(emb, callee_rec));
                let code_and_ssa_matched_any = caller_rec.embedded_callees.iter().any(|emb| {
                    embedded_callee_code_matches(emb, callee_rec)
                        && embedded_callee_ssa_matches(emb, callee_rec)
                });
                if code_matched_any && !code_and_ssa_matched_any {
                    return Err(LinksetError::new(
                        E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH,
                        format!(
                            "manifest edge `{}`[site {}] -> `{}` (attested code_blake3=`{}`, ssa_blake3=`{}`) matches code bytes in `{}` receipt but disagrees on ssa_blake3",
                            caller_node.impl_id,
                            edge.site_id,
                            callee_node.impl_id,
                            callee_rec.code_blake3,
                            callee_rec.ssa_blake3,
                            caller_node.impl_id
                        ),
                    ));
                }
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_MANIFEST_EDGE,
                    format!(
                        "manifest edge `{}`[site {}] -> `{}` (attested code_blake3=`{}`, ssa_blake3=`{}`, contract_id=`{}`) is not backed by any verified embedded callee in `{}` receipt",
                        caller_node.impl_id,
                        edge.site_id,
                        callee_node.impl_id,
                        callee_rec.code_blake3,
                        callee_rec.ssa_blake3,
                        callee_rec.contract_id,
                        caller_node.impl_id
                    ),
                ));
            }
            *edge_code_counts
                .entry(callee_rec.code_blake3.as_str())
                .or_insert(0) += 1;
        }

        // Cardinality / multiset consistency: distinct callee code sets must agree identically,
        // and embedded callee multiplicity must not exceed declared outgoing edge multiplicity
        // across `code_blake3`, `(code_blake3, ssa_blake3)`, and `(code_blake3, ssa_blake3, contract)`.
        if caller_rec.embedded_callees.len() > outgoing_callees.len() {
            return Err(LinksetError::new(
                E_LINKSET_UNDECLARED_EMBEDDED_CALLEE,
                format!(
                    "node `{}` receipt embeds {} callee entry(ies) but manifest declares only {} outgoing edge(s)",
                    caller_node.impl_id,
                    caller_rec.embedded_callees.len(),
                    outgoing_callees.len()
                ),
            ));
        }
        for (&code_hash, &emb_cnt) in &emb_code_counts {
            let edge_cnt = edge_code_counts.get(code_hash).copied().unwrap_or(0);
            if emb_cnt > edge_cnt {
                return Err(LinksetError::new(
                    E_LINKSET_UNDECLARED_EMBEDDED_CALLEE,
                    format!(
                        "node `{}` receipt embeds {emb_cnt} callee entry(ies) for code_blake3=`{code_hash}` but manifest declares only {edge_cnt} matching outgoing edge(s)",
                        caller_node.impl_id
                    ),
                ));
            }
        }
        for (&(code_hash, ssa_hash), &(rep_emb, emb_cnt)) in &emb_code_ssa_groups {
            let edge_cnt = outgoing_callees
                .iter()
                .filter(|&&(_, _, callee_rec)| {
                    embedded_callee_code_matches(rep_emb, callee_rec)
                        && embedded_callee_ssa_matches(rep_emb, callee_rec)
                })
                .count();
            if emb_cnt > edge_cnt {
                return Err(LinksetError::new(
                    E_LINKSET_UNDECLARED_EMBEDDED_CALLEE,
                    format!(
                        "node `{}` receipt embeds {emb_cnt} callee entry(ies) for (code_blake3=`{code_hash}`, ssa_blake3=`{ssa_hash}`) but manifest declares only {edge_cnt} matching outgoing edge(s)",
                        caller_node.impl_id
                    ),
                ));
            }
        }
        for (&(code_hash, ssa_hash, emb_ctr), &(rep_emb, emb_cnt)) in &emb_full_groups {
            if let Some(ctr) = emb_ctr {
                let edge_cnt = outgoing_callees
                    .iter()
                    .filter(|&&(_, _, callee_rec)| embedded_callee_matches_core(rep_emb, callee_rec))
                    .count();
                if emb_cnt > edge_cnt {
                    return Err(LinksetError::new(
                        E_LINKSET_UNDECLARED_EMBEDDED_CALLEE,
                        format!(
                            "node `{}` receipt embeds {emb_cnt} contract-bound callee entry(ies) for (code_blake3=`{code_hash}`, ssa_blake3=`{ssa_hash}`, contract=`{ctr}`) but manifest declares only {edge_cnt} matching outgoing edge(s)",
                            caller_node.impl_id
                        ),
                    ));
                }
            }
        }
        if emb_code_counts.len() != edge_code_counts.len() {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_MANIFEST_EDGE,
                format!(
                    "node `{}` distinct embedded callee count ({}) disagrees with distinct declared outgoing edge callee count ({})",
                    caller_node.impl_id,
                    emb_code_counts.len(),
                    edge_code_counts.len()
                ),
            ));
        }

        // Direction 3 (R23 P1 #1 — Exact 1-to-1 site-level bijection):
        // Enforce exact cardinality equality AND exact per-`site_id` match between the receipt's
        // verifier-emitted `verified_call_sites` and the manifest's declared outgoing edges.
        if outgoing_callees.len() != caller_rec.verified_call_sites.len() {
            return Err(LinksetError::new(
                E_LINKSET_CALL_SITE_COUNT_MISMATCH,
                format!(
                    "node `{}` manifest declares {} outgoing call-site edge(s) but verified receipt attests {} call site(s)",
                    caller_node.impl_id,
                    outgoing_callees.len(),
                    caller_rec.verified_call_sites.len()
                ),
            ));
        }

        let mut verified_site_by_id: BTreeMap<&str, &VerifiedCallSiteInfo> = BTreeMap::new();
        for site in &caller_rec.verified_call_sites {
            if verified_site_by_id
                .insert(site.site_id.as_str(), site)
                .is_some()
            {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "node `{}` verified receipt contains duplicate call site_id `{}`",
                        caller_node.impl_id, site.site_id
                    ),
                ));
            }
        }

        let mut manifest_edge_by_site_id: BTreeMap<String, (&LinkEdge, &LinkNode, &VerifiedReceiptCore)> =
            BTreeMap::new();
        for &(edge, callee_node, callee_rec) in &outgoing_callees {
            let expected_site_id = canonical_site_id_label(edge.site_id);
            let Some(&verified_site) = verified_site_by_id.get(expected_site_id.as_str()) else {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "manifest edge `{}`[site {} -> `{expected_site_id}`] -> `{}` has no matching verified call site in `{}` receipt",
                        caller_node.impl_id,
                        edge.site_id,
                        callee_node.impl_id,
                        caller_node.impl_id
                    ),
                ));
            };
            if !verified_call_site_matches_core(verified_site, callee_rec) {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "manifest edge `{}`[site `{expected_site_id}`] -> `{}` (code=`{}`, ssa=`{}`) disagrees with receipt call site `{}` -> `{}` (code=`{}`, ssa=`{}`, contract={:?})",
                        caller_node.impl_id,
                        callee_node.impl_id,
                        callee_rec.code_blake3,
                        callee_rec.ssa_blake3,
                        verified_site.site_id,
                        verified_site.callee_fn,
                        verified_site.callee_code_blake3,
                        verified_site.callee_ssa_blake3,
                        verified_site.callee_contract_blake3
                    ),
                ));
            }
            if manifest_edge_by_site_id
                .insert(expected_site_id.clone(), (edge, callee_node, callee_rec))
                .is_some()
            {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "node `{}` manifest declares duplicate outgoing edge for `{expected_site_id}`",
                        caller_node.impl_id
                    ),
                ));
            }
        }

        for verified_site in &caller_rec.verified_call_sites {
            let Some(&(_, _, callee_rec)) =
                manifest_edge_by_site_id.get(verified_site.site_id.as_str())
            else {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "node `{}` verified receipt call site `{}` (`{}`) has no matching outgoing edge in manifest.edges",
                        caller_node.impl_id, verified_site.site_id, verified_site.callee_fn
                    ),
                ));
            };
            if !verified_call_site_matches_core(verified_site, callee_rec) {
                return Err(LinksetError::new(
                    E_LINKSET_CALL_SITE_MISMATCH,
                    format!(
                        "node `{}` verified receipt call site `{}` (`{}`) disagrees with manifest edge target",
                        caller_node.impl_id, verified_site.site_id, verified_site.callee_fn
                    ),
                ));
            }
        }
    }

    Ok(())
}

fn check_locked_with_verified_cores(
    manifest: &LinksetManifest,
    cores: &[&VerifiedReceiptCore],
    require_independent_kernel: bool,
) -> Result<LockedCheckReceipt, LinksetError> {
    check_locked_with_verified_cores_inner(manifest, cores, require_independent_kernel, None)
}

fn check_locked_with_verified_cores_inner(
    manifest: &LinksetManifest,
    cores: &[&VerifiedReceiptCore],
    require_independent_kernel: bool,
    approved_subsumptions: Option<&BTreeMap<String, (String, String)>>,
) -> Result<LockedCheckReceipt, LinksetError> {
    let mut locked = check_locked_inner(manifest, approved_subsumptions)?;
    let rx_page_size = manifest.rx_page_size.unwrap_or(DEFAULT_RX_PAGE_SIZE);
    let manifest_impl_ids: BTreeSet<&str> =
        manifest.nodes.iter().map(|n| n.impl_id.as_str()).collect();
    let mut by_impl: BTreeMap<&str, &VerifiedReceiptCore> = BTreeMap::new();
    for r in cores {
        if by_impl.insert(r.impl_id.as_str(), r).is_some() {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!("duplicate PCC receipt supplied for node `{}`", r.impl_id),
            ));
        }
        // R21 P2 #2: Reject surplus/unmatched attestations whose `impl_id` is NOT in
        // `manifest.nodes` so unrelated attestations can NEVER pollute `admission_authority`!
        if !manifest_impl_ids.contains(r.impl_id.as_str()) {
            return Err(LinksetError::new(
                E_LINKSET_SURPLUS_ATTESTATION,
                format!(
                    "surplus/unmatched PCC attestation supplied for unknown node `{}` not in manifest.nodes",
                    r.impl_id
                ),
            ));
        }
    }

    let mut proved_stack_by_idx: Vec<u64> = Vec::with_capacity(manifest.nodes.len());
    let mut distinct_rx: BTreeSet<u64> = BTreeSet::new();
    let mut paged_nodes: Vec<(&[u64], u64)> = Vec::new();
    let mut effective_unpaged_rx_bytes: u64 = 0;
    let mut effective_total_rx_bytes: u64 = 0;

    for node in &manifest.nodes {
        let Some(&rec) = by_impl.get(node.impl_id.as_str()) else {
            return Err(LinksetError::new(
                E_LINKSET_MISSING_RECEIPT,
                format!("no verified PCC receipt found for node `{}`", node.impl_id),
            ));
        };
        let VerifiedReceiptCore {
            impl_id: rec_impl_id,
            derived_impl_id: rec_derived_impl_id,
            contract_id: rec_contract_id,
            abi_id: rec_abi_id,
            target_fabric: rec_target_fabric,
            artifact_blake3: rec_artifact_blake3,
            code_blake3: rec_code_blake3,
            verified_artifact_bytes: rec_verified_artifact_bytes,
            ssa_blake3: rec_ssa_blake3,
            canonical_callee_ssa_blake3: rec_canonical_callee_ssa_blake3,
            behavioral_contract_blake3: rec_behavioral_contract_blake3,
            stmt_blake3: _rec_stmt_blake3,
            semantics_blake3: _rec_semantics_blake3,
            impl_cert_blake3: rec_impl_cert_blake3,
            receipt_envelope_blake3: rec_envelope_blake3,
            receipt_schema: _rec_receipt_schema,
            receipt_blake3: rec_receipt_blake3,
            checker_id: rec_checker_id,
            tier: rec_tier,
            verified: rec_verified,
            independent_kernel_recheck: rec_ind_recheck,
            v2_release_receipt_validated: rec_v2_release_receipt_validated,
            trust_model: rec_trust_model,
            proved_stack_bound: rec_proved_stack_bound,
            proved_step_bound: rec_proved_step_bound,
            proved_caller_step_bound: rec_proved_caller_step_bound,
            bounded_step_bound: rec_bounded_step_bound,
            proof_scope: rec_proof_scope,
            receipt_proved_isa_required: _rec_receipt_proved_isa_required,
            proved_isa_required: rec_proved_isa_required,
            clobbers: rec_clobbers_raw,
            embedded_callees: _rec_embedded_callees,
            verified_call_sites: _rec_verified_call_sites,
            origin: _rec_origin,
        } = rec;

        if !*rec_verified {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("PCC receipt for node `{rec_impl_id}` has verified=false"),
            ));
        }
        if !is_valid_non_placeholder_hex64(rec_derived_impl_id)
            || !is_valid_non_placeholder_hex64(rec_artifact_blake3)
            || !is_valid_non_placeholder_hex64(rec_code_blake3)
            || !is_valid_non_placeholder_hex64(rec_ssa_blake3)
            || rec_canonical_callee_ssa_blake3
                .as_deref()
                .is_some_and(|s| !is_valid_non_placeholder_hex64(s))
            || rec_behavioral_contract_blake3
                .as_deref()
                .is_some_and(|c| !is_valid_non_placeholder_hex64(c))
            || !is_valid_non_placeholder_hex64(rec_impl_cert_blake3)
            || !is_valid_non_placeholder_hex64(rec_envelope_blake3)
            || !is_valid_non_placeholder_hex64(rec_receipt_blake3)
            || rec_artifact_blake3 != rec_code_blake3
        {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "PCC receipt for node `{}` carries invalid/discordant cryptographic digests",
                    node.impl_id
                ),
            ));
        }
        let provenance_matches_trust_model = (*rec_v2_release_receipt_validated
            && rec_trust_model == RELEASE_TRUST_MODEL)
            || (!*rec_v2_release_receipt_validated
                && rec_trust_model == PCC_TRUST_MODEL_DUAL_KERNEL);
        if require_independent_kernel && (!*rec_ind_recheck || !provenance_matches_trust_model) {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "PCC receipt for node `{}` lacks required independent-kernel provenance (`{PCC_TRUST_MODEL_DUAL_KERNEL}` or validated v2 `{RELEASE_TRUST_MODEL}`)",
                    node.impl_id
                ),
            ));
        }

        // R19 P1 #3: Verify target_fabric on EVERY node (including single-node zero-edge manifests!).
        if *rec_target_fabric != node.target_fabric {
            return Err(LinksetError::new(
                E_LINKSET_TARGET_FABRIC_MISMATCH,
                format!(
                    "node `{}` manifest target_fabric `{}` != attested receipt target_fabric `{}`",
                    node.impl_id,
                    node.target_fabric.as_str(),
                    rec_target_fabric.as_str()
                ),
            ));
        }

        if let Some(node_art) = &node.artifact_blake3 {
            if node_art != rec_artifact_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_RECEIPT_MISMATCH,
                    format!(
                        "node `{}` artifact_blake3 `{node_art}` != receipt `{rec_artifact_blake3}`",
                        node.impl_id
                    ),
                ));
            }
        }
        if let Some(node_rec_hash) = &node.receipt_blake3 {
            if node_rec_hash != rec_receipt_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_RECEIPT_MISMATCH,
                    format!(
                        "node `{}` receipt_blake3 `{node_rec_hash}` != verified receipt `{rec_receipt_blake3}`",
                        node.impl_id
                    ),
                ));
            }
        }

        // Complete proved ISA check (R18 P1 #1 + R19 P1 #2): every hardware ISA extension
        // required by the verified inner receipt, its transitive callees, OR its committed
        // receipt envelope MUST be declared on the manifest node!
        let node_isa_set: BTreeSet<String> = node.isa_required.iter().cloned().collect();
        if !rec_proved_isa_required.is_subset(&node_isa_set) {
            let missing: Vec<&String> = rec_proved_isa_required.difference(&node_isa_set).collect();
            return Err(LinksetError::new(
                E_LINKSET_ISA_UNPROVED_OR_MISMATCH,
                format!(
                    "node `{}` manifest isa_required {:?} omits proved receipt ISA requirement(s) {missing:?}",
                    node.impl_id, node.isa_required
                ),
            ));
        }

        // R19 P1 #4: Enforce RX byte accounting against actual verified artifact byte size!
        if node.rx_bytes < *rec_verified_artifact_bytes {
            return Err(LinksetError::new(
                E_LINKSET_RX_BUDGET_BELOW_VERIFIED_BYTES,
                format!(
                    "node `{}` manifest rx_bytes={} is below verified receipt artifact size {} bytes",
                    node.impl_id, node.rx_bytes, *rec_verified_artifact_bytes
                ),
            ));
        }
        let effective_rx_bytes = node.rx_bytes.max(*rec_verified_artifact_bytes);
        effective_total_rx_bytes = effective_total_rx_bytes
            .checked_add(effective_rx_bytes)
            .ok_or_else(|| {
                LinksetError::new(
                    E_LINKSET_RX_BUDGET_EXCEEDED,
                    "verified rx_bytes sum overflowed u64",
                )
            })?;
        if node.rx_pages.is_empty() {
            effective_unpaged_rx_bytes = effective_unpaged_rx_bytes
                .checked_add(effective_rx_bytes)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_LINKSET_RX_BUDGET_EXCEEDED,
                        "verified unpaged rx_bytes sum overflowed u64",
                    )
                })?;
        } else {
            let declared_page_capacity = (node.rx_pages.len() as u64).saturating_mul(rx_page_size);
            if effective_rx_bytes > declared_page_capacity {
                return Err(LinksetError::new(
                    E_LINKSET_RX_BUDGET_EXCEEDED,
                    format!(
                        "node `{}` verified RX footprint {effective_rx_bytes} B exceeds declared {} rx_pages capacity ({declared_page_capacity} B)",
                        node.impl_id,
                        node.rx_pages.len()
                    ),
                ));
            }
            for &pg in &node.rx_pages {
                distinct_rx.insert(pg);
            }
            paged_nodes.push((node.rx_pages.as_slice(), effective_rx_bytes));
        }

        // Never-backfill proved stack bound check (R18 P1 #1): every linkset node constrains
        // `max_stack_bytes` (C2/C6); a receipt with `proved_stack_bound == None` MUST fail closed!
        let Some(proved_stack) = *rec_proved_stack_bound else {
            return Err(LinksetError::new(
                E_LINKSET_UNPROVED_RESOURCE_BOUND,
                format!(
                    "node `{}` declares max_stack_bytes={} but verified PCC receipt has proved_stack_bound=None (bundle claims cannot substitute for a proved stack bound)",
                    node.impl_id, node.max_stack_bytes
                ),
            ));
        };
        if proved_stack != node.max_stack_bytes {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "node `{}` manifest max_stack_bytes={} disagrees with receipt proved_stack_bound={proved_stack}",
                    node.impl_id, node.max_stack_bytes
                ),
            ));
        }
        proved_stack_by_idx.push(proved_stack);

        // Never-backfill proved step bound check (R18 P1 #1 + R19 P1 #1): if the manifest node
        // claims an unconditional `step_grade`, the receipt MUST have an unconditional whole-call
        // `proved_step_bound` (NEVER `None`, NEVER caller-only steps for a caller with callees,
        // and NEVER `ProofScope::Bounded`!).
        if let Some(node_steps) = node.step_grade {
            if matches!(rec_proof_scope, Some(ProofScope::Bounded { lengths: _ })) {
                return Err(LinksetError::new(
                    E_LINKSET_UNPROVED_RESOURCE_BOUND,
                    format!(
                        "node `{}` claims unconditional step_grade={node_steps} but receipt only proves ProofScope::Bounded (bounded_step_bound={rec_bounded_step_bound:?})",
                        node.impl_id
                    ),
                ));
            }
            let Some(proved_steps) = *rec_proved_step_bound else {
                return Err(LinksetError::new(
                    E_LINKSET_UNPROVED_RESOURCE_BOUND,
                    format!(
                        "node `{}` claims unconditional step_grade={node_steps} but verified PCC receipt has proved_step_bound=None (proved_caller_step_bound={rec_proved_caller_step_bound:?}, bounded_step_bound={rec_bounded_step_bound:?}; caller-only or bundle claims cannot substitute for an unconditional whole-call proved step bound)",
                        node.impl_id
                    ),
                ));
            };
            if proved_steps > node_steps {
                return Err(LinksetError::new(
                    E_LINKSET_STEP_GRADE_EXCEEDED,
                    format!(
                        "node `{}` proved_step_bound={proved_steps} exceeds manifest step_grade={node_steps}",
                        node.impl_id
                    ),
                ));
            }
            if proved_steps != node_steps {
                return Err(LinksetError::new(
                    E_LINKSET_RECEIPT_MISMATCH,
                    format!(
                        "node `{}` manifest step_grade={node_steps} disagrees with receipt proved_step_bound={proved_steps}",
                        node.impl_id
                    ),
                ));
            }
        }

        let mut rec_clobbers = rec_clobbers_raw.clone();
        rec_clobbers.sort();
        rec_clobbers.dedup();

        if rec_contract_id != &node.contract_id
            || rec_abi_id != &node.abi_id
            || rec_checker_id != &node.checker_id
            || *rec_tier != node.tier
            || rec_clobbers != node.clobbers
        {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "node `{}` manifest metadata disagrees with attested PCC receipt",
                    node.impl_id
                ),
            ));
        }
    }

    // R21 P1-1: Exact capacitated RX page assignment via integer Edmonds-Karp max-flow
    // (necessary and sufficient across EVERY subset of RX pages simultaneously!).
    check_rx_page_capacitated_assignment(&paged_nodes, rx_page_size)?;

    // R19 P1 #4: Enforce aggregate RX page & byte budgets using verified artifact sizes!
    let effective_unpaged_pages = if effective_unpaged_rx_bytes == 0 {
        0
    } else {
        effective_unpaged_rx_bytes.div_ceil(rx_page_size)
    };
    let effective_distinct_rx_pages = (distinct_rx.len() as u64)
        .checked_add(effective_unpaged_pages)
        .ok_or_else(|| {
            LinksetError::new(
                E_LINKSET_RX_BUDGET_EXCEEDED,
                "verified rx page count overflowed u64",
            )
        })?;
    if effective_distinct_rx_pages > manifest.rx_page_budget {
        return Err(LinksetError::new(
            E_LINKSET_RX_BUDGET_EXCEEDED,
            format!(
                "verified distinct RX pages {effective_distinct_rx_pages} exceeds rx_page_budget {}",
                manifest.rx_page_budget
            ),
        ));
    }
    if let Some(byte_budget) = manifest.rx_byte_budget {
        if effective_total_rx_bytes > byte_budget {
            return Err(LinksetError::new(
                E_LINKSET_RX_BUDGET_EXCEEDED,
                format!(
                    "verified total RX bytes {effective_total_rx_bytes} exceeds rx_byte_budget {byte_budget}"
                ),
            ));
        }
    }
    locked.distinct_rx_pages = effective_distinct_rx_pages;
    locked.total_rx_bytes = effective_total_rx_bytes;

    // R19 P1 #4: Recompute bottom-up exact DAG peak stack incorporating EVERY node's proved stack
    // bound (so a no-edge root with proved_stack=120 and live_stack_bytes=0 CANNOT bypass
    // `root_max_stack_bytes: 64`!).
    let mut edge_by_site: BTreeMap<(usize, u64), &LinkEdge> = BTreeMap::new();
    for edge in &manifest.edges {
        edge_by_site.insert((edge.caller_idx, edge.site_id), edge);
    }
    let mut order: Vec<usize> = (0..manifest.nodes.len()).collect();
    order.sort_by_key(|&i| manifest.nodes[i].rank);
    let mut verified_peak_stack = vec![0u64; manifest.nodes.len()];
    for u_idx in order {
        let node = &manifest.nodes[u_idx];
        let mut peak = node.live_stack_bytes.max(proved_stack_by_idx[u_idx]);
        for site in &node.callee_assumptions {
            let edge = edge_by_site
                .get(&(u_idx, site.site_id))
                .expect("edge checked in C1");
            let callee_peak = verified_peak_stack[edge.callee_idx];
            let call_total = site
                .caller_live_stack
                .checked_add(site.call_overhead)
                .and_then(|x| x.checked_add(callee_peak))
                .ok_or_else(|| {
                    LinksetError::new(
                        E_LINKSET_STACK_EXCEEDED,
                        format!(
                            "verified stack arithmetic overflow at `{}`[site {}]",
                            node.impl_id, site.site_id
                        ),
                    )
                })?;
            if call_total > peak {
                peak = call_total;
            }
        }
        if peak > node.max_stack_bytes {
            return Err(LinksetError::new(
                E_LINKSET_STACK_EXCEEDED,
                format!(
                    "node `{}` verified peak stack {peak} exceeds max_stack_bytes {}",
                    node.impl_id, node.max_stack_bytes
                ),
            ));
        }
        verified_peak_stack[u_idx] = peak;
    }

    let verified_root_peak = verified_peak_stack[manifest.root_idx];
    if let Some(root_limit) = manifest.root_max_stack_bytes {
        if verified_root_peak > root_limit {
            return Err(LinksetError::new(
                E_LINKSET_ROOT_STACK_EXCEEDED,
                format!(
                    "root verified peak stack {verified_root_peak} (proved_stack_bound={}) exceeds manifest root_max_stack_bytes {root_limit}",
                    proved_stack_by_idx[manifest.root_idx]
                ),
            ));
        }
    }
    locked.root_peak_stack_bytes = verified_root_peak;

    // Defense-in-depth edge check directly against attested callee contract, clobbers, and proved
    // resource bounds (R20 P0 #1 + R20 P1 #2).
    for edge in &manifest.edges {
        let caller = &manifest.nodes[edge.caller_idx];
        let callee = &manifest.nodes[edge.callee_idx];
        let assumed = caller
            .callee_assumptions
            .iter()
            .find(|s| s.site_id == edge.site_id)
            .expect("site existence checked in C1");
        let callee_rec = by_impl
            .get(callee.impl_id.as_str())
            .expect("callee receipt presence checked above");

        // R20 P0 #1: ALWAYS enforce non-empty `expected_contract_id` matching BOTH the manifest
        // callee AND the attested receipt's verified `contract_id` (or an independently approved
        // directional subsumption certificate when validating `CertifiedRootGraph`) — NEVER
        // bypassed by an unauthenticated manifest `expected_spec_id`!
        if callee.contract_id != callee_rec.contract_id
            || !edge_contract_matches_or_subsumed(
                edge,
                &callee_rec.contract_id,
                &assumed.expected_contract_id,
                approved_subsumptions,
            )
        {
            return Err(LinksetError::new(
                E_LINKSET_EDGE_CONTRACT_UNATTESTED,
                format!(
                    "edge `{}`[site {}] -> `{}` failed attested contract equality: expected_contract_id=`{}`, manifest callee.contract_id=`{}`, attested callee.contract_id=`{}`",
                    caller.impl_id,
                    edge.site_id,
                    callee.impl_id,
                    assumed.expected_contract_id,
                    callee.contract_id,
                    callee_rec.contract_id
                ),
            ));
        }

        // R20 P1 #2 defense-in-depth: attested callee clobbers MUST be a subset of allowed_clobbers.
        if !is_subset_str(&callee_rec.clobbers, &assumed.allowed_clobbers) {
            return Err(LinksetError::new(
                E_LINKSET_EXTRA_CLOBBER,
                format!(
                    "edge `{}`[site {}] -> `{}` attested clobbers {:?} exceed allowed {:?}",
                    caller.impl_id,
                    edge.site_id,
                    callee.impl_id,
                    callee_rec.clobbers,
                    assumed.allowed_clobbers
                ),
            ));
        }

        let Some(proved_callee_stack) = callee_rec.proved_stack_bound else {
            return Err(LinksetError::new(
                E_LINKSET_UNPROVED_RESOURCE_BOUND,
                format!(
                    "edge `{}`[site {}] -> `{}` requires max_stack_bytes<={} but callee has proved_stack_bound=None",
                    caller.impl_id, edge.site_id, callee.impl_id, assumed.max_stack_bytes
                ),
            ));
        };
        if proved_callee_stack > assumed.max_stack_bytes {
            return Err(LinksetError::new(
                E_LINKSET_STACK_EXCEEDED,
                format!(
                    "edge `{}`[site {}] -> `{}` proved_stack_bound={proved_callee_stack} exceeds assumed {}",
                    caller.impl_id, edge.site_id, callee.impl_id, assumed.max_stack_bytes
                ),
            ));
        }

        if let Some(req_steps) = assumed.step_grade {
            if matches!(
                callee_rec.proof_scope,
                Some(ProofScope::Bounded { lengths: _ })
            ) {
                return Err(LinksetError::new(
                    E_LINKSET_UNPROVED_RESOURCE_BOUND,
                    format!(
                        "edge `{}`[site {}] -> `{}` requires unconditional step_grade<={req_steps} but callee only proves ProofScope::Bounded",
                        caller.impl_id, edge.site_id, callee.impl_id
                    ),
                ));
            }
            let Some(proved_callee_steps) = callee_rec.proved_step_bound else {
                return Err(LinksetError::new(
                    E_LINKSET_UNPROVED_RESOURCE_BOUND,
                    format!(
                        "edge `{}`[site {}] -> `{}` requires unconditional step_grade<={req_steps} but callee has proved_step_bound=None",
                        caller.impl_id, edge.site_id, callee.impl_id
                    ),
                ));
            };
            if proved_callee_steps > req_steps {
                return Err(LinksetError::new(
                    E_LINKSET_STEP_GRADE_EXCEEDED,
                    format!(
                        "edge `{}`[site {}] -> `{}` proved_step_bound={proved_callee_steps} exceeds assumed {req_steps}",
                        caller.impl_id, edge.site_id, callee.impl_id
                    ),
                ));
            }
        }
    }

    // R21 P0-1: Exact bidirectional dependency graph closure between `manifest.edges` and every
    // caller receipt's verified `embedded_callees`!
    check_bidirectional_depgraph_closure(manifest, &by_impl)?;

    Ok(locked)
}

/// Offline JSON receipt-bundle consistency check: verifies `check_locked(manifest)` AND checks
/// every node against an `OfflineNodeReceiptConsistency` (never-backfill proved stack/step/ISA +
/// canonical leaf + envelope/digest consistency).
///
/// Sets `receipt_backed_nodes = 0` and `offline_consistent_nodes = manifest.nodes.len()` to make
/// clear that unanchored offline JSON does NOT establish live admission authority!
pub fn check_locked_with_offline_bundles(
    manifest: &LinksetManifest,
    bundles: &[OfflineNodeReceiptConsistency],
    require_independent_kernel: bool,
) -> Result<LockedCheckReceipt, LinksetError> {
    let cores: Vec<&VerifiedReceiptCore> = bundles.iter().map(|b| &b.core).collect();
    let mut locked =
        check_locked_with_verified_cores(manifest, &cores, require_independent_kernel)?;
    locked.receipt_backed_nodes = 0;
    locked.offline_consistent_nodes = manifest.nodes.len();
    Ok(locked)
}

/// Live receipt-backed locked verification: runs `check_locked` AND binds every node in the
/// linkset to a live `NodeReceiptAttestation` (constructed strictly via `InProcessVerifiedWitness`
/// or a required consumer-trusted external commitment), preventing both unanchored JSON forgery
/// and unproved resource/ISA backfilling!
pub fn check_locked_with_receipts(
    manifest: &LinksetManifest,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
) -> Result<LockedCheckReceipt, LinksetError> {
    let cores: Vec<&VerifiedReceiptCore> = receipts.iter().map(|r| &r.core).collect();
    let mut locked =
        check_locked_with_verified_cores(manifest, &cores, require_independent_kernel)?;
    locked.receipt_backed_nodes = manifest.nodes.len();
    locked.offline_consistent_nodes = 0;
    Ok(locked)
}

// ---------------------------------------------------------------------------
// `authorize_now`: Runtime C5 Admission Check (Without Mutating `linkset_blake3`!)
// ---------------------------------------------------------------------------

fn is_revoked_identifier(revoked_impls: &[String], candidate: &str, case_insensitive_hex: bool) -> bool {
    revoked_impls.iter().any(|r| {
        if case_insensitive_hex {
            r.eq_ignore_ascii_case(candidate)
        } else {
            r == candidate
        }
    })
}

fn check_policy_nodes(manifest: &LinksetManifest, policy: &AdmitPolicy) -> Result<(), LinksetError> {
    for node in &manifest.nodes {
        if !policy.allowed_tiers.iter().any(|t| t == &node.tier) {
            return Err(LinksetError::new(
                E_LINKSET_TIER_DISALLOWED,
                format!(
                    "node `{}` tier {:?} not in policy.allowed_tiers {:?}",
                    node.impl_id, node.tier, policy.allowed_tiers
                ),
            ));
        }
        if policy.banned_checkers.iter().any(|c| c == &node.checker_id) {
            return Err(LinksetError::new(
                E_LINKSET_BANNED_CHECKER,
                format!(
                    "node `{}` checker_id `{}` is banned by policy",
                    node.impl_id, node.checker_id
                ),
            ));
        }
        if is_revoked_identifier(&policy.revoked_impls, &node.impl_id, false) {
            return Err(LinksetError::new(
                E_LINKSET_REVOKED_CERT,
                format!("node `{}` is revoked by policy", node.impl_id),
            ));
        }
        if let Some(art) = &node.artifact_blake3 {
            if is_revoked_identifier(&policy.revoked_impls, art, true) {
                return Err(LinksetError::new(
                    E_LINKSET_REVOKED_CERT,
                    format!(
                        "node `{}` artifact_blake3 `{art}` is revoked by policy",
                        node.impl_id
                    ),
                ));
            }
        }
        if !is_subset_str(&node.isa_required, &policy.isa_profile) {
            return Err(LinksetError::new(
                E_LINKSET_ISA_UNSUPPORTED,
                format!(
                    "node `{}` requires ISA {:?} unsupported by profile {:?}",
                    node.impl_id, node.isa_required, policy.isa_profile
                ),
            ));
        }
    }
    Ok(())
}

/// Enforce live C5 policy directly against every attested `VerifiedReceiptCore` (R20 P1 #1 + ISA,
/// R21 P0-1 embedded child revocation):
/// - Revocation checks stable verifier-derived digests (`derived_impl_id`, `impl_cert_blake3`,
///   `artifact_blake3`, `code_blake3`, `ssa_blake3`) in addition to `impl_id`, so renaming
///   `node.impl_id` CANNOT bypass revocation!
/// - Revocation also checks EVERY embedded child callee in `embedded_callees` (`fn_name`,
///   `code_blake3`, `text_blake3`, `ssa_blake3`, `contract_blake3`) against `policy.revoked_impls`.
/// - Enforces `allowed_tiers`, `banned_checkers`, and complete `proved_isa_required` (including
///   OS XCR0 state requirements) against `policy.isa_profile`.
fn check_policy_verified_cores(
    cores: &[&VerifiedReceiptCore],
    policy: &AdmitPolicy,
) -> Result<(), LinksetError> {
    let profile_set: BTreeSet<String> = policy.isa_profile.iter().cloned().collect();
    for core in cores {
        let VerifiedReceiptCore {
            impl_id,
            derived_impl_id,
            contract_id: _,
            abi_id: _,
            target_fabric: _,
            artifact_blake3,
            code_blake3,
            verified_artifact_bytes: _,
            ssa_blake3,
            canonical_callee_ssa_blake3,
            behavioral_contract_blake3,
            stmt_blake3: _,
            semantics_blake3: _,
            impl_cert_blake3,
            receipt_envelope_blake3: _,
            receipt_schema: _,
            receipt_blake3: _,
            checker_id,
            tier,
            verified: _,
            independent_kernel_recheck: _,
            v2_release_receipt_validated: _,
            trust_model: _,
            proved_stack_bound: _,
            proved_step_bound: _,
            proved_caller_step_bound: _,
            bounded_step_bound: _,
            proof_scope: _,
            receipt_proved_isa_required: _,
            proved_isa_required,
            clobbers: _,
            embedded_callees,
            verified_call_sites,
            origin: _,
        } = core;

        if !policy.allowed_tiers.iter().any(|t| t == tier) {
            return Err(LinksetError::new(
                E_LINKSET_TIER_DISALLOWED,
                format!(
                    "node `{impl_id}` attested tier {tier:?} not in policy.allowed_tiers {:?}",
                    policy.allowed_tiers
                ),
            ));
        }
        if policy.banned_checkers.iter().any(|c| c == checker_id) {
            return Err(LinksetError::new(
                E_LINKSET_BANNED_CHECKER,
                format!("node `{impl_id}` attested checker_id `{checker_id}` is banned by policy"),
            ));
        }
        if is_revoked_identifier(&policy.revoked_impls, impl_id, false)
            || is_revoked_identifier(&policy.revoked_impls, derived_impl_id, true)
            || is_revoked_identifier(&policy.revoked_impls, impl_cert_blake3, true)
            || is_revoked_identifier(&policy.revoked_impls, artifact_blake3, true)
            || is_revoked_identifier(&policy.revoked_impls, code_blake3, true)
            || is_revoked_identifier(&policy.revoked_impls, ssa_blake3, true)
            || canonical_callee_ssa_blake3
                .as_deref()
                .is_some_and(|s| is_revoked_identifier(&policy.revoked_impls, s, true))
            || behavioral_contract_blake3
                .as_deref()
                .is_some_and(|c| is_revoked_identifier(&policy.revoked_impls, c, true))
        {
            return Err(LinksetError::new(
                E_LINKSET_REVOKED_CERT,
                format!(
                    "node `{impl_id}` is revoked by policy (derived_impl_id=`{derived_impl_id}`, impl_cert_blake3=`{impl_cert_blake3}`, artifact_blake3=`{artifact_blake3}`)"
                ),
            ));
        }
        // R21 P0-1: Revocation MUST apply across ALL embedded children in `embedded_callees`!
        for emb in embedded_callees {
            let VerifiedEmbeddedCallee {
                fn_name,
                code_blake3: emb_code_blake3,
                text_blake3: emb_text_blake3,
                ssa_blake3: emb_ssa_blake3,
                contract_blake3: emb_contract_blake3,
                text_offset: _,
                text_size_bytes: _,
                body_subranges: _,
            } = emb;
            let contract_revoked = emb_contract_blake3
                .as_deref()
                .is_some_and(|c| is_revoked_identifier(&policy.revoked_impls, c, true));
            if is_revoked_identifier(&policy.revoked_impls, fn_name, false)
                || is_revoked_identifier(&policy.revoked_impls, emb_code_blake3, true)
                || is_revoked_identifier(&policy.revoked_impls, emb_text_blake3, true)
                || is_revoked_identifier(&policy.revoked_impls, emb_ssa_blake3, true)
                || contract_revoked
            {
                return Err(LinksetError::new(
                    E_LINKSET_REVOKED_CERT,
                    format!(
                        "node `{impl_id}` embeds revoked callee `{fn_name}` (code_blake3=`{emb_code_blake3}`, ssa_blake3=`{emb_ssa_blake3}`, contract_blake3={emb_contract_blake3:?})"
                    ),
                ));
            }
        }
        // R23 P1 #1: Revocation MUST also apply across ALL verified call sites in `verified_call_sites`!
        for site in verified_call_sites {
            let VerifiedCallSiteInfo {
                site_id,
                callee_index: _,
                callee_fn,
                callee_code_blake3,
                callee_ssa_blake3,
                callee_contract_blake3,
            } = site;
            let contract_revoked = callee_contract_blake3
                .as_deref()
                .is_some_and(|c| is_revoked_identifier(&policy.revoked_impls, c, true));
            if is_revoked_identifier(&policy.revoked_impls, callee_fn, false)
                || is_revoked_identifier(&policy.revoked_impls, callee_code_blake3, true)
                || is_revoked_identifier(&policy.revoked_impls, callee_ssa_blake3, true)
                || contract_revoked
            {
                return Err(LinksetError::new(
                    E_LINKSET_REVOKED_CERT,
                    format!(
                        "node `{impl_id}` call site `{site_id}` invokes revoked callee `{callee_fn}` (code_blake3=`{callee_code_blake3}`, ssa_blake3=`{callee_ssa_blake3}`, contract_blake3={callee_contract_blake3:?})"
                    ),
                ));
            }
        }
        if !proved_isa_required.is_subset(&profile_set) {
            let missing: Vec<&String> = proved_isa_required.difference(&profile_set).collect();
            return Err(LinksetError::new(
                E_LINKSET_ISA_UNPROVED_OR_MISMATCH,
                format!(
                    "node `{impl_id}` proved receipt ISA requirement(s) {missing:?} unsupported by policy isa_profile {:?}",
                    policy.isa_profile
                ),
            ));
        }
    }
    Ok(())
}

/// Verifies `check_locked(manifest)` AND enforces C5 runtime admission policy (allowed tiers,
/// banned checkers, revoked certs, hardware ISA profile) without mutating `linkset_blake3`.
///
/// Honestly reports `status = "structural_policy_ok"` (`admitted = false`,
/// `certificate_bundles_verified = false`, `offline_receipt_consistency_ok = false`,
/// `admission_authority = "structural-policy-only"`) because no per-node consumer attestations
/// were resolved.
pub fn authorize_now(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
) -> Result<AdmitReceipt, LinksetError> {
    let locked = check_locked(manifest)?;
    check_policy_nodes(manifest, policy)?;
    let policy_blake3 = compute_policy_blake3(policy);
    Ok(AdmitReceipt {
        status: "structural_policy_ok".to_string(),
        admitted: false,
        structural_policy_ok: true,
        certificate_bundles_verified: false,
        offline_receipt_consistency_ok: false,
        admission_authority: ADMISSION_AUTHORITY_STRUCTURAL_ONLY.to_string(),
        linkset_blake3: locked.linkset_blake3.clone(),
        policy_blake3,
        locked,
    })
}

/// Offline JSON receipt-bundle consistency + C5 policy check.
///
/// **Honest Authority Separation (R18 P0-1):**
/// Unanchored offline JSON bundles NEVER establish live admission authority — this function ALWAYS
/// returns `status = "offline_receipt_consistency_ok"`, `admitted = false`,
/// `certificate_bundles_verified = false`, `offline_receipt_consistency_ok = true`, and
/// `admission_authority = "offline-json-consistency-only"`.
pub fn authorize_now_with_offline_bundles(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    bundles: &[OfflineNodeReceiptConsistency],
    require_independent_kernel: bool,
) -> Result<AdmitReceipt, LinksetError> {
    let locked = check_locked_with_offline_bundles(manifest, bundles, require_independent_kernel)?;
    check_policy_nodes(manifest, policy)?;
    let cores: Vec<&VerifiedReceiptCore> = bundles.iter().map(|b| &b.core).collect();
    check_policy_verified_cores(&cores, policy)?;
    let policy_blake3 = compute_policy_blake3(policy);
    Ok(AdmitReceipt {
        status: "offline_receipt_consistency_ok".to_string(),
        admitted: false,
        structural_policy_ok: true,
        certificate_bundles_verified: false,
        offline_receipt_consistency_ok: true,
        admission_authority: ADMISSION_AUTHORITY_OFFLINE_CONSISTENCY_ONLY.to_string(),
        linkset_blake3: locked.linkset_blake3.clone(),
        policy_blake3,
        locked,
    })
}

/// Live receipt-backed admission check: enforces `check_locked_with_receipts` + C5 policy,
/// returning `status = "admitted"` (`admitted = true`, `certificate_bundles_verified = true`)
/// ONLY when EVERY node's `impl_id` resolves to a live `NodeReceiptAttestation` (either verified
/// in-process via `InProcessVerifiedWitness` or anchored to a consumer-trusted external commitment)!
pub fn authorize_now_with_receipts(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
) -> Result<AdmitReceipt, LinksetError> {
    authorize_now_with_receipts_inner(manifest, policy, receipts, require_independent_kernel, None)
}

fn authorize_now_with_receipts_inner(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
    approved_subsumptions: Option<&BTreeMap<String, (String, String)>>,
) -> Result<AdmitReceipt, LinksetError> {
    let cores: Vec<&VerifiedReceiptCore> = receipts.iter().map(|r| &r.core).collect();
    let mut locked = check_locked_with_verified_cores_inner(
        manifest,
        &cores,
        require_independent_kernel,
        approved_subsumptions,
    )?;
    locked.receipt_backed_nodes = manifest.nodes.len();
    locked.offline_consistent_nodes = 0;
    check_policy_nodes(manifest, policy)?;
    check_policy_verified_cores(&cores, policy)?;
    let policy_blake3 = compute_policy_blake3(policy);

    let has_in_process = receipts
        .iter()
        .any(|r| r.authority == AttestationAuthority::InProcessVerified);
    let has_trusted_commitment = receipts
        .iter()
        .any(|r| r.authority == AttestationAuthority::ConsumerTrustedCommitment);
    let admission_authority = match (has_in_process, has_trusted_commitment) {
        (true, false) => ADMISSION_AUTHORITY_LIVE_IN_PROCESS,
        (false, true) => ADMISSION_AUTHORITY_LIVE_TRUSTED_COMMITMENT,
        (true, true) => ADMISSION_AUTHORITY_LIVE_MIXED,
        (false, false) => {
            return Err(LinksetError::new(
                E_LINKSET_MISSING_RECEIPT,
                "cannot admit empty receipt set",
            ));
        }
    };

    Ok(AdmitReceipt {
        status: "admitted".to_string(),
        admitted: true,
        structural_policy_ok: true,
        certificate_bundles_verified: true,
        offline_receipt_consistency_ok: false,
        admission_authority: admission_authority.to_string(),
        linkset_blake3: locked.linkset_blake3.clone(),
        policy_blake3,
        locked,
    })
}

/// Alias for `authorize_now_with_receipts` (live receipt-backed linkset admission).
pub fn admit_linkset_with_receipts(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
) -> Result<AdmitReceipt, LinksetError> {
    authorize_now_with_receipts(manifest, policy, receipts, require_independent_kernel)
}

// ---------------------------------------------------------------------------
// `CertifiedRootGraph`: Release-Graph Invariants & Three-Way Site Bijection
// ---------------------------------------------------------------------------

const CERTIFIED_ROOT_GRAPH_DOMAIN: &str = "noble-pcc-certified-root-graph/v1";

/// Required service obligation pinned by the release policy: `service_impl_id` MUST be reachable
/// from the single root specifically through the root's event-dispatch edge `root_event_site_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequiredServiceEdge {
    pub service_name: String,
    pub required_event_id: String,
    pub root_event_site_id: u64,
    pub service_impl_id: String,
    pub expected_contract_id: String,
}

/// Independently frozen release policy for validating a [`CertifiedRootGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootGraphReleasePolicy {
    /// Declared root `impl_id`s; MUST contain EXACTLY ONE root matching `manifest.root_idx`.
    pub declared_root_impl_ids: Vec<String>,
    /// Required services that MUST each be reachable from the root through their declared
    /// `root_event_site_id`.
    pub required_services: Vec<RequiredServiceEdge>,
    /// Live runtime C5 admission policy (allowed tiers, banned checkers, revocations, ISA profile).
    pub admit_policy: AdmitPolicy,
    /// Independently verified directional subsumption proofs:
    /// `subsumption_blake3 -> (callee_contract_id, assumed_contract_id)` for `c_new ⊑ c_old`.
    pub approved_subsumptions: BTreeMap<String, (String, String)>,
    /// Whether live receipts MUST carry independent dual-kernel recheck (`nanoda_bin` 8 MiB + paranoid).
    pub require_independent_kernel: bool,
}

/// Closed selector domain for a parsed `call_sw` / `call` site.
///
/// **TCB Invariant:** Portable `SwImportId` (`noble-sw-import/v2`) and target-specific
/// `RawArtifactBlake3` are NEVER interchangeable and NEVER compared across domains!
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParsedCallSelector {
    /// Legacy v1 target-specific raw ELF/text BLAKE3 artifact digest (64-char hex).
    RawArtifactBlake3(String),
    /// Portable single-domain `noble-sw-import/v2` [`SwImportId`], resolved strictly via
    /// authenticated [`SwImportEntry`] -> attested child receipt (`ssa_blake3` + `code_blake3`) ->
    /// exact placed ELF `RxRange`.
    PortableSwImport(SwImportId),
}

/// One parsed `call_sw` / `call` site extracted from a node's StoreWorld AST in exact source order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedCallSwSite {
    pub site_id: u64,
    pub callee_impl_id: String,
    pub selector: ParsedCallSelector,
}

impl ParsedCallSwSite {
    /// Extract all legacy v1 `CallSW` / `Call` sites directly from a parsed
    /// [`StoreWorldSsaProgram`] in exact left-to-right emission order, resolving `callee_impl_id`
    /// from `callee_name_to_impl_id`.
    pub fn extract_from_store_world_ast(
        prog: &StoreWorldSsaProgram,
        callee_name_to_impl_id: &BTreeMap<String, String>,
    ) -> Result<Vec<Self>, LinksetError> {
        let mut out = Vec::new();
        let mut next_site_id = 0u64;
        walk_sw_stmt_call_sites(
            prog.body(),
            prog,
            callee_name_to_impl_id,
            &mut next_site_id,
            &mut out,
        )?;
        Ok(out)
    }

    /// Extract all v2 portable `SwImportId` `CallSW` (and optional builtin `Call`) sites directly
    /// from a parsed [`StoreWorldSsaProgram`] in exact left-to-right emission order, authenticating
    /// every `SwImportId` selector strictly against `import_catalog` and mapping each `SwImportId`
    /// to its target `impl_id` fail-closed.
    pub fn extract_from_store_world_ast_v2(
        prog: &StoreWorldSsaProgram,
        import_catalog: &ExactImportCatalog,
        import_id_to_impl_id: &BTreeMap<SwImportId, String>,
        builtin_name_to_impl_id: &BTreeMap<String, String>,
    ) -> Result<Vec<Self>, LinksetError> {
        if !prog.sw_callees().is_empty() {
            return Err(LinksetError::new(
                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                "v2 SwImportId call-site extraction forbids legacy v1 raw_text_blake3 sw_callees",
            ));
        }
        let mut out = Vec::new();
        let mut next_site_id = 0u64;
        walk_sw_stmt_call_sites_v2(
            prog.body(),
            prog,
            import_catalog,
            import_id_to_impl_id,
            builtin_name_to_impl_id,
            &mut next_site_id,
            &mut out,
        )?;
        Ok(out)
    }
}

fn walk_sw_stmt_call_sites_v2(
    stmt: &StoreWorldStmt,
    prog: &StoreWorldSsaProgram,
    import_catalog: &ExactImportCatalog,
    import_id_to_impl_id: &BTreeMap<SwImportId, String>,
    builtin_name_to_impl_id: &BTreeMap<String, String>,
    next_site_id: &mut u64,
    out: &mut Vec<ParsedCallSwSite>,
) -> Result<(), LinksetError> {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => Ok(()),
        StoreWorldStmt::Call {
            dst: _,
            callee_idx,
            callee_hash,
            args: _,
        } => {
            let entry = prog
                .callees()
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!("StoreWorld AST Call references unknown callee_idx {callee_idx}"),
                    )
                })?;
            let impl_id = builtin_name_to_impl_id
                .get(&entry.canonical_name)
                .cloned()
                .unwrap_or_else(|| entry.canonical_name.clone());
            let site_id = *next_site_id;
            *next_site_id = next_site_id.checked_add(1).ok_or_else(|| {
                LinksetError::new(E_GRAPH_THREE_WAY_SITE_MISMATCH, "site_id overflow")
            })?;
            out.push(ParsedCallSwSite {
                site_id,
                callee_impl_id: impl_id,
                selector: ParsedCallSelector::RawArtifactBlake3(callee_hash.as_str().to_string()),
            });
            Ok(())
        }
        StoreWorldStmt::CallSW {
            dst: _,
            callee_idx,
            callee_hash,
            args: _,
        } => {
            let imp = prog
                .sw_imports()
                .iter()
                .find(|i| i.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "StoreWorld v2 AST CallSW references unknown sw_imports callee_idx {callee_idx}"
                        ),
                    )
                })?;
            if imp.import_id_hex != *callee_hash {
                return Err(LinksetError::new(
                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                    format!(
                        "StoreWorld v2 CallSW callee_hash `{callee_hash}` disagrees with sw_imports[{callee_idx}] `{}`",
                        imp.import_id_hex
                    ),
                ));
            }
            let cat_entry = import_catalog
                .resolve_selector(callee_hash.as_str())
                .map_err(|e| {
                    LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!("failed resolving portable SwImportId `{callee_hash}`: {e}"),
                    )
                })?;
            let import_id = cat_entry.import_id();
            let impl_id = import_id_to_impl_id
                .get(&import_id)
                .cloned()
                .ok_or_else(|| {
                    LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "portable SwImportId `{import_id}` (`{}`) has no mapped impl_id in graph binding table",
                            cat_entry.diagnostic_label()
                        ),
                    )
                })?;
            let site_id = *next_site_id;
            *next_site_id = next_site_id.checked_add(1).ok_or_else(|| {
                LinksetError::new(E_GRAPH_THREE_WAY_SITE_MISMATCH, "site_id overflow")
            })?;
            out.push(ParsedCallSwSite {
                site_id,
                callee_impl_id: impl_id,
                selector: ParsedCallSelector::PortableSwImport(import_id),
            });
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            walk_sw_stmt_call_sites_v2(
                then_body,
                prog,
                import_catalog,
                import_id_to_impl_id,
                builtin_name_to_impl_id,
                next_site_id,
                out,
            )?;
            walk_sw_stmt_call_sites_v2(
                else_body,
                prog,
                import_catalog,
                import_id_to_impl_id,
                builtin_name_to_impl_id,
                next_site_id,
                out,
            )
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => walk_sw_stmt_call_sites_v2(
            body,
            prog,
            import_catalog,
            import_id_to_impl_id,
            builtin_name_to_impl_id,
            next_site_id,
            out,
        ),
        StoreWorldStmt::Pair(a, b) => {
            walk_sw_stmt_call_sites_v2(
                a,
                prog,
                import_catalog,
                import_id_to_impl_id,
                builtin_name_to_impl_id,
                next_site_id,
                out,
            )?;
            walk_sw_stmt_call_sites_v2(
                b,
                prog,
                import_catalog,
                import_id_to_impl_id,
                builtin_name_to_impl_id,
                next_site_id,
                out,
            )
        }
    }
}

fn walk_sw_stmt_call_sites(
    stmt: &StoreWorldStmt,
    prog: &StoreWorldSsaProgram,
    callee_name_to_impl_id: &BTreeMap<String, String>,
    next_site_id: &mut u64,
    out: &mut Vec<ParsedCallSwSite>,
) -> Result<(), LinksetError> {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => Ok(()),
        StoreWorldStmt::Call {
            dst: _,
            callee_idx,
            callee_hash,
            args: _,
        } => {
            let entry = prog.callees().get(*callee_idx).ok_or_else(|| {
                LinksetError::new(
                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                    format!(
                        "StoreWorld AST Call references out-of-range callee_idx {callee_idx}"
                    ),
                )
            })?;
            let impl_id = callee_name_to_impl_id
                .get(&entry.canonical_name)
                .cloned()
                .unwrap_or_else(|| entry.canonical_name.clone());
            let site_id = *next_site_id;
            *next_site_id = next_site_id.checked_add(1).ok_or_else(|| {
                LinksetError::new(E_GRAPH_THREE_WAY_SITE_MISMATCH, "site_id overflow")
            })?;
            out.push(ParsedCallSwSite {
                site_id,
                callee_impl_id: impl_id,
                selector: ParsedCallSelector::RawArtifactBlake3(callee_hash.as_str().to_string()),
            });
            Ok(())
        }
        StoreWorldStmt::CallSW {
            dst: _,
            callee_idx,
            callee_hash,
            args: _,
        } => {
            let entry = prog.sw_callees().get(*callee_idx).ok_or_else(|| {
                LinksetError::new(
                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                    format!(
                        "StoreWorld AST CallSW references out-of-range callee_idx {callee_idx}"
                    ),
                )
            })?;
            let impl_id = callee_name_to_impl_id
                .get(&entry.canonical_name)
                .cloned()
                .unwrap_or_else(|| entry.canonical_name.clone());
            let site_id = *next_site_id;
            *next_site_id = next_site_id.checked_add(1).ok_or_else(|| {
                LinksetError::new(E_GRAPH_THREE_WAY_SITE_MISMATCH, "site_id overflow")
            })?;
            out.push(ParsedCallSwSite {
                site_id,
                callee_impl_id: impl_id,
                selector: ParsedCallSelector::RawArtifactBlake3(callee_hash.as_str().to_string()),
            });
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            walk_sw_stmt_call_sites(then_body, prog, callee_name_to_impl_id, next_site_id, out)?;
            walk_sw_stmt_call_sites(else_body, prog, callee_name_to_impl_id, next_site_id, out)
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => walk_sw_stmt_call_sites(body, prog, callee_name_to_impl_id, next_site_id, out),
        StoreWorldStmt::Pair(a, b) => {
            walk_sw_stmt_call_sites(a, prog, callee_name_to_impl_id, next_site_id, out)?;
            walk_sw_stmt_call_sites(b, prog, callee_name_to_impl_id, next_site_id, out)
        }
    }
}

/// LoaderImage placement + parsed `call_sw` call sites for one node in a `LinksetManifest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootGraphNodeBinding {
    pub impl_id: String,
    /// Optional authenticated [`SwImportEntry`] (minted exclusively by `ExactImportCatalog::register`)
    /// binding a portable `SwImportId` (`noble-sw-import/v2`) to this child node's attested
    /// `ssa_blake3` -> attested `code_blake3` -> exact placed ELF `RxRange`.
    /// Required whenever any incoming edge selects this node via
    /// [`ParsedCallSelector::PortableSwImport`].
    pub sw_import_entry: Option<SwImportEntry>,
    /// Verified executable range bound strictly to the `&LoaderImage<StaticPvh>` being certified.
    /// For composite/linked nodes this is the full linked-image range (`root_linked_range`).
    pub rx_range: RxRange,
    /// Exact entry virtual address of this node (MUST equal `rx_range.vaddr()`).
    pub entry_vaddr: u64,
    /// For contiguous composite nodes whose `rx_range` embeds child blobs after the caller prefix,
    /// specifies the exact caller-only non-padding prefix length
    /// `[entry_vaddr, entry_vaddr + caller_code_len)` decoded for outgoing `call rel32` sites and
    /// counted in the consumer-derived non-padding body union. `None` uses the entire `rx_range`.
    pub caller_code_len: Option<u64>,
    /// Parsed `call_sw` sites of this node in exact `site_id` / emission order.
    pub parsed_call_sw_sites: Vec<ParsedCallSwSite>,
}

/// Private-constructor release witness certifying an entire connected OS root graph against
/// an immutable `&LoaderImage<StaticPvh>`, live [`NodeReceiptAttestation`]s, and
/// [`RootGraphReleasePolicy`].
///
/// - ALL fields are private.
/// - Intentionally does NOT implement `Deserialize` or `Default`.
/// - Minted ONLY by [`CertifiedRootGraph::validate`] / [`CertifiedRootGraph::validate_with_import_catalog`].
/// - Retains BOTH full linked-image identity ([`Self::root_linked_range`]) AND exact
///   consumer-derived non-padding body union ([`Self::proven_body_ranges`],
///   [`Self::proven_body_union_bytes`]), strictly excluding inter-function `0xCC` alignment padding!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedRootGraph {
    image_blake3: [u8; 32],
    image_generation: u64,
    linkset_blake3: String,
    policy_blake3: String,
    root_idx: usize,
    root_impl_id: String,
    root_entry_vaddr: u64,
    root_rx_range: RxRange,
    root_caller_body_range: RxRange,
    nonroot_rx_ranges: Vec<RxRange>,
    proven_body_ranges: Vec<RxRange>,
    proven_body_union_bytes: u64,
    root_padding_bytes: u64,
    node_count: usize,
    edge_count: usize,
    verified_three_way_sites: usize,
    required_services_verified: usize,
    root_peak_stack_bytes: u64,
    distinct_rx_pages: u64,
    total_rx_bytes: u64,
    total_arena_bytes: u64,
    import_catalog_verified: bool,
    admit_receipt: AdmitReceipt,
    graph_blake3: [u8; 32],
    _sealed: (),
}

impl CertifiedRootGraph {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn linkset_blake3(&self) -> &str {
        &self.linkset_blake3
    }

    pub fn policy_blake3(&self) -> &str {
        &self.policy_blake3
    }

    pub fn root_idx(&self) -> usize {
        self.root_idx
    }

    pub fn root_impl_id(&self) -> &str {
        &self.root_impl_id
    }

    pub fn root_entry_vaddr(&self) -> u64 {
        self.root_entry_vaddr
    }

    /// Full linked-image executable range of the certified root (alias for [`Self::root_linked_range`]).
    pub fn root_rx_range(&self) -> &RxRange {
        &self.root_rx_range
    }

    /// Full linked-image executable range of the certified root (`root_linked_range`, matching the
    /// root attestation's `code_blake3` including embedded children and verified `0xCC` padding).
    pub fn root_linked_range(&self) -> &RxRange {
        &self.root_rx_range
    }

    /// Exact caller-only non-padding body range `[root_entry_vaddr, root_entry_vaddr + caller_code_len)`.
    pub fn root_caller_body_range(&self) -> &RxRange {
        &self.root_caller_body_range
    }

    /// Sorted pairwise-disjoint executable body ranges of all certified non-root child nodes.
    pub fn nonroot_rx_ranges(&self) -> &[RxRange] {
        &self.nonroot_rx_ranges
    }

    /// Exact consumer-derived **non-padding body union** components (`caller_body ∪ child_bodies`),
    /// sorted by `(vaddr, len)` and pairwise disjoint, strictly excluding inter-function `0xCC`
    /// alignment padding so `unverified_rx_bytes = total_exec_rx_bytes - proven_body_union_bytes`
    /// never credits padding!
    pub fn proven_body_ranges(&self) -> &[RxRange] {
        &self.proven_body_ranges
    }

    /// Exact byte count of the non-padding body union (`caller_body ∪ child_bodies`).
    pub fn proven_body_union_bytes(&self) -> u64 {
        self.proven_body_union_bytes
    }

    /// Exact verified inter-function `0xCC` alignment padding bytes inside `root_linked_range`
    /// that are excluded from [`Self::proven_body_union_bytes`].
    pub fn root_padding_bytes(&self) -> u64 {
        self.root_padding_bytes
    }

    pub fn node_count(&self) -> usize {
        self.node_count
    }

    pub fn edge_count(&self) -> usize {
        self.edge_count
    }

    pub fn verified_three_way_sites(&self) -> usize {
        self.verified_three_way_sites
    }

    pub fn required_services_verified(&self) -> usize {
        self.required_services_verified
    }

    pub fn root_peak_stack_bytes(&self) -> u64 {
        self.root_peak_stack_bytes
    }

    pub fn distinct_rx_pages(&self) -> u64 {
        self.distinct_rx_pages
    }

    pub fn total_rx_bytes(&self) -> u64 {
        self.total_rx_bytes
    }

    pub fn total_arena_bytes(&self) -> u64 {
        self.total_arena_bytes
    }

    /// True ONLY when this [`CertifiedRootGraph`] was minted via
    /// [`Self::validate_with_import_catalog`] against a consumer-owned [`ExactImportCatalog`].
    pub const fn is_import_catalog_verified(&self) -> bool {
        self.import_catalog_verified
    }

    pub fn admit_receipt(&self) -> &AdmitReceipt {
        &self.admit_receipt
    }

    pub fn graph_blake3(&self) -> [u8; 32] {
        self.graph_blake3
    }

    /// Validate all release-graph invariants on `manifest` against immutable `image`, live
    /// `receipts`, per-node image/AST `node_bindings`, and frozen `policy`:
    ///
    /// 1. Exactly ONE required root (`E_GRAPH_MISSING_OR_MULTIPLE_ROOTS`),
    /// 2. Zero cycles (both explicit DFS and strict rank decrease, `E_GRAPH_CYCLE_DETECTED`),
    /// 3. Every required service reachable from the root specifically through its required event
    ///    edge (`E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE`),
    /// 4. Zero disconnected/orphan nodes (`E_GRAPH_DISCONNECTED_NODE`),
    /// 5. Exact three-way correspondence between parsed `call_sw` sites (supporting both legacy
    ///    `RawArtifactBlake3` and portable `SwImportId` -> authenticated `SwImportEntry` ->
    ///    attested child `NodeReceiptAttestation` -> exact placed ELF `RxRange`!), decoded ELF
    ///    `call rel32` sites, and locked linkset edges (`E_GRAPH_THREE_WAY_SITE_MISMATCH`),
    /// 6. Directional subsumption (`c_new ⊑ c_old`) + revocation checks on every child edge, plus
    ///    full live receipt-backed `authorize_now_with_receipts` admission (`C1`–`C7` + `C5` +
    ///    rank/site/state-token/resource bounds + bidirectional depgraph closure),
    /// 7. Exact consumer-derived non-padding body union (`caller_body ∪ child_bodies`, verifying
    ///    every inter-function gap byte inside composite linked ranges is strictly `0xCC` and
    ///    excluding padding from `proven_body_union_bytes`).
    pub fn validate(
        image: &LoaderImage<StaticPvh>,
        manifest: &LinksetManifest,
        policy: &RootGraphReleasePolicy,
        receipts: &[NodeReceiptAttestation],
        node_bindings: &[RootGraphNodeBinding],
    ) -> Result<Self, LinksetError> {
        Self::validate_inner(image, manifest, policy, receipts, node_bindings, None)
    }

    /// Same as [`Self::validate`], additionally cross-checking every portable `SwImportId` edge
    /// and node [`SwImportEntry`] directly against the consumer-owned [`ExactImportCatalog`].
    pub fn validate_with_import_catalog(
        image: &LoaderImage<StaticPvh>,
        manifest: &LinksetManifest,
        policy: &RootGraphReleasePolicy,
        receipts: &[NodeReceiptAttestation],
        node_bindings: &[RootGraphNodeBinding],
        import_catalog: &ExactImportCatalog,
    ) -> Result<Self, LinksetError> {
        Self::validate_inner(
            image,
            manifest,
            policy,
            receipts,
            node_bindings,
            Some(import_catalog),
        )
    }

    fn validate_inner(
        image: &LoaderImage<StaticPvh>,
        manifest: &LinksetManifest,
        policy: &RootGraphReleasePolicy,
        receipts: &[NodeReceiptAttestation],
        node_bindings: &[RootGraphNodeBinding],
        import_catalog: Option<&ExactImportCatalog>,
    ) -> Result<Self, LinksetError> {
        // Exhaustive destructuring of RootGraphReleasePolicy (ZERO `..` wildcards!).
        let RootGraphReleasePolicy {
            ref declared_root_impl_ids,
            ref required_services,
            ref admit_policy,
            ref approved_subsumptions,
            require_independent_kernel,
        } = *policy;

        // 1. Exactly ONE required root (`E_GRAPH_MISSING_OR_MULTIPLE_ROOTS`).
        if declared_root_impl_ids.len() != 1 {
            return Err(LinksetError::new(
                E_GRAPH_MISSING_OR_MULTIPLE_ROOTS,
                format!(
                    "release policy must declare exactly 1 root, got {}",
                    declared_root_impl_ids.len()
                ),
            ));
        }
        let expected_root_id = declared_root_impl_ids[0].trim();
        if expected_root_id.is_empty() {
            return Err(LinksetError::new(
                E_GRAPH_MISSING_OR_MULTIPLE_ROOTS,
                "declared root impl_id must be non-empty",
            ));
        }
        if manifest.nodes.is_empty() || manifest.root_idx >= manifest.nodes.len() {
            return Err(LinksetError::new(
                E_GRAPH_MISSING_OR_MULTIPLE_ROOTS,
                format!(
                    "manifest root_idx {} invalid for {} node(s)",
                    manifest.root_idx,
                    manifest.nodes.len()
                ),
            ));
        }
        let matching_roots = manifest
            .nodes
            .iter()
            .filter(|n| n.impl_id == expected_root_id)
            .count();
        if matching_roots != 1 || manifest.nodes[manifest.root_idx].impl_id != expected_root_id {
            return Err(LinksetError::new(
                E_GRAPH_MISSING_OR_MULTIPLE_ROOTS,
                format!(
                    "manifest must contain exactly one root `{expected_root_id}` at root_idx {} (found {matching_roots}, root_idx holds `{}`)",
                    manifest.root_idx, manifest.nodes[manifest.root_idx].impl_id
                ),
            ));
        }

        // Build adjacency list & validate edge index bounds.
        let n = manifest.nodes.len();
        let mut adj: Vec<Vec<(u64, usize)>> = vec![Vec::new(); n];
        let mut idx_by_impl: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, node) in manifest.nodes.iter().enumerate() {
            if idx_by_impl.insert(node.impl_id.as_str(), i).is_some() {
                return Err(LinksetError::new(
                    E_LINKSET_UNSORTED_NODES,
                    format!("duplicate node impl_id `{}` in manifest", node.impl_id),
                ));
            }
        }
        for edge in &manifest.edges {
            if edge.caller_idx >= n || edge.callee_idx >= n {
                return Err(LinksetError::new(
                    E_LINKSET_DANGLING_EDGE,
                    format!(
                        "edge ({}, site={}) -> {} out of range for {n} nodes",
                        edge.caller_idx, edge.site_id, edge.callee_idx
                    ),
                ));
            }
            adj[edge.caller_idx].push((edge.site_id, edge.callee_idx));
        }

        // 2. Zero cycles: explicit 3-color DFS across ALL nodes + strict rank decrease (`E_GRAPH_CYCLE_DETECTED`).
        let mut color = vec![0u8; n]; // 0 = white, 1 = gray, 2 = black
        for start in 0..n {
            if color[start] == 0 {
                detect_cycle_dfs(start, &adj, &mut color, manifest)?;
            }
        }
        for edge in &manifest.edges {
            let caller = &manifest.nodes[edge.caller_idx];
            let callee = &manifest.nodes[edge.callee_idx];
            if callee.rank >= caller.rank {
                return Err(LinksetError::new(
                    E_GRAPH_CYCLE_DETECTED,
                    format!(
                        "strict rank ordering violated on edge `{}` (rank {}) -> `{}` (rank {})",
                        caller.impl_id, caller.rank, callee.impl_id, callee.rank
                    ),
                ));
            }
        }

        // 3. Every required service MUST exist AND be reachable from the single root specifically
        //    through its declared `root_event_site_id` (`E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE`).
        let mut required_service_indices: BTreeSet<usize> = BTreeSet::new();
        for req in required_services {
            let RequiredServiceEdge {
                ref service_name,
                ref required_event_id,
                root_event_site_id,
                ref service_impl_id,
                ref expected_contract_id,
            } = *req;
            if service_name.trim().is_empty()
                || required_event_id.trim().is_empty()
                || service_impl_id.trim().is_empty()
                || expected_contract_id.trim().is_empty()
            {
                return Err(LinksetError::new(
                    E_GRAPH_POLICY_INVALID,
                    "RequiredServiceEdge fields must all be non-empty",
                ));
            }
            let Some(&svc_idx) = idx_by_impl.get(service_impl_id.as_str()) else {
                return Err(LinksetError::new(
                    E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE,
                    format!(
                        "required service `{service_name}` (`{service_impl_id}`) for event `{required_event_id}` is missing from linkset"
                    ),
                ));
            };
            required_service_indices.insert(svc_idx);

            let svc_node = &manifest.nodes[svc_idx];
            if svc_node.contract_id != *expected_contract_id {
                let mut found_valid_sub = false;
                let mut found_revoked_sub = false;
                for (sub_h, (c_new, c_old)) in approved_subsumptions {
                    if c_new == &svc_node.contract_id && c_old == expected_contract_id {
                        if is_revoked_identifier(&admit_policy.revoked_impls, sub_h, true) {
                            found_revoked_sub = true;
                        } else {
                            found_valid_sub = true;
                        }
                    }
                }
                if !found_valid_sub {
                    if found_revoked_sub {
                        return Err(LinksetError::new(
                            E_LINKSET_REVOKED_CERT,
                            format!(
                                "required service `{service_name}` (`{service_impl_id}`) directional subsumption proof is revoked by policy"
                            ),
                        ));
                    }
                    return Err(LinksetError::new(
                        E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED,
                        format!(
                            "required service `{service_name}` (`{service_impl_id}`) contract `{}` does not match or refine policy expected_contract_id `{expected_contract_id}`",
                            svc_node.contract_id
                        ),
                    ));
                }
            }

            // Locate the root's exact outgoing event edge `root_event_site_id`.
            let Some(&(_, first_hop)) = adj[manifest.root_idx]
                .iter()
                .find(|&&(sid, _)| sid == root_event_site_id)
            else {
                return Err(LinksetError::new(
                    E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE,
                    format!(
                        "required service `{service_name}` (`{service_impl_id}`) has no root event edge at site_id {root_event_site_id} for event `{required_event_id}`"
                    ),
                ));
            };

            // BFS from `first_hop` to prove `svc_idx` is reachable specifically via `root_event_site_id`.
            let mut seen_from_event = vec![false; n];
            let mut q = VecDeque::new();
            seen_from_event[first_hop] = true;
            q.push_back(first_hop);
            while let Some(u) = q.pop_front() {
                if u == svc_idx {
                    break;
                }
                for &(_, v) in &adj[u] {
                    if !seen_from_event[v] {
                        seen_from_event[v] = true;
                        q.push_back(v);
                    }
                }
            }
            if !seen_from_event[svc_idx] {
                return Err(LinksetError::new(
                    E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE,
                    format!(
                        "required service `{service_name}` (`{service_impl_id}`) is dormant/unreachable through root event `{required_event_id}` (site_id {root_event_site_id})"
                    ),
                ));
            }
        }

        // 4. Zero disconnected / orphan nodes (`E_GRAPH_DISCONNECTED_NODE`).
        let mut reachable = vec![false; n];
        let mut q = VecDeque::new();
        reachable[manifest.root_idx] = true;
        q.push_back(manifest.root_idx);
        while let Some(u) = q.pop_front() {
            for &(_, v) in &adj[u] {
                if !reachable[v] {
                    reachable[v] = true;
                    q.push_back(v);
                }
            }
        }
        for (i, &is_reached) in reachable.iter().enumerate() {
            if !is_reached {
                let node_id = &manifest.nodes[i].impl_id;
                if required_service_indices.contains(&i) {
                    return Err(LinksetError::new(
                        E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE,
                        format!("required service node `{node_id}` is unreachable from root"),
                    ));
                }
                return Err(LinksetError::new(
                    E_GRAPH_DISCONNECTED_NODE,
                    format!(
                        "orphan/disconnected node[{i}] (`{node_id}`) is unreachable from root `{expected_root_id}`"
                    ),
                ));
            }
        }

        // 5. Bind EVERY manifest node 1-to-1 to a verified RxRange inside this exact LoaderImage
        //    (zero detached bytes!) and verify EXACT three-way correspondence between:
        //    (a) parsed `call_sw` sites, (b) decoded ELF `call rel32` sites, (c) locked linkset edges!
        if node_bindings.len() != n {
            return Err(LinksetError::new(
                E_GRAPH_IMAGE_BINDING_MISMATCH,
                format!(
                    "expected {} node bindings matching manifest.nodes, got {}",
                    n,
                    node_bindings.len()
                ),
            ));
        }
        let mut binding_by_impl: BTreeMap<&str, &RootGraphNodeBinding> = BTreeMap::new();
        for b in node_bindings {
            let RootGraphNodeBinding {
                ref impl_id,
                ref sw_import_entry,
                rx_range,
                entry_vaddr,
                caller_code_len,
                parsed_call_sw_sites: _,
            } = *b;
            if let (Some(catalog), Some(entry)) = (import_catalog, sw_import_entry.as_ref()) {
                let resolved = catalog.resolve_exact(&entry.import_id()).map_err(|e| {
                    LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{impl_id}` sw_import_entry `{}` not in supplied ExactImportCatalog: {e}",
                            entry.import_id()
                        ),
                    )
                })?;
                if resolved != entry {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{impl_id}` sw_import_entry `{}` disagrees with ExactImportCatalog entry",
                            entry.import_id()
                        ),
                    ));
                }
            }
            if !idx_by_impl.contains_key(impl_id.as_str()) {
                return Err(LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!("node binding supplied for unknown impl_id `{impl_id}`"),
                ));
            }
            if binding_by_impl.insert(impl_id.as_str(), b).is_some() {
                return Err(LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!("duplicate node binding for `{impl_id}`"),
                ));
            }
            if rx_range.image_blake3() != image.image_blake3()
                || rx_range.image_generation() != image.image_generation()
            {
                return Err(LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!(
                        "node `{impl_id}` RxRange is detached from the supplied LoaderImage<StaticPvh>"
                    ),
                ));
            }
            if entry_vaddr != rx_range.vaddr() {
                return Err(LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!(
                        "node `{impl_id}` entry_vaddr 0x{entry_vaddr:x} != rx_range.vaddr 0x{:x}",
                        rx_range.vaddr()
                    ),
                ));
            }
            if let Some(clen) = caller_code_len {
                if clen == 0 || clen > rx_range.len() {
                    return Err(LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        format!(
                            "node `{impl_id}` caller_code_len {clen} invalid for rx_range len {}",
                            rx_range.len()
                        ),
                    ));
                }
            }
        }

        // Enforce pairwise disjoint own code ranges & unique entry_vaddr across ALL distinct nodes
        // so two services can NEVER alias the same executable function body!
        let mut own_code_ranges: Vec<(&str, RxRange)> = Vec::with_capacity(n);
        for node in &manifest.nodes {
            let binding = binding_by_impl[node.impl_id.as_str()];
            let own_rx = match binding.caller_code_len {
                Some(clen) => image.rx_range(binding.rx_range.vaddr(), clen).map_err(|e| {
                    LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        format!(
                            "node `{}` caller prefix invalid in LoaderImage: {e}",
                            node.impl_id
                        ),
                    )
                })?,
                None => binding.rx_range,
            };
            for &(prev_id, prev_rx) in &own_code_ranges {
                noble_pcc_core::interval_math::ensure_ranges_disjoint(
                    prev_rx.vaddr(),
                    prev_rx.len(),
                    own_rx.vaddr(),
                    own_rx.len(),
                )
                .map_err(|e| {
                    LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        format!(
                            "node `{}` own executable range [0x{:x}..+0x{:x}) overlaps node `{prev_id}` [0x{:x}..+0x{:x}): {e:?}",
                            node.impl_id,
                            own_rx.vaddr(),
                            own_rx.len(),
                            prev_rx.vaddr(),
                            prev_rx.len()
                        ),
                    )
                })?;
            }
            own_code_ranges.push((node.impl_id.as_str(), own_rx));
        }

        // Index live attestations early so portable `SwImportId` edges resolve strictly through:
        // `SwImportId -> authenticated SwImportEntry -> attested child receipt (ssa_blake3 + code_blake3) -> exact placed ELF RxRange`.
        let mut rec_by_impl: BTreeMap<&str, &NodeReceiptAttestation> = BTreeMap::new();
        for r in receipts {
            if rec_by_impl.insert(r.impl_id(), r).is_some() {
                return Err(LinksetError::new(
                    E_LINKSET_UNVERIFIED_RECEIPT,
                    format!("duplicate live attestation supplied for `{}`", r.impl_id()),
                ));
            }
        }

        // Group locked edges per caller sorted strictly by `site_id`.
        let mut locked_edges_by_caller: Vec<Vec<&LinkEdge>> = vec![Vec::new(); n];
        for edge in &manifest.edges {
            locked_edges_by_caller[edge.caller_idx].push(edge);
        }
        for edges in &mut locked_edges_by_caller {
            edges.sort_by_key(|e| e.site_id);
        }

        let mut verified_three_way_sites = 0usize;
        let mut raw_artifact_edge_count = 0usize;
        let mut portable_sw_import_edge_count = 0usize;
        for (u_idx, node) in manifest.nodes.iter().enumerate() {
            let binding = binding_by_impl.get(node.impl_id.as_str()).ok_or_else(|| {
                LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!("missing node binding for `{}`", node.impl_id),
                )
            })?;
            let scan_rx = match binding.caller_code_len {
                Some(clen) => image.rx_range(binding.rx_range.vaddr(), clen).map_err(|e| {
                    LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        format!("node `{}` caller prefix invalid in LoaderImage: {e}", node.impl_id),
                    )
                })?,
                None => binding.rx_range,
            };

            let decoded_elf_calls = decode_direct_call_rel32_sites(image, &scan_rx).map_err(|e| {
                LinksetError::new(
                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                    format!(
                        "failed decoding x86-64 direct call rel32 sites for node `{}`: {e}",
                        node.impl_id
                    ),
                )
            })?;

            let parsed_sites = &binding.parsed_call_sw_sites;
            for w in parsed_sites.windows(2) {
                if w[0].site_id >= w[1].site_id {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{}` parsed_call_sw_sites not strictly sorted by site_id",
                            node.impl_id
                        ),
                    ));
                }
            }

            let locked_edges = &locked_edges_by_caller[u_idx];
            if parsed_sites.len() != decoded_elf_calls.len()
                || decoded_elf_calls.len() != locked_edges.len()
            {
                return Err(LinksetError::new(
                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                    format!(
                        "node `{}` three-way site count mismatch: parsed_call_sw={}, decoded_elf_call_rel32={}, locked_edges={}",
                        node.impl_id,
                        parsed_sites.len(),
                        decoded_elf_calls.len(),
                        locked_edges.len()
                    ),
                ));
            }

            for k in 0..locked_edges.len() {
                let ParsedCallSwSite {
                    site_id: parsed_site_id,
                    callee_impl_id: ref parsed_callee_impl_id,
                    ref selector,
                } = parsed_sites[k];
                let elf_call = decoded_elf_calls[k];
                let edge = locked_edges[k];
                let callee_node = &manifest.nodes[edge.callee_idx];
                let callee_binding =
                    binding_by_impl
                        .get(callee_node.impl_id.as_str())
                        .ok_or_else(|| {
                            LinksetError::new(
                                E_GRAPH_IMAGE_BINDING_MISMATCH,
                                format!("missing callee binding for `{}`", callee_node.impl_id),
                            )
                        })?;
                let callee_elf_hex = blake3::Hash::from_bytes(callee_binding.rx_range.range_blake3())
                    .to_hex()
                    .to_string();

                if parsed_site_id != edge.site_id {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{}` site[{k}] parsed site_id={parsed_site_id} != locked edge site_id={}",
                            node.impl_id, edge.site_id
                        ),
                    ));
                }
                if parsed_callee_impl_id != &callee_node.impl_id {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{}` site {} parsed callee `{parsed_callee_impl_id}` != locked edge callee `{}`",
                            node.impl_id, edge.site_id, callee_node.impl_id
                        ),
                    ));
                }

                match selector {
                    ParsedCallSelector::RawArtifactBlake3(parsed_callee_art) => {
                        raw_artifact_edge_count += 1;
                        if parsed_callee_art != &callee_elf_hex {
                            return Err(LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!(
                                    "node `{}` site {} parsed callee artifact `{parsed_callee_art}` != ELF callee RxRange BLAKE3 `{callee_elf_hex}`",
                                    node.impl_id, edge.site_id
                                ),
                            ));
                        }
                    }
                    ParsedCallSelector::PortableSwImport(site_import_id) => {
                        portable_sw_import_edge_count += 1;
                        // NEVER compare a portable SwImportId against raw ELF bytes (domain separation)!
                        if site_import_id.to_hex() == callee_elf_hex {
                            return Err(LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!(
                                    "node `{}` site {} conflates portable SwImportId `{site_import_id}` with raw ELF RxRange BLAKE3",
                                    node.impl_id, edge.site_id
                                ),
                            ));
                        }
                        if let Some(catalog) = import_catalog {
                            let _ = catalog.resolve_exact(site_import_id).map_err(|e| {
                                LinksetError::new(
                                    E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                    format!(
                                        "node `{}` site {} portable SwImportId `{site_import_id}` missing from ExactImportCatalog: {e}",
                                        node.impl_id, edge.site_id
                                    ),
                                )
                            })?;
                        }
                        let bound_entry = callee_binding.sw_import_entry.as_ref().ok_or_else(|| {
                            LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!(
                                    "node `{}` site {} references portable SwImportId `{site_import_id}`, but callee `{}` lacks an authenticated SwImportEntry",
                                    node.impl_id, edge.site_id, callee_node.impl_id
                                ),
                            )
                        })?;
                        if bound_entry.import_id() != *site_import_id {
                            return Err(LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!(
                                    "node `{}` site {} portable SwImportId `{site_import_id}` != callee `{}` authenticated SwImportEntry `{}`",
                                    node.impl_id,
                                    edge.site_id,
                                    callee_node.impl_id,
                                    bound_entry.import_id()
                                ),
                            ));
                        }
                        let callee_att =
                            rec_by_impl.get(callee_node.impl_id.as_str()).ok_or_else(|| {
                                LinksetError::new(
                                    E_LINKSET_MISSING_RECEIPT,
                                    format!(
                                        "missing live attestation for portable SwImportId callee `{}`",
                                        callee_node.impl_id
                                    ),
                                )
                            })?;
                        if callee_att.ssa_blake3() != bound_entry.legacy_v1_ssa_blake3().as_str() {
                            return Err(LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!(
                                    "node `{}` site {} portable SwImportId `{site_import_id}` program ssa_blake3 `{}` != attested child `{}` ssa_blake3 `{}`",
                                    node.impl_id,
                                    edge.site_id,
                                    bound_entry.legacy_v1_ssa_blake3(),
                                    callee_node.impl_id,
                                    callee_att.ssa_blake3()
                                ),
                            ));
                        }
                        if callee_att.code_blake3() != callee_elf_hex
                            || callee_att.verified_artifact_bytes() != callee_binding.rx_range.len()
                        {
                            return Err(LinksetError::new(
                                E_GRAPH_IMAGE_BINDING_MISMATCH,
                                format!(
                                    "node `{}` site {} attested child `{}` code_blake3/len (`{}` / {}) != placed ELF RxRange (`{callee_elf_hex}` / {})",
                                    node.impl_id,
                                    edge.site_id,
                                    callee_node.impl_id,
                                    callee_att.code_blake3(),
                                    callee_att.verified_artifact_bytes(),
                                    callee_binding.rx_range.len()
                                ),
                            ));
                        }
                    }
                }
                if elf_call.target_vaddr != callee_binding.entry_vaddr {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{}` site {} decoded ELF `call rel32` at 0x{:x} targets 0x{:x}, != locked edge callee `{}` entry_vaddr 0x{:x}",
                            node.impl_id,
                            edge.site_id,
                            elf_call.call_insn_vaddr,
                            elf_call.target_vaddr,
                            callee_node.impl_id,
                            callee_binding.entry_vaddr
                        ),
                    ));
                }
                verified_three_way_sites += 1;
            }
        }

        // 6. Directional subsumption & revocation check on EVERY child edge BEFORE full receipt admission.
        for edge in &manifest.edges {
            let LinkEdge {
                caller_idx,
                site_id,
                callee_idx,
                state_token: _,
                ref subsumption_blake3,
            } = *edge;
            let caller = &manifest.nodes[caller_idx];
            let callee = &manifest.nodes[callee_idx];
            let assumed = caller
                .callee_assumptions
                .iter()
                .find(|s| s.site_id == site_id)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_LINKSET_DANGLING_EDGE,
                        format!(
                            "edge `{}`[site {site_id}] has no matching CallSiteAssumption",
                            caller.impl_id
                        ),
                    )
                })?;

            if let Some(sub_hash) = subsumption_blake3 {
                if !is_valid_non_placeholder_hex64(sub_hash) {
                    return Err(LinksetError::new(
                        E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED,
                        format!(
                            "edge `{}`[site {site_id}] carries invalid/placeholder subsumption_blake3 `{sub_hash}`",
                            caller.impl_id
                        ),
                    ));
                }
                if is_revoked_identifier(&admit_policy.revoked_impls, sub_hash, true) {
                    return Err(LinksetError::new(
                        E_LINKSET_REVOKED_CERT,
                        format!(
                            "edge `{}`[site {site_id}] subsumption proof `{sub_hash}` is revoked by policy",
                            caller.impl_id
                        ),
                    ));
                }
                let Some((cert_callee_c, cert_assumed_c)) = approved_subsumptions.get(sub_hash)
                else {
                    return Err(LinksetError::new(
                        E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED,
                        format!(
                            "edge `{}`[site {site_id}] subsumption proof `{sub_hash}` is not in approved_subsumptions",
                            caller.impl_id
                        ),
                    ));
                };
                if cert_callee_c != &callee.contract_id
                    || cert_assumed_c != &assumed.expected_contract_id
                {
                    return Err(LinksetError::new(
                        E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED,
                        format!(
                            "edge `{}`[site {site_id}] subsumption proof `{sub_hash}` certifies (`{cert_callee_c}` <= `{cert_assumed_c}`), != (`{}` <= `{}`)",
                            caller.impl_id, callee.contract_id, assumed.expected_contract_id
                        ),
                    ));
                }
            } else if callee.contract_id != assumed.expected_contract_id {
                return Err(LinksetError::new(
                    E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED,
                    format!(
                        "edge `{}`[site {site_id}] -> `{}` contract `{}` != expected `{}` without an approved directional subsumption proof",
                        caller.impl_id,
                        callee.impl_id,
                        callee.contract_id,
                        assumed.expected_contract_id
                    ),
                ));
            }
        }

        // 7. Full live receipt-backed linkset admission (C1–C7, C5 revocations/tiers/ISA,
        //    state-token coherence, stack/RX/arena budgets, bidirectional depgraph closure).
        let admit_receipt = authorize_now_with_receipts_inner(
            manifest,
            admit_policy,
            receipts,
            require_independent_kernel,
            Some(approved_subsumptions),
        )?;

        // 8. Cryptographically bind every live NodeReceiptAttestation's code_blake3 & ssa_blake3
        //    to its exact LoaderImage RxRange and optional authenticated SwImportEntry!
        for node in &manifest.nodes {
            let binding = binding_by_impl[node.impl_id.as_str()];
            let att = rec_by_impl.get(node.impl_id.as_str()).ok_or_else(|| {
                LinksetError::new(
                    E_LINKSET_MISSING_RECEIPT,
                    format!("missing live attestation for `{}`", node.impl_id),
                )
            })?;
            let elf_hex = blake3::Hash::from_bytes(binding.rx_range.range_blake3())
                .to_hex()
                .to_string();
            if att.code_blake3() != elf_hex {
                return Err(LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!(
                        "node `{}` LoaderImage RxRange BLAKE3 `{elf_hex}` disagrees with live attested receipt code_blake3 `{}`",
                        node.impl_id,
                        att.code_blake3()
                    ),
                ));
            }
            if let Some(entry) = binding.sw_import_entry.as_ref() {
                if att.ssa_blake3() != entry.legacy_v1_ssa_blake3().as_str() {
                    return Err(LinksetError::new(
                        E_GRAPH_THREE_WAY_SITE_MISMATCH,
                        format!(
                            "node `{}` SwImportEntry `{}` ssa_blake3 `{}` disagrees with live attested receipt ssa_blake3 `{}`",
                            node.impl_id,
                            entry.import_id(),
                            entry.legacy_v1_ssa_blake3(),
                            att.ssa_blake3()
                        ),
                    ));
                }
            }
        }

        // 9. Derive exact consumer-owned non-padding body union (`caller_body ∪ child_bodies`)
        //    and verify every inter-function gap byte inside any composite linked range is
        //    strictly `0xCC` (`int3` alignment padding) — NEVER credited as proven body bytes!
        let root_binding = binding_by_impl[expected_root_id];
        let root_rx_range = root_binding.rx_range;
        let root_entry_vaddr = root_binding.entry_vaddr;
        let root_caller_body_range = own_code_ranges[manifest.root_idx].1;

        let mut nonroot_rx_ranges: Vec<RxRange> = Vec::with_capacity(n.saturating_sub(1));
        for (i, &(_, own_rx)) in own_code_ranges.iter().enumerate() {
            if i != manifest.root_idx {
                nonroot_rx_ranges.push(own_rx);
            }
        }
        nonroot_rx_ranges.sort_by_key(|r| (r.vaddr(), r.len()));

        let mut proven_body_ranges: Vec<RxRange> = own_code_ranges
            .iter()
            .map(|&(_, rx)| rx)
            .collect();
        proven_body_ranges.sort_by_key(|r| (r.vaddr(), r.len()));

        let mut proven_body_union_bytes = 0u64;
        for rx in &proven_body_ranges {
            proven_body_union_bytes =
                proven_body_union_bytes.checked_add(rx.len()).ok_or_else(|| {
                    LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        "proven_body_union_bytes overflowed u64",
                    )
                })?;
        }

        // Verify every composite node's full linked `rx_range` is partitioned strictly into
        // `own_code_ranges` + pure `0xCC` inter-function alignment padding (ZERO smuggled bytes!).
        let mut root_padding_bytes = 0u64;
        for (i, node) in manifest.nodes.iter().enumerate() {
            let binding = binding_by_impl[node.impl_id.as_str()];
            if binding.caller_code_len.is_none() {
                continue;
            }
            let linked_rx = binding.rx_range;
            let linked_start = linked_rx.vaddr();
            let linked_end = linked_start.checked_add(linked_rx.len()).ok_or_else(|| {
                LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    format!("node `{}` linked rx_range end overflow", node.impl_id),
                )
            })?;
            let linked_fstart = usize::try_from(linked_rx.file_offset()).map_err(|_| {
                LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    "linked rx_range file_offset exceeds usize",
                )
            })?;
            let linked_flen = usize::try_from(linked_rx.len()).map_err(|_| {
                LinksetError::new(
                    E_GRAPH_IMAGE_BINDING_MISMATCH,
                    "linked rx_range len exceeds usize",
                )
            })?;
            let linked_bytes = image
                .bytes()
                .get(linked_fstart..linked_fstart + linked_flen)
                .ok_or_else(|| {
                    LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        "linked rx_range exceeds ELF file bounds",
                    )
                })?;

            // Collect all proven body ranges contained inside this composite linked range.
            let mut inside_bodies: Vec<(u64, u64)> = Vec::new();
            for rx in &proven_body_ranges {
                let s = rx.vaddr();
                let e = s.checked_add(rx.len()).ok_or_else(|| {
                    LinksetError::new(E_GRAPH_IMAGE_BINDING_MISMATCH, "body range end overflow")
                })?;
                if e <= linked_start || s >= linked_end {
                    continue;
                }
                if s < linked_start || e > linked_end {
                    return Err(LinksetError::new(
                        E_GRAPH_IMAGE_BINDING_MISMATCH,
                        format!(
                            "body range [0x{s:x}..0x{e:x}) partially straddles composite node `{}` linked range [0x{linked_start:x}..0x{linked_end:x})",
                            node.impl_id
                        ),
                    ));
                }
                inside_bodies.push((s, e));
            }
            inside_bodies.sort_unstable();

            let mut pad_total = 0u64;
            let mut cursor = linked_start;
            for (bs, be) in inside_bodies {
                if bs > cursor {
                    let gap_lo = (cursor - linked_start) as usize;
                    let gap_hi = (bs - linked_start) as usize;
                    for (idx_in_gap, &b) in linked_bytes[gap_lo..gap_hi].iter().enumerate() {
                        if b != 0xCC {
                            return Err(LinksetError::new(
                                E_GRAPH_IMAGE_BINDING_MISMATCH,
                                format!(
                                    "non-0xCC byte 0x{b:02x} at 0x{:x} inside composite node `{}` inter-function gap [0x{cursor:x}..0x{bs:x})",
                                    cursor + idx_in_gap as u64,
                                    node.impl_id
                                ),
                            ));
                        }
                    }
                    pad_total = pad_total.checked_add(bs - cursor).ok_or_else(|| {
                        LinksetError::new(E_GRAPH_IMAGE_BINDING_MISMATCH, "padding sum overflow")
                    })?;
                }
                cursor = be;
            }
            if cursor < linked_end {
                let gap_lo = (cursor - linked_start) as usize;
                let gap_hi = (linked_end - linked_start) as usize;
                for (idx_in_gap, &b) in linked_bytes[gap_lo..gap_hi].iter().enumerate() {
                    if b != 0xCC {
                        return Err(LinksetError::new(
                            E_GRAPH_IMAGE_BINDING_MISMATCH,
                            format!(
                                "non-0xCC trailing byte 0x{b:02x} at 0x{:x} inside composite node `{}` trailing gap [0x{cursor:x}..0x{linked_end:x})",
                                cursor + idx_in_gap as u64,
                                node.impl_id
                            ),
                        ));
                    }
                }
                pad_total = pad_total.checked_add(linked_end - cursor).ok_or_else(|| {
                    LinksetError::new(E_GRAPH_IMAGE_BINDING_MISMATCH, "padding sum overflow")
                })?;
            }
            if i == manifest.root_idx {
                root_padding_bytes = pad_total;
            }
        }

        let image_blake3 = image.image_blake3();
        let image_generation = image.image_generation();
        let root_impl_id = expected_root_id.to_string();
        let linkset_blake3 = admit_receipt.linkset_blake3.clone();
        let policy_blake3 = admit_receipt.policy_blake3.clone();
        let root_peak_stack_bytes = admit_receipt.locked.root_peak_stack_bytes;
        let distinct_rx_pages = admit_receipt.locked.distinct_rx_pages;
        let total_rx_bytes = admit_receipt.locked.total_rx_bytes;
        let total_arena_bytes = admit_receipt.locked.total_arena_bytes;
        let edge_count = manifest.edges.len();
        let required_services_verified = required_services.len();

        // `import_catalog_verified` holds STRICTLY when an `ExactImportCatalog` was supplied AND
        // EVERY outgoing edge resolved via `ParsedCallSelector::PortableSwImport` (ZERO raw-artifact
        // selector edges, non-empty edge set).
        let import_catalog_verified = import_catalog.is_some()
            && edge_count > 0
            && raw_artifact_edge_count == 0
            && portable_sw_import_edge_count == edge_count
            && verified_three_way_sites == edge_count;

        let mut gh = blake3::Hasher::new();
        gh.update(CERTIFIED_ROOT_GRAPH_DOMAIN.as_bytes());
        gh.update(&[0u8]);
        gh.update(&image_blake3);
        gh.update(&image_generation.to_le_bytes());
        gh.update(&[u8::from(import_catalog_verified)]);
        gh.update(linkset_blake3.as_bytes());
        gh.update(&[0u8]);
        gh.update(policy_blake3.as_bytes());
        gh.update(&[0u8]);
        gh.update(&(manifest.root_idx as u64).to_le_bytes());
        gh.update(root_impl_id.as_bytes());
        gh.update(&[0u8]);
        gh.update(&root_entry_vaddr.to_le_bytes());
        gh.update(&root_rx_range.range_blake3());
        gh.update(&root_caller_body_range.vaddr().to_le_bytes());
        gh.update(&root_caller_body_range.len().to_le_bytes());
        gh.update(&root_caller_body_range.range_blake3());
        gh.update(&(nonroot_rx_ranges.len() as u64).to_le_bytes());
        for nr in &nonroot_rx_ranges {
            gh.update(&nr.vaddr().to_le_bytes());
            gh.update(&nr.len().to_le_bytes());
            gh.update(&nr.range_blake3());
        }
        gh.update(&(proven_body_ranges.len() as u64).to_le_bytes());
        for pb in &proven_body_ranges {
            gh.update(&pb.vaddr().to_le_bytes());
            gh.update(&pb.len().to_le_bytes());
            gh.update(&pb.range_blake3());
        }
        gh.update(&proven_body_union_bytes.to_le_bytes());
        gh.update(&root_padding_bytes.to_le_bytes());
        gh.update(&(verified_three_way_sites as u64).to_le_bytes());
        gh.update(&(required_services_verified as u64).to_le_bytes());
        let graph_blake3 = *gh.finalize().as_bytes();

        Ok(Self {
            image_blake3,
            image_generation,
            linkset_blake3,
            policy_blake3,
            root_idx: manifest.root_idx,
            root_impl_id,
            root_entry_vaddr,
            root_rx_range,
            root_caller_body_range,
            nonroot_rx_ranges,
            proven_body_ranges,
            proven_body_union_bytes,
            root_padding_bytes,
            node_count: n,
            edge_count,
            verified_three_way_sites,
            required_services_verified,
            root_peak_stack_bytes,
            distinct_rx_pages,
            total_rx_bytes,
            total_arena_bytes,
            import_catalog_verified,
            admit_receipt,
            graph_blake3,
            _sealed: (),
        })
    }
}

fn detect_cycle_dfs(
    u: usize,
    adj: &[Vec<(u64, usize)>],
    color: &mut [u8],
    manifest: &LinksetManifest,
) -> Result<(), LinksetError> {
    color[u] = 1;
    for &(site_id, v) in &adj[u] {
        if color[v] == 1 {
            return Err(LinksetError::new(
                E_GRAPH_CYCLE_DETECTED,
                format!(
                    "cycle detected on edge `{}`[site {site_id}] -> `{}`",
                    manifest.nodes[u].impl_id, manifest.nodes[v].impl_id
                ),
            ));
        }
        if color[v] == 0 {
            detect_cycle_dfs(v, adj, color, manifest)?;
        }
    }
    color[u] = 2;
    Ok(())
}

// ---------------------------------------------------------------------------
// Unit Tests (All 16+ Fail-Closed Negative Controls + Receipt Verification!)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::{BYTES_EQ_TEXT_HEX, FNV1A_TEXT_HEX, RESP_INDEX_LF_TEXT_HEX};
    use serde_json::json;

    fn default_policy() -> AdmitPolicy {
        AdmitPolicy {
            allowed_tiers: vec![VerifyTier::T1NativeBytes],
            banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
            revoked_impls: vec!["impl_revoked_000".to_string()],
            isa_profile: vec!["avx2".to_string(), "sse42".to_string()],
        }
    }

    fn repr_kv_soa_fnv1a() -> (ReprDescriptor, String) {
        let mut ops = BTreeMap::new();
        ops.insert("hash".to_string(), "spec_fnv1a_v1".to_string());
        ops.insert("eq".to_string(), "spec_bytes_eq_v1".to_string());
        let desc = ReprDescriptor {
            layout: json!({"kind": "layout_kv_soa_v1"}),
            abstraction_relation: "KvSoaRel_v1".to_string(),
            dict_op_spec_ids: ops,
        };
        let id = compute_repr_id(&desc).expect("repr id");
        (desc, id)
    }

    fn repr_kv_soa_siphash() -> (ReprDescriptor, String) {
        let mut ops = BTreeMap::new();
        ops.insert("hash".to_string(), "spec_siphash_v1".to_string());
        ops.insert("eq".to_string(), "spec_bytes_eq_v1".to_string());
        let desc = ReprDescriptor {
            layout: json!({"kind": "layout_kv_soa_v1"}),
            abstraction_relation: "KvSoaRel_v1".to_string(),
            dict_op_spec_ids: ops,
        };
        let id = compute_repr_id(&desc).expect("repr id");
        (desc, id)
    }

    fn repr_kv_aos_fnv1a() -> (ReprDescriptor, String) {
        let mut ops = BTreeMap::new();
        ops.insert("hash".to_string(), "spec_fnv1a_v1".to_string());
        ops.insert("eq".to_string(), "spec_bytes_eq_v1".to_string());
        let desc = ReprDescriptor {
            layout: json!({"kind": "layout_kv_aos_v1"}),
            abstraction_relation: "KvAosRel_v1".to_string(),
            dict_op_spec_ids: ops,
        };
        let id = compute_repr_id(&desc).expect("repr id");
        (desc, id)
    }

    /// Recompute untrusted `linkset_blake3` after mutating a manifest so every semantic
    /// negative control exercises its exact rule rather than tripping `E_LINKSET_HASH_MISMATCH`.
    fn rehash(m: &mut LinksetManifest) {
        m.linkset_blake3 = None;
        let h = compute_linkset_blake3(m);
        m.linkset_blake3 = Some(h);
    }

    const LEAF_CODE_BYTES: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x01, 0xc3];
    const INSERT_CODE_BYTES: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x02, 0xc3];
    const GET_CODE_BYTES: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x03, 0xc3];
    const ROOT_CODE_BYTES: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x04, 0xc3];

    /// Assemble a physically realizable linked machine-code image containing `caller_stub` at
    /// `[0, caller_len)` followed by non-overlapping 16-byte-aligned embedded callee slices
    /// (`0x90` NOP padding), returning `(linked_image_bytes, callee_offsets)`.
    fn assemble_linked_image_bytes(
        caller_stub: &[u8],
        callee_slices: &[&[u8]],
    ) -> (Vec<u8>, Vec<usize>) {
        let mut img = caller_stub.to_vec();
        let mut offsets = Vec::with_capacity(callee_slices.len());
        for slice in callee_slices {
            let rem = img.len() % 16;
            if rem != 0 {
                img.resize(img.len() + (16 - rem), 0x90);
            }
            let off = img.len();
            offsets.push(off);
            img.extend_from_slice(slice);
        }
        (img, offsets)
    }

    /// Assert that a positive linked-image fixture is physically realizable:
    /// - Every embedded callee slice lies strictly within `code_bytes` (`offset + len <= code_bytes.len()`),
    /// - The embedded slice bytes hash to `callee.raw_text_blake3` and `callee.text_blake3`, and
    /// - All embedded callee intervals `[offset, offset + len)` are pairwise non-overlapping.
    fn assert_realizable_linked_image_geometry(
        code_bytes: &[u8],
        callees: &[crate::pcc_linked::VerifiedLinkedCalleeInfo],
    ) {
        let mut intervals: Vec<(usize, usize)> = Vec::with_capacity(callees.len());
        for c in callees {
            let end = c
                .target_offset
                .checked_add(c.byte_len)
                .expect("callee span overflow");
            assert!(
                end <= code_bytes.len(),
                "linked image ({} B) too small for callee `{}` at [{}..{})",
                code_bytes.len(),
                c.name,
                c.target_offset,
                end
            );
            let slice = &code_bytes[c.target_offset..end];
            assert_eq!(
                blake3::hash(slice).to_hex().as_str(),
                c.raw_text_blake3,
                "embedded slice raw_text_blake3 mismatch for `{}`",
                c.name
            );
            assert_eq!(
                hash_pcc_text_bytes(slice),
                c.text_blake3,
                "embedded slice text_blake3 mismatch for `{}`",
                c.name
            );
            intervals.push((c.target_offset, end));
        }
        intervals.sort_unstable();
        for win in intervals.windows(2) {
            assert!(
                win[0].1 <= win[1].0,
                "embedded callee slices overlap: {:?} vs {:?}",
                win[0],
                win[1]
            );
        }
    }

    /// Physically realizable linked machine-code images and per-callee offsets for the 4-node
    /// shared-state diamond (`leaf` <- `insert`, `leaf` <- `get`, `insert`/`get` <- `root`).
    fn diamond_linked_images() -> ([Vec<u8>; 4], [Vec<usize>; 4]) {
        let leaf = LEAF_CODE_BYTES.to_vec();
        let (insert, insert_offs) = assemble_linked_image_bytes(INSERT_CODE_BYTES, &[&leaf]);
        let (get, get_offs) = assemble_linked_image_bytes(GET_CODE_BYTES, &[&leaf]);
        let (root, root_offs) = assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&insert, &get]);
        (
            [leaf, insert, get, root],
            [vec![], insert_offs, get_offs, root_offs],
        )
    }

    fn make_shared_state_diamond() -> LinksetManifest {
        let (repr_desc, repr_id) = repr_kv_soa_fnv1a();
        let ([leaf_code, insert_code, get_code, root_code], _) = diamond_linked_images();
        let leaf = LinkNode {
            impl_id: "impl_0_kv_leaf_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_slot".to_string(),
            abi_id: "abi_kv_slot_avx2".to_string(),
            artifact_blake3: Some(blake3::hash(&leaf_code).to_hex().to_string()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 64,
            live_stack_bytes: 32,
            clobbers: vec!["r10".to_string()],
            step_grade: Some(32),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: Some(repr_id.clone()),
            repr_descriptor: Some(repr_desc.clone()),
            rx_pages: vec![10],
            rx_bytes: leaf_code.len() as u64,
            arena_bytes: 4096,
            rank: 0,
            callee_assumptions: vec![],
        };
        let insert = LinkNode {
            impl_id: "impl_1_kv_insert_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_insert".to_string(),
            abi_id: "abi_kv_insert_avx2".to_string(),
            artifact_blake3: Some(blake3::hash(&insert_code).to_hex().to_string()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 128,
            live_stack_bytes: 48,
            clobbers: vec!["r10".to_string()],
            step_grade: None,
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: Some(repr_id.clone()),
            repr_descriptor: Some(repr_desc.clone()),
            rx_pages: vec![10, 11],
            rx_bytes: insert_code.len() as u64,
            arena_bytes: 1024,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: "ctr_kv_slot".to_string(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: 64,
                allowed_clobbers: vec!["r10".to_string(), "r11".to_string()],
                step_grade: Some(64),
                caps: vec!["Net".to_string()],
                oom_success_region: OomSuccessRegion::Scalar(512),
                expected_repr_id: None,
                caller_live_stack: 48,
                call_overhead: 16,
            }],
        };
        let get = LinkNode {
            impl_id: "impl_2_kv_get_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_get".to_string(),
            abi_id: "abi_kv_get_avx2".to_string(),
            artifact_blake3: Some(blake3::hash(&get_code).to_hex().to_string()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 112,
            live_stack_bytes: 32,
            clobbers: vec!["r10".to_string()],
            step_grade: None,
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: Some(repr_id),
            repr_descriptor: Some(repr_desc),
            rx_pages: vec![11],
            rx_bytes: get_code.len() as u64,
            arena_bytes: 512,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: "ctr_kv_slot".to_string(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: 64,
                allowed_clobbers: vec!["r10".to_string()],
                step_grade: Some(64),
                caps: vec!["Net".to_string()],
                oom_success_region: OomSuccessRegion::Scalar(512),
                expected_repr_id: None,
                caller_live_stack: 32,
                call_overhead: 16,
            }],
        };
        let root = LinkNode {
            impl_id: "impl_3_kv_root_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_service".to_string(),
            abi_id: "abi_kv_service_avx2".to_string(),
            artifact_blake3: Some(blake3::hash(&root_code).to_hex().to_string()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 176,
            live_stack_bytes: 32,
            clobbers: vec!["r10".to_string()],
            step_grade: None,
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![12],
            rx_bytes: root_code.len() as u64,
            arena_bytes: 256,
            rank: 2,
            callee_assumptions: vec![
                CallSiteAssumption {
                    site_id: 0,
                    expected_contract_id: "ctr_kv_insert".to_string(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: 128,
                    allowed_clobbers: vec!["r10".to_string()],
                    step_grade: None,
                    caps: vec!["Net".to_string()],
                    oom_success_region: OomSuccessRegion::Scalar(512),
                    expected_repr_id: None,
                    caller_live_stack: 32,
                    call_overhead: 16,
                },
                CallSiteAssumption {
                    site_id: 1,
                    expected_contract_id: "ctr_kv_get".to_string(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: 112,
                    allowed_clobbers: vec!["r10".to_string()],
                    step_grade: None,
                    caps: vec!["Net".to_string()],
                    oom_success_region: OomSuccessRegion::Scalar(512),
                    expected_repr_id: None,
                    caller_live_stack: 32,
                    call_overhead: 16,
                },
            ],
        };
        let mut m = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 3,
            nodes: vec![leaf, insert, get, root],
            edges: vec![
                LinkEdge {
                    caller_idx: 1,
                    site_id: 0,
                    callee_idx: 0,
                    state_token: Some(1),
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 2,
                    site_id: 0,
                    callee_idx: 0,
                    state_token: Some(1),
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 3,
                    site_id: 0,
                    callee_idx: 1,
                    state_token: Some(1),
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 3,
                    site_id: 1,
                    callee_idx: 2,
                    state_token: Some(1),
                    subsumption_blake3: None,
                },
            ],
            rx_page_budget: 3,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 8192,
            max_instances: 8,
            root_max_stack_bytes: None,
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m);
        m
    }

    fn make_layer4_impl_cert_blake3(node: &LinkNode, code_blake3: &str) -> String {
        let abi_id_hex = if node.abi_id.len() == 64
            && node
                .abi_id
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            node.abi_id.clone()
        } else {
            blake3_domain("noble-abi/v1", node.abi_id.as_bytes())
        };
        let cert = noble_ssa::identity::build_impl_cert(&noble_ssa::identity::ImplCertInput {
            abi_id: abi_id_hex,
            artifact_blake3: code_blake3.to_string(),
            core_sem_id: "noble-core-sem/v1".to_string(),
            target_sem_id: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            verification_tier: noble_ssa::identity::VerificationTier::T1NativeBytes,
            residual_assumptions: vec![],
            isa_required: node.isa_required.clone(),
            target: None,
            sparse_grades: None,
        })
        .expect("canonical Layer-4 impl_cert");
        cert.impl_cert_blake3
    }

    fn make_default_call_sites_from_linked_callees(
        callees: &[crate::pcc_linked::VerifiedLinkedCalleeInfo],
    ) -> Vec<VerifiedCallSiteInfo> {
        callees
            .iter()
            .enumerate()
            .map(|(site_idx, c)| VerifiedCallSiteInfo {
                site_id: format!("site_{site_idx}"),
                callee_index: c.callee_idx,
                callee_fn: c.name.clone(),
                callee_code_blake3: c.raw_text_blake3.clone(),
                callee_ssa_blake3: c.ssa_blake3.clone(),
                callee_contract_blake3: c.contract_blake3.clone(),
            })
            .collect()
    }

    fn make_genuine_linked_pcc_receipt_full(
        fn_name: &str,
        ssa_blake3: String,
        code_bytes: &[u8],
        stack_bound: usize,
        step_bound: Option<u64>,
        callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo>,
        call_sites: Vec<VerifiedCallSiteInfo>,
    ) -> VerifyLinkedPccReceipt {
        let raw_code_blake3 = blake3::hash(code_bytes).to_hex().to_string();
        let linked_text_blake3 = hash_pcc_text_bytes(code_bytes);
        let verified_hex = noble_ssa::pcc_ssa::bytes_to_hex(code_bytes);
        let caller_len = callees
            .iter()
            .map(|c| c.target_offset)
            .min()
            .unwrap_or(code_bytes.len())
            .min(code_bytes.len());
        VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            fn_name: fn_name.to_string(),
            depth: 1,
            ssa_blake3,
            stmt_blake3: blake3_domain("noble-test-stmt/v1", code_bytes),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len,
            linked_text_len: code_bytes.len(),
            frame_bytes: stack_bound.saturating_sub(16),
            static_stack_bound_bytes: stack_bound,
            linked_text_blake3,
            raw_linked_text_blake3: raw_code_blake3,
            verified_linked_text_hex: verified_hex,
            vaddr_start: Some(0x20_0000),
            vaddr_end: Some(0x20_0000 + code_bytes.len() as u64),
            static_step_bound: step_bound,
            callees,
            call_sites,
            transitive_isa_required: vec![],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 120,
            axioms: vec![
                "propext".to_string(),
                "Classical.choice".to_string(),
                "Quot.sound".to_string(),
            ],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 45,
                nanoda_declarations_checked: 64,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 310,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 12,
                exported_bytes: 4096,
                export_blake3: blake3_domain("noble-test-export/v1", code_bytes),
                export_format_version: "3.1.2".to_string(),
                axioms: vec![
                    "propext".to_string(),
                    "Classical.choice".to_string(),
                    "Quot.sound".to_string(),
                ],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        }
    }

    fn make_genuine_linked_pcc_receipt_with_callees(
        fn_name: &str,
        code_bytes: &[u8],
        stack_bound: usize,
        step_bound: Option<u64>,
        callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo>,
    ) -> VerifyLinkedPccReceipt {
        let call_sites = make_default_call_sites_from_linked_callees(&callees);
        make_genuine_linked_pcc_receipt_full(
            fn_name,
            blake3_domain("noble-test-ssa/v1", fn_name.as_bytes()),
            code_bytes,
            stack_bound,
            step_bound,
            callees,
            call_sites,
        )
    }

    fn make_genuine_linked_pcc_receipt_json(
        fn_name: &str,
        code_bytes: &[u8],
        stack_bound: usize,
        step_bound: Option<u64>,
    ) -> serde_json::Value {
        let receipt = make_genuine_linked_pcc_receipt_with_callees(
            fn_name,
            code_bytes,
            stack_bound,
            step_bound,
            vec![],
        );
        serde_json::to_value(receipt).expect("serialize VerifyLinkedPccReceipt")
    }

    fn make_bundle_from_receipt_json(
        node: &LinkNode,
        code_bytes: &[u8],
        receipt_schema: &str,
        pcc_receipt: serde_json::Value,
    ) -> PccReceiptBundle {
        let code_blake3 = blake3::hash(code_bytes).to_hex().to_string();
        let receipt_blake3 = compute_pcc_receipt_blake3(&pcc_receipt).expect("receipt_blake3");
        let impl_cert_blake3 = make_layer4_impl_cert_blake3(node, &code_blake3);
        let binding = NodeReceiptBinding {
            impl_id: node.impl_id.clone(),
            contract_id: node.contract_id.clone(),
            abi_id: node.abi_id.clone(),
            target_fabric: node.target_fabric,
            expected_artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: impl_cert_blake3.clone(),
            isa_required: node.isa_required.clone(),
            max_stack_bytes: node.max_stack_bytes,
            clobbers: node.clobbers.clone(),
            step_grade: node.step_grade,
        };
        let receipt_envelope_blake3 = compute_receipt_envelope_blake3(
            &binding,
            &code_blake3,
            receipt_schema,
            &receipt_blake3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .expect("receipt_envelope_blake3");
        PccReceiptBundle {
            schema: PCC_RECEIPT_BUNDLE_SCHEMA.to_string(),
            impl_id: node.impl_id.clone(),
            contract_id: node.contract_id.clone(),
            abi_id: node.abi_id.clone(),
            target_fabric: node.target_fabric,
            artifact_blake3: code_blake3,
            impl_cert_blake3,
            receipt_envelope_blake3,
            isa_required: node.isa_required.clone(),
            max_stack_bytes: node.max_stack_bytes,
            clobbers: node.clobbers.clone(),
            step_grade: node.step_grade,
            pcc_receipt,
        }
    }

    fn make_verified_bundle_for_node(node: &LinkNode, code_bytes: &[u8]) -> PccReceiptBundle {
        let pcc_receipt = make_genuine_linked_pcc_receipt_json(
            &node.impl_id,
            code_bytes,
            node.max_stack_bytes as usize,
            node.step_grade,
        );
        make_bundle_from_receipt_json(node, code_bytes, PCC_LINKED_RECEIPT_SCHEMA, pcc_receipt)
    }

    fn trusted_commitment_for_bundle(bundle: &PccReceiptBundle) -> TrustedNodeCommitment {
        TrustedNodeCommitment {
            impl_id: bundle.impl_id.clone(),
            contract_id: bundle.contract_id.clone(),
            abi_id: bundle.abi_id.clone(),
            artifact_blake3: bundle.artifact_blake3.clone(),
        }
    }

    struct LinkedCalleeFixtureSpec<'a> {
        callee_idx: usize,
        name: &'a str,
        ssa_blake3: String,
        code_bytes: &'a [u8],
        target_offset: usize,
        static_stack_bytes: usize,
        isa_required: IsaRequirement,
        contract_blake3: Option<String>,
    }

    fn make_linked_callee_info_from_spec(
        spec: LinkedCalleeFixtureSpec<'_>,
    ) -> crate::pcc_linked::VerifiedLinkedCalleeInfo {
        let LinkedCalleeFixtureSpec {
            callee_idx,
            name,
            ssa_blake3,
            code_bytes,
            target_offset,
            static_stack_bytes,
            isa_required,
            contract_blake3,
        } = spec;
        let raw_text_blake3 = blake3::hash(code_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(code_bytes);
        crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx,
            name: name.to_string(),
            depth: 1,
            selected_impl_ssa_blake3: contract_blake3.as_ref().map(|_| ssa_blake3.clone()),
            selected_impl_text_blake3: contract_blake3.as_ref().map(|_| text_blake3.clone()),
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            target_offset,
            byte_len: code_bytes.len(),
            arity: 2,
            static_stack_bytes,
            contract_blake3,
            isa_required,
            contract_max_stack_bytes: None,
            body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                start_offset: 0,
                end_offset: code_bytes.len() as u64,
            }],
        }
    }

    fn make_linked_callee_info_for_code(
        callee_idx: usize,
        name: &str,
        code_bytes: &[u8],
        target_offset: usize,
        static_stack_bytes: usize,
        isa_required: IsaRequirement,
        contract_blake3: Option<String>,
    ) -> crate::pcc_linked::VerifiedLinkedCalleeInfo {
        let ssa_blake3 = blake3_domain("noble-test-ssa/v1", name.as_bytes());
        make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx,
            name,
            ssa_blake3,
            code_bytes,
            target_offset,
            static_stack_bytes,
            isa_required,
            contract_blake3,
        })
    }

    fn diamond_bundles(m: &LinksetManifest) -> Vec<PccReceiptBundle> {
        let (codes, offsets) = diamond_linked_images();
        m.nodes
            .iter()
            .enumerate()
            .zip(codes.iter())
            .map(|((caller_idx, node), code)| {
                let callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo> = m
                    .edges
                    .iter()
                    .filter(|e| e.caller_idx == caller_idx)
                    .enumerate()
                    .map(|(k, e)| {
                        let callee_node = &m.nodes[e.callee_idx];
                        let callee_code = &codes[e.callee_idx];
                        let target_offset = offsets[caller_idx][k];
                        make_linked_callee_info_for_code(
                            k,
                            &callee_node.impl_id,
                            callee_code,
                            target_offset,
                            callee_node.max_stack_bytes as usize,
                            IsaRequirement::BaselineX86_64,
                            None,
                        )
                    })
                    .collect();
                assert_realizable_linked_image_geometry(code, &callees);
                let receipt = make_genuine_linked_pcc_receipt_with_callees(
                    &node.impl_id,
                    code,
                    node.max_stack_bytes as usize,
                    node.step_grade,
                    callees,
                );
                let pcc_receipt =
                    serde_json::to_value(receipt).expect("serialize VerifyLinkedPccReceipt");
                make_bundle_from_receipt_json(
                    node,
                    code,
                    PCC_LINKED_RECEIPT_SCHEMA,
                    pcc_receipt,
                )
            })
            .collect()
    }

    fn verify_diamond_attestations(m: &LinksetManifest) -> Vec<NodeReceiptAttestation> {
        diamond_bundles(m)
            .into_iter()
            .map(|bundle| {
                let expected_env = bundle.receipt_envelope_blake3.clone();
                let commitment = trusted_commitment_for_bundle(&bundle);
                let bundle_json = serde_json::to_string(&bundle).expect("serialize bundle");
                NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json(
                    &bundle_json,
                    &expected_env,
                    &commitment,
                    true,
                )
                .expect("consumer-trusted PCC receipt bundle must verify")
            })
            .collect()
    }

    fn make_canonical_leaf_receipt(leaf: LeafKernel, code_bytes: &[u8]) -> VerifyLeafPccReceipt {
        let semantics_blake3 = leaf.pinned_semantics_blake3().to_string();
        let ssa_blake3 = compute_leaf_ssa_blake3(leaf, &semantics_blake3);
        let stmt_blake3 =
            compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, code_bytes));
        VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: leaf.canonical_name().to_string(),
            elf_path: "unikernel.elf".to_string(),
            elf_blake3: blake3_domain("noble-test-elf/v1", b"unikernel"),
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            vaddr_start: 0x20_5000,
            vaddr_end: 0x20_5000 + code_bytes.len() as u64,
            text_size_bytes: code_bytes.len(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(code_bytes),
            text_blake3: hash_pcc_text_bytes(code_bytes),
            ssa_blake3,
            stmt_blake3,
            semantics_blake3,
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 88,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            static_stack_bound_bytes: leaf.static_stack_bound_bytes(),
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 20,
                nanoda_declarations_checked: 32,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 100,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 2048,
                export_blake3: blake3_domain("noble-test-leaf-exp/v1", code_bytes),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        }
    }

    fn make_mem_pcc_receipt(
        fn_name: &str,
        code_bytes: &[u8],
        proof_mode: ProofMode,
        proof_scope: ProofScope,
        fuel: usize,
        requires_avx2_popcnt: bool,
        requires_avx512bw: bool,
    ) -> VerifyMemPccReceipt {
        let semantics_blake3 = match proof_mode {
            ProofMode::Bounded => PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            ProofMode::Unbounded => ANCHORED_SOURCE_CLOSURE.expect("anchored").to_string(),
            ProofMode::Avx2Unbounded => ANCHORED_AVX2_SOURCE_CLOSURE.expect("avx2").to_string(),
            ProofMode::Avx512Unbounded => {
                ANCHORED_AVX512_SOURCE_CLOSURE.expect("avx512").to_string()
            }
            ProofMode::RespIndexAvx512 => PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3.to_string(),
        };
        let hex = noble_ssa::pcc_ssa::bytes_to_hex(code_bytes);
        VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            proof_mode,
            proof_scope,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: fn_name.to_string(),
            elf_path: "kernel.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1000,
            text_size_bytes: code_bytes.len(),
            text_bytes_hex: hex.clone(),
            verified_text_bytes_hex: hex,
            text_blake3: hash_pcc_text_bytes(code_bytes),
            ssa_blake3: blake3_domain("noble-test-mem-ssa/v1", fn_name.as_bytes()),
            semantics_blake3,
            proof_cache_key: blake3_domain("noble-test-mem-cache/v1", code_bytes),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: vec![0, 1, 8, 64],
            max_unroll: 8,
            fuel,
            symbolic_step_bound: proof_mode.proved_symbolic_step_bound().map(str::to_string),
            writable_buf_params: vec![],
            frame_condition_proved: true,
            requires_avx2_popcnt,
            requires_avx512bw,
            lean_version: "4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: BTreeMap::new(),
            lean_ms: 90,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: "nonce123".to_string(),
            stmt_blake3: blake3_domain("noble-test-mem-stmt/v1", code_bytes),
            olean_cache_mode: "pinned".to_string(),
            independent_kernel_recheck: Some(crate::pcc_mem::IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 25,
                nanoda_declarations_checked: 40,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 120,
                leanexport_ms: 10,
                exported_bytes: 2048,
                export_blake3: blake3_domain("noble-test-mem-exp/v1", code_bytes),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
            tcb_disclosure: crate::pcc_elf::TcbDisclosure {
                schema: "noble-pcc-tcb-disclosure/v1".to_string(),
                lean_kernel: "4.35.0".to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                libleanshared_sha256: String::new(),
                libinit_shared_sha256: String::new(),
                nix_store_anchored: true,
                source_closure_anchored: true,
                olean_manifest_pinned: true,
                bv_decide_native_checker: "none".to_string(),
                isa_semantics_model: "X86_64MemSem".to_string(),
                rust_verifier_frontend: "noble-pcc".to_string(),
                host_wx_execution_harness: "none".to_string(),
                olean_cache_trust_model: "pinned".to_string(),
                independent_kernel_recheck: Some(PCC_TRUST_MODEL_DUAL_KERNEL.to_string()),
            },
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
        }
    }

    #[test]
    fn shared_state_diamond_passes_locked_and_admit() {
        let m = make_shared_state_diamond();
        let policy = default_policy();
        let locked = check_locked(&m).expect("shared-state diamond must pass check_locked");
        assert_eq!(locked.distinct_rx_pages, 3);
        assert_eq!(locked.root_peak_stack_bytes, 144);
        assert_eq!(locked.coherent_state_origins, 1);
        assert_eq!(locked.receipt_backed_nodes, 0);
        assert_eq!(locked.offline_consistent_nodes, 0);

        let structural =
            authorize_now(&m, &policy).expect("shared-state diamond must pass structural+policy");
        assert_eq!(structural.linkset_blake3, locked.linkset_blake3);
        assert_eq!(structural.status, "structural_policy_ok");
        assert!(structural.structural_policy_ok);
        assert!(!structural.admitted);
        assert!(!structural.certificate_bundles_verified);
        assert!(!structural.offline_receipt_consistency_ok);
        assert_eq!(
            structural.admission_authority,
            ADMISSION_AUTHORITY_STRUCTURAL_ONLY
        );
    }

    #[test]
    fn offline_bundles_never_promote_to_admitted_while_in_process_and_trusted_commitment_do() {
        let m = make_shared_state_diamond();
        let policy = default_policy();

        // 1. Offline JSON bundles ONLY produce `offline_receipt_consistency_ok`, NEVER `admitted: true`!
        let offline_bundles: Vec<OfflineNodeReceiptConsistency> = diamond_bundles(&m)
            .into_iter()
            .map(|b| {
                let raw = serde_json::to_string(&b).expect("serialize bundle");
                verify_offline_receipt_bundle_json(&raw, true)
                    .expect("valid offline bundle passes consistency check")
            })
            .collect();
        let offline_locked = check_locked_with_offline_bundles(&m, &offline_bundles, true)
            .expect("offline bundles pass locked consistency");
        assert_eq!(offline_locked.receipt_backed_nodes, 0);
        assert_eq!(offline_locked.offline_consistent_nodes, 4);

        let offline_admit =
            authorize_now_with_offline_bundles(&m, &policy, &offline_bundles, true)
                .expect("offline bundles pass offline policy check");
        assert_eq!(offline_admit.status, "offline_receipt_consistency_ok");
        assert!(!offline_admit.admitted);
        assert!(!offline_admit.certificate_bundles_verified);
        assert!(offline_admit.structural_policy_ok);
        assert!(offline_admit.offline_receipt_consistency_ok);
        assert_eq!(
            offline_admit.admission_authority,
            ADMISSION_AUTHORITY_OFFLINE_CONSISTENCY_ONLY
        );
        assert_eq!(offline_admit.locked.receipt_backed_nodes, 0);
        assert_eq!(offline_admit.locked.offline_consistent_nodes, 4);

        // 2. Live admission via consumer-trusted external commitment -> `admitted: true`!
        let trusted_atts = verify_diamond_attestations(&m);
        let trusted_admit = admit_linkset_with_receipts(&m, &policy, &trusted_atts, true)
            .expect("consumer-trusted attestations admit");
        assert_eq!(trusted_admit.status, "admitted");
        assert!(trusted_admit.admitted);
        assert!(trusted_admit.certificate_bundles_verified);
        assert!(!trusted_admit.offline_receipt_consistency_ok);
        assert_eq!(
            trusted_admit.admission_authority,
            ADMISSION_AUTHORITY_LIVE_TRUSTED_COMMITMENT
        );
        assert_eq!(trusted_admit.locked.receipt_backed_nodes, 4);
        assert_eq!(trusted_admit.locked.offline_consistent_nodes, 0);

        // 3. Live admission via `InProcessVerifiedWitness` -> `admitted: true`!
        //    R19 P0 #1: In-process admission authenticates contract_id, abi_id, impl_cert_blake3,
        //    and System V caller-saved clobbers strictly against verifier-derived receipt identity!
        let (codes, offsets) = diamond_linked_images();
        let mut m_in_proc = m.clone();
        let mut in_proc_atts: Vec<NodeReceiptAttestation> = Vec::new();
        let mut derived_contracts: Vec<String> = Vec::new();
        let node_meta: Vec<(String, usize)> = m_in_proc
            .nodes
            .iter()
            .map(|n| (n.impl_id.clone(), n.max_stack_bytes as usize))
            .collect();
        for ((caller_idx, node), code) in m_in_proc.nodes.iter_mut().enumerate().zip(codes.iter()) {
            let code_blake3 = blake3::hash(code).to_hex().to_string();
            let callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo> = m_in_proc
                .edges
                .iter()
                .filter(|e| e.caller_idx == caller_idx)
                .enumerate()
                .map(|(k, e)| {
                    let (callee_impl_id, callee_stack) = &node_meta[e.callee_idx];
                    let target_offset = offsets[caller_idx][k];
                    make_linked_callee_info_for_code(
                        k,
                        callee_impl_id,
                        &codes[e.callee_idx],
                        target_offset,
                        *callee_stack,
                        IsaRequirement::BaselineX86_64,
                        None,
                    )
                })
                .collect();
            assert_realizable_linked_image_geometry(code, &callees);
            let receipt = make_genuine_linked_pcc_receipt_with_callees(
                &node.impl_id,
                code,
                node.max_stack_bytes as usize,
                node.step_grade,
                callees,
            );
            let witness = InProcessVerifiedWitness::from_linked_receipt(&receipt)
                .expect("in-process witness");
            let derived = witness
                .derive_node_identity(true)
                .expect("verifier-derived in-process node identity");
            node.contract_id = derived.contract_id.clone();
            node.abi_id = derived.abi_id.clone();
            node.clobbers = derived.clobbers.clone();
            derived_contracts.push(derived.contract_id.clone());
            let binding = NodeReceiptBinding {
                impl_id: node.impl_id.clone(),
                contract_id: derived.contract_id,
                abi_id: derived.abi_id,
                target_fabric: derived.target_fabric,
                expected_artifact_blake3: code_blake3,
                impl_cert_blake3: derived.impl_cert_blake3,
                isa_required: node.isa_required.clone(),
                max_stack_bytes: node.max_stack_bytes,
                clobbers: derived.clobbers,
                step_grade: node.step_grade,
            };
            in_proc_atts.push(
                NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                    .expect("in-process verified attestation"),
            );
        }
        // Align edge call-site expected contracts & allowed_clobbers with verifier-derived identities
        let sysv_clobbers: Vec<String> = SYSV_X86_64_CALLER_SAVED_CLOBBERS
            .iter()
            .map(|r| (*r).to_string())
            .collect();
        m_in_proc.nodes[1].callee_assumptions[0].expected_contract_id =
            derived_contracts[0].clone();
        m_in_proc.nodes[1].callee_assumptions[0].allowed_clobbers = sysv_clobbers.clone();
        m_in_proc.nodes[2].callee_assumptions[0].expected_contract_id =
            derived_contracts[0].clone();
        m_in_proc.nodes[2].callee_assumptions[0].allowed_clobbers = sysv_clobbers.clone();
        m_in_proc.nodes[3].callee_assumptions[0].expected_contract_id =
            derived_contracts[1].clone();
        m_in_proc.nodes[3].callee_assumptions[0].allowed_clobbers = sysv_clobbers.clone();
        m_in_proc.nodes[3].callee_assumptions[1].expected_contract_id =
            derived_contracts[2].clone();
        m_in_proc.nodes[3].callee_assumptions[1].allowed_clobbers = sysv_clobbers;
        rehash(&mut m_in_proc);
        let in_proc_admit = authorize_now_with_receipts(&m_in_proc, &policy, &in_proc_atts, true)
            .expect("in-process verified attestations admit");
        assert_eq!(in_proc_admit.status, "admitted");
        assert!(in_proc_admit.admitted);
        assert!(in_proc_admit.certificate_bundles_verified);
        assert_eq!(
            in_proc_admit.admission_authority,
            ADMISSION_AUTHORITY_LIVE_IN_PROCESS
        );

        // 4. Consumer-trusted commitment rejects mismatched envelope hash or mismatched node binding!
        let b0 = &diamond_bundles(&m)[0];
        let c0 = trusted_commitment_for_bundle(b0);
        let wrong_env = blake3_domain("noble-test-wrong-env/v1", b"wrong");
        assert_eq!(
            NodeReceiptAttestation::verify_from_trusted_commitment_bundle(b0, &wrong_env, &c0, true)
                .unwrap_err()
                .code,
            E_LINKSET_RECEIPT_MISMATCH
        );
        let mut wrong_node_commit = c0;
        wrong_node_commit.abi_id = "abi_wrong".to_string();
        assert_eq!(
            NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
                b0,
                &b0.receipt_envelope_blake3,
                &wrong_node_commit,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_RECEIPT_MISMATCH
        );
    }

    #[test]
    fn receipt_backed_verification_pass_and_negative_controls() {
        let m = make_shared_state_diamond();
        let policy = default_policy();
        let receipts = verify_diamond_attestations(&m);

        let admitted = authorize_now_with_receipts(&m, &policy, &receipts, true)
            .expect("genuine receipt-backed linkset must pass");
        assert_eq!(admitted.status, "admitted");
        assert!(admitted.admitted);
        assert!(admitted.structural_policy_ok);
        assert!(admitted.certificate_bundles_verified);
        assert_eq!(admitted.locked.receipt_backed_nodes, 4);

        // 1. Missing receipt -> E_LINKSET_MISSING_RECEIPT
        let err_missing = check_locked_with_receipts(&m, &receipts[1..], true).unwrap_err();
        assert_eq!(err_missing.code, E_LINKSET_MISSING_RECEIPT);

        // 2. Duplicate receipt for the same impl_id -> E_LINKSET_RECEIPT_MISMATCH
        let dup_receipts = vec![receipts[0].clone(), receipts[0].clone()];
        let err_dup = check_locked_with_receipts(&m, &dup_receipts, true).unwrap_err();
        assert_eq!(err_dup.code, E_LINKSET_RECEIPT_MISMATCH);

        // 3. Unverified receipt JSON (`verified: false`) rejected
        let mut bad_unverified = diamond_bundles(&m)[0].clone();
        bad_unverified.pcc_receipt["verified"] = json!(false);
        bad_unverified.pcc_receipt["status"] = json!("rejected");
        let err_unver =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_unverified, true)
                .unwrap_err();
        assert_eq!(err_unver.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 4. Tampered machine-code bytes in receipt JSON rejected
        let mut bad_tampered = diamond_bundles(&m)[0].clone();
        bad_tampered.pcc_receipt["verified_linked_text_hex"] = json!("90909090909090c3");
        let err_tampered =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_tampered, true)
                .unwrap_err();
        assert_eq!(err_tampered.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 5. Unpinned trust_model (`unpinned-dev`) rejected
        let mut bad_unpinned_tm = diamond_bundles(&m)[0].clone();
        bad_unpinned_tm.pcc_receipt["trust_model"] = json!("unpinned-dev");
        let err_unpinned_tm = OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(
            &bad_unpinned_tm,
            true,
        )
        .unwrap_err();
        assert_eq!(err_unpinned_tm.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 6. Unpinned lean_binary_sha256 rejected
        let mut bad_lean_pin = diamond_bundles(&m)[0].clone();
        bad_lean_pin.pcc_receipt["lean_binary_sha256"] =
            json!(blake3_domain("noble-test-fake-lean/v1", b"rogue-lean"));
        let err_lean_pin =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_lean_pin, true)
                .unwrap_err();
        assert_eq!(err_lean_pin.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 7. Unpinned semantics_blake3 rejected
        let mut bad_sem_pin = diamond_bundles(&m)[0].clone();
        bad_sem_pin.pcc_receipt["semantics_blake3"] =
            json!(blake3_domain("noble-test-fake-sem/v1", b"rogue-sem"));
        let err_sem_pin =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_sem_pin, true)
                .unwrap_err();
        assert_eq!(err_sem_pin.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 8. Non-standard axiom (`Lean.ofReduceBool`) in receipt.axioms -> REJECTED!
        let mut bad_axiom = diamond_bundles(&m)[0].clone();
        bad_axiom.pcc_receipt["axioms"] = json!(["propext", "Lean.ofReduceBool"]);
        let err_axiom =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_axiom, true)
                .unwrap_err();
        assert_eq!(err_axiom.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 9. Non-standard axiom (`Lean.ofReduceBool`) inside independent_kernel_recheck.axioms -> REJECTED!
        let mut bad_ind_axiom = diamond_bundles(&m)[0].clone();
        bad_ind_axiom.pcc_receipt["independent_kernel_recheck"]["axioms"] =
            json!(["propext", "Lean.ofReduceBool"]);
        let err_ind_axiom =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_ind_axiom, true)
                .unwrap_err();
        assert_eq!(err_ind_axiom.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 10. Wrong nanoda_stack_size_bytes (256 MiB != 8 MiB) -> REJECTED!
        let mut bad_stack = diamond_bundles(&m)[0].clone();
        bad_stack.pcc_receipt["independent_kernel_recheck"]["nanoda_stack_size_bytes"] =
            json!(268_435_456u64);
        let err_stack =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_stack, true)
                .unwrap_err();
        assert_eq!(err_stack.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 11. Unsigned manifest / arbitrary JSON rejected
        let forged_manifest_json = serde_json::to_string(&m).expect("serialize manifest");
        let err_raw = verify_offline_receipt_bundle_json(&forged_manifest_json, true).unwrap_err();
        assert_eq!(err_raw.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 12. Tampered receipt_envelope_blake3 or impl_cert_blake3 rejected -> E_LINKSET_RECEIPT_MISMATCH
        let mut bad_env = diamond_bundles(&m)[0].clone();
        bad_env.receipt_envelope_blake3 = blake3_domain("noble-test-tampered/v1", b"wrong-env");
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_env, true)
                .unwrap_err()
                .code,
            E_LINKSET_RECEIPT_MISMATCH
        );
        let mut bad_cert = diamond_bundles(&m)[0].clone();
        bad_cert.impl_cert_blake3 = blake3_domain("noble-test-tampered/v1", b"wrong-cert");
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_cert, true)
                .unwrap_err()
                .code,
            E_LINKSET_RECEIPT_MISMATCH
        );

        // 13. Receipt whose artifact_blake3 mismatches the manifest node -> E_LINKSET_RECEIPT_MISMATCH
        let mut m_wrong_art = m.clone();
        m_wrong_art.nodes[0].artifact_blake3 =
            Some(blake3_domain("noble-test-other-art/v1", b"other"));
        rehash(&mut m_wrong_art);
        let err_art =
            authorize_now_with_receipts(&m_wrong_art, &policy, &receipts, true).unwrap_err();
        assert_eq!(err_art.code, E_LINKSET_RECEIPT_MISMATCH);

        // 14. Receipt whose abi_id mismatches the manifest node -> E_LINKSET_RECEIPT_MISMATCH
        let mut m_wrong_abi = m.clone();
        m_wrong_abi.nodes[0].abi_id = "abi_kv_slot_mismatch".to_string();
        rehash(&mut m_wrong_abi);
        let err_abi =
            authorize_now_with_receipts(&m_wrong_abi, &policy, &receipts, true).unwrap_err();
        assert_eq!(err_abi.code, E_LINKSET_RECEIPT_MISMATCH);

        // 15. Bundle claiming max_stack_bytes disagreeing with proved receipt -> E_LINKSET_RECEIPT_MISMATCH
        let mut bad_stack_claim = diamond_bundles(&m)[0].clone();
        bad_stack_claim.max_stack_bytes = 999;
        let err_stack_claim = OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(
            &bad_stack_claim,
            true,
        )
        .unwrap_err();
        assert_eq!(err_stack_claim.code, E_LINKSET_RECEIPT_MISMATCH);
    }

    #[test]
    fn rejects_producer_impossible_8byte_fnv1a_leaf_fixture() {
        // R18 P0-1: an 8-byte synthetic fixture labeled `fnv1a_hash_u8` MUST be rejected fail-closed
        // because canonical `LeafKernel::Fnv1aHashU8` requires exact 47 bytes + canonical SSA/stmt!
        let fake_8byte_code = LEAF_CODE_BYTES;
        assert_eq!(fake_8byte_code.len(), 8);
        let fake_raw_blake3 = blake3::hash(fake_8byte_code).to_hex().to_string();
        let fake_receipt = VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            leaf_name: "fnv1a_hash_u8".to_string(),
            fn_name: "fnv1a_hash_u8".to_string(),
            elf_path: "unikernel.elf".to_string(),
            elf_blake3: blake3_domain("noble-test-elf/v1", b"unikernel"),
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            vaddr_start: 0x20_5000,
            vaddr_end: 0x20_5000 + fake_8byte_code.len() as u64,
            text_size_bytes: fake_8byte_code.len(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(fake_8byte_code),
            text_blake3: hash_pcc_text_bytes(fake_8byte_code),
            ssa_blake3: compute_leaf_ssa_blake3(
                LeafKernel::Fnv1aHashU8,
                LeafKernel::Fnv1aHashU8.pinned_semantics_blake3(),
            ),
            stmt_blake3: compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                LeafKernel::Fnv1aHashU8,
                fake_8byte_code,
            )),
            semantics_blake3: LeafKernel::Fnv1aHashU8.pinned_semantics_blake3().to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 88,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            static_stack_bound_bytes: 0,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 20,
                nanoda_declarations_checked: 32,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 100,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 2048,
                export_blake3: blake3_domain("noble-test-leaf-exp/v1", fake_8byte_code),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let fake_json = serde_json::to_string(&fake_receipt).expect("serialize fake leaf receipt");
        let binding = NodeReceiptBinding {
            impl_id: "impl_fnv1a_fake_8byte".to_string(),
            contract_id: "ctr_fnv1a".to_string(),
            abi_id: "abi_fnv1a_x86_64".to_string(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: fake_raw_blake3.clone(),
            impl_cert_blake3: blake3_domain("noble-impl-cert/v1", b"fake-fnv1a-8b"),
            isa_required: vec!["sse42".to_string()],
            max_stack_bytes: 0,
            clobbers: vec!["rax".to_string()],
            step_grade: None,
        };
        let err = verify_offline_receipt_json(&fake_json, &binding, true).unwrap_err();
        assert_eq!(err.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // Also reject 47-byte NOP forgery claiming `fnv1a_hash_u8`!
        let fake_47_nops = vec![0x90u8; 47];
        let nop_receipt = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &fake_47_nops);
        let nop_json = serde_json::to_string(&nop_receipt).expect("serialize nop leaf");
        let mut nop_binding = binding.clone();
        nop_binding.expected_artifact_blake3 = blake3::hash(&fake_47_nops).to_hex().to_string();
        assert_eq!(
            verify_offline_receipt_json(&nop_json, &nop_binding, true)
                .unwrap_err()
                .code,
            E_LINKSET_LEAF_NONCANONICAL_BYTES
        );

        // Also reject tampered ssa_blake3 / stmt_blake3 on real 47-byte fnv1a_hash_u8!
        let real_fnv1a = hex_to_bytes(FNV1A_TEXT_HEX).expect("canonical 47-byte fnv1a");
        let mut bad_ssa = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &real_fnv1a);
        bad_ssa.ssa_blake3 = blake3_domain("noble-test-bad-ssa/v1", b"wrong");
        let mut real_binding = binding.clone();
        real_binding.expected_artifact_blake3 = blake3::hash(&real_fnv1a).to_hex().to_string();
        assert_eq!(
            verify_offline_receipt_json(
                &serde_json::to_string(&bad_ssa).expect("json"),
                &real_binding,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_RECEIPT
        );

        let mut bad_stmt = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &real_fnv1a);
        bad_stmt.stmt_blake3 = blake3_domain("noble-test-bad-stmt/v1", b"wrong");
        assert_eq!(
            verify_offline_receipt_json(
                &serde_json::to_string(&bad_stmt).expect("json"),
                &real_binding,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_RECEIPT
        );

        // Also reject unknown leaf_name!
        let mut unknown_leaf = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &real_fnv1a);
        unknown_leaf.leaf_name = "totally_unknown_leaf".to_string();
        assert_eq!(
            verify_offline_receipt_json(
                &serde_json::to_string(&unknown_leaf).expect("json"),
                &real_binding,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_RECEIPT
        );
    }

    #[test]
    fn verify_from_raw_receipt_json_supports_canonical_47byte_fnv1a_leaf_and_store_world_receipts() {
        let leaf_code = hex_to_bytes(FNV1A_TEXT_HEX).expect("canonical 47-byte fnv1a_hash_u8");
        assert_eq!(leaf_code.len(), 47);
        let leaf_raw_blake3 = blake3::hash(&leaf_code).to_hex().to_string();
        let leaf_receipt = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &leaf_code);
        let leaf_json = serde_json::to_string(&leaf_receipt).expect("serialize leaf receipt");
        let binding = NodeReceiptBinding {
            impl_id: "impl_fnv1a_leaf".to_string(),
            contract_id: "ctr_fnv1a".to_string(),
            abi_id: "abi_fnv1a_x86_64".to_string(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: leaf_raw_blake3.clone(),
            impl_cert_blake3: blake3_domain("noble-impl-cert/v1", b"canonical-fnv1a-47b"),
            isa_required: vec![],
            max_stack_bytes: 0,
            clobbers: vec!["rax".to_string()],
            step_grade: None,
        };
        let off = verify_offline_receipt_json(&leaf_json, &binding, true)
            .expect("genuine canonical 47-byte fnv1a leaf PCC receipt must verify");
        assert!(off.verified());
        assert!(off.independent_kernel_recheck());
        assert_eq!(off.artifact_blake3(), leaf_raw_blake3);
        assert_eq!(off.code_blake3(), leaf_raw_blake3);
        assert_eq!(off.receipt_schema(), PCC_LEAF_RECEIPT_SCHEMA);
        assert_eq!(off.proved_stack_bound(), Some(0));
        assert_eq!(off.proved_step_bound(), None);
        assert!(off.proved_isa_required().is_empty());

        // Canonical 134-byte `bytes_eq_avx512` leaf MUST require both `avx512bw` and `avx512f`!
        let beq_code = hex_to_bytes(BYTES_EQ_TEXT_HEX).expect("canonical 134-byte bytes_eq_avx512");
        assert_eq!(beq_code.len(), 134);
        let beq_receipt = make_canonical_leaf_receipt(LeafKernel::BytesEqAvx512, &beq_code);
        let beq_json = serde_json::to_string(&beq_receipt).expect("serialize beq leaf");
        let mut beq_binding = binding.clone();
        beq_binding.impl_id = "impl_bytes_eq_avx512".to_string();
        beq_binding.expected_artifact_blake3 = blake3::hash(&beq_code).to_hex().to_string();
        beq_binding.isa_required = vec!["avx2".to_string()];
        assert_eq!(
            verify_offline_receipt_json(&beq_json, &beq_binding, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );
        // CPUID-only `avx512bw` + `avx512f` without OS XCR0 state MUST also fail closed (R20 P1 #3)!
        beq_binding.isa_required = vec!["avx512bw".to_string(), "avx512f".to_string()];
        assert_eq!(
            verify_offline_receipt_json(&beq_json, &beq_binding, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );
        beq_binding.isa_required = vec![
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let beq_off = verify_offline_receipt_json(&beq_json, &beq_binding, true)
            .expect("canonical 134-byte bytes_eq_avx512 passes with avx512bw + avx512f + XCR0");
        assert!(beq_off.proved_isa_required().contains("avx512bw"));
        assert!(beq_off.proved_isa_required().contains("avx512f"));
        assert!(beq_off.proved_isa_required().contains("xcr0_ymm"));
        assert!(beq_off.proved_isa_required().contains("xcr0_zmm"));
        assert!(beq_off.proved_isa_required().contains("xcr0_opmask"));

        // VerifyStoreWorldPccReceipt for `kv_wire_tx` (calling `bytes_eq_avx512`) MUST extract
        // `proved_isa_required = {"avx512bw", "avx512f"}` and `proved_step_bound = None`!
        let (sw_code_vec, sw_offs) = assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&beq_code]);
        let sw_code = sw_code_vec.as_slice();
        let sw_raw_blake3 = blake3::hash(sw_code).to_hex().to_string();
        let sw_receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            program: "kv_wire_tx".to_string(),
            fn_name: "kv_wire_tx".to_string(),
            ssa_blake3: Some(blake3_domain("noble-test-sw-ssa/v1", b"kv_wire_tx")),
            stmt_blake3: blake3_domain("noble-test-sw-stmt/v1", sw_code),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: blake3_domain("noble-test-sw-elf/v1", b"sw.so"),
            extraction_mode: Some(crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol),
            caller_len: sw_offs[0],
            linked_text_len: sw_code.len(),
            frame_bytes: 352,
            static_stack_bound_bytes: 368,
            linked_text_blake3: hash_pcc_text_bytes(sw_code),
            raw_linked_text_blake3: sw_raw_blake3.clone(),
            verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(sw_code),
            vaddr_start: 0x20_8000,
            vaddr_end: 0x20_8000 + sw_code.len() as u64,
            callees: vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "bytes_eq_avx512".to_string(),
                builtin_kind: Some(BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::BytesEqAvx512)
                    .expect("canonical bytes_eq_avx512 ssa"),
                raw_text_blake3: blake3::hash(&beq_code).to_hex().to_string(),
                text_blake3: hash_pcc_text_bytes(&beq_code),
                target_offset: sw_offs[0],
                byte_len: beq_code.len(),
                arity: 3,
                static_stack_bytes: 0,
                isa_required: vec!["avx512bw".to_string(), "avx512f".to_string()],
                body_subranges: vec![crate::pcc_store_world::CodeBodySubrange {
                    start_offset: 0,
                    end_offset: beq_code.len() as u64,
                }],
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "bytes_eq_avx512".to_string(),
                callee_code_blake3: blake3::hash(&beq_code).to_hex().to_string(),
                callee_ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::BytesEqAvx512)
                    .expect("canonical bytes_eq_avx512 ssa"),
                callee_contract_blake3: None,
            }],
            transitive_isa_required: vec!["avx512bw".to_string(), "avx512f".to_string()],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 150,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 30,
                    nanoda_declarations_checked: 64,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 10,
                    exported_bytes: 4096,
                    export_blake3: blake3_domain("noble-test-sw-exp/v1", sw_code),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 200,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: vec![],
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let sw_json = serde_json::to_string(&sw_receipt).expect("serialize sw receipt");
        let mut sw_binding = NodeReceiptBinding {
            impl_id: "impl_kv_wire_tx".to_string(),
            contract_id: "ctr_kv_wire_tx".to_string(),
            abi_id: "abi_kv_wire_tx".to_string(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: sw_raw_blake3,
            impl_cert_blake3: blake3_domain("noble-impl-cert/v1", b"sw-kv-wire-tx"),
            isa_required: vec!["avx2".to_string()],
            max_stack_bytes: 368,
            clobbers: vec!["rax".to_string()],
            step_grade: None,
        };
        assert_eq!(
            verify_offline_receipt_json(&sw_json, &sw_binding, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );
        sw_binding.isa_required = vec!["avx512bw".to_string(), "avx512f".to_string()];
        assert_eq!(
            verify_offline_receipt_json(&sw_json, &sw_binding, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );
        sw_binding.isa_required = vec![
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let sw_off = verify_offline_receipt_json(&sw_json, &sw_binding, true)
            .expect("StoreWorld kv_wire_tx passes with avx512bw + avx512f + XCR0");
        assert_eq!(sw_off.proved_stack_bound(), Some(368));
        assert_eq!(sw_off.proved_step_bound(), None);
        assert!(sw_off.proved_isa_required().contains("avx512bw"));
        assert!(sw_off.proved_isa_required().contains("avx512f"));
        assert!(sw_off.proved_isa_required().contains("xcr0_ymm"));
        assert!(sw_off.proved_isa_required().contains("xcr0_zmm"));
        assert!(sw_off.proved_isa_required().contains("xcr0_opmask"));
    }

    #[test]
    fn never_backfills_unproved_stack_or_bounded_step_from_bundle_claims() {
        // R18 P1 #1(a): a VerifyMemPccReceipt with proved_stack_bound=None or ProofScope::Bounded
        // MUST NEVER backfill stack or unconditional step bounds from bundle claims!
        let mut m = make_shared_state_diamond();
        // Make a 1-node manifest so we can test leaf/node admission cleanly.
        let mut single_node = m.nodes[0].clone();
        single_node.max_stack_bytes = 64;
        single_node.live_stack_bytes = 32;
        single_node.step_grade = Some(512);
        single_node.isa_required = vec!["avx2".to_string()];
        single_node.callee_assumptions = vec![];
        m.root_idx = 0;
        m.nodes = vec![single_node.clone()];
        m.edges = vec![];
        rehash(&mut m);
        let policy = default_policy();

        // Case 1: VerifyMemPccReceipt with ProofMode::Bounded + ProofScope::Bounded { lengths: [0,1,8] }
        let mem_bounded = make_mem_pcc_receipt(
            &single_node.impl_id,
            LEAF_CODE_BYTES,
            ProofMode::Bounded,
            ProofScope::Bounded {
                lengths: vec![0, 1, 8],
            },
            512,
            false,
            false,
        );
        let mem_bounded_bundle = make_bundle_from_receipt_json(
            &single_node,
            LEAF_CODE_BYTES,
            PCC_MEM_PROOF_SCHEMA_V3,
            serde_json::to_value(&mem_bounded).expect("serialize mem receipt"),
        );
        let mem_bounded_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &mem_bounded_bundle,
            &mem_bounded_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&mem_bounded_bundle),
            true,
        )
        .expect("mem receipt bundle authenticates structurally with honest None proved bounds");
        assert_eq!(mem_bounded_att.proved_stack_bound(), None);
        assert_eq!(mem_bounded_att.proved_step_bound(), None);
        assert_eq!(mem_bounded_att.bounded_step_bound(), Some(512));
        assert!(matches!(
            mem_bounded_att.proof_scope(),
            Some(ProofScope::Bounded { lengths: _ })
        ));
        let err_mem_bounded =
            authorize_now_with_receipts(&m, &policy, &[mem_bounded_att], true).unwrap_err();
        assert_eq!(err_mem_bounded.code, E_LINKSET_UNPROVED_RESOURCE_BOUND);

        // Case 2: VerifyMemPccReceipt with ProofMode::Bounded + ProofScope::LoopFree (proves step=512,
        // still has proved_stack_bound=None) -> MUST fail closed on max_stack_bytes!
        let mem_loop_free = make_mem_pcc_receipt(
            &single_node.impl_id,
            LEAF_CODE_BYTES,
            ProofMode::Bounded,
            ProofScope::LoopFree,
            512,
            false,
            false,
        );
        let mem_lf_bundle = make_bundle_from_receipt_json(
            &single_node,
            LEAF_CODE_BYTES,
            PCC_MEM_PROOF_SCHEMA_V3,
            serde_json::to_value(&mem_loop_free).expect("serialize mem loop-free"),
        );
        let mem_lf_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &mem_lf_bundle,
            &mem_lf_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&mem_lf_bundle),
            true,
        )
        .expect("mem loop-free bundle verifies with honest None stack bound");
        assert_eq!(mem_lf_att.proved_stack_bound(), None);
        assert_eq!(mem_lf_att.proved_step_bound(), Some(512));
        assert_eq!(mem_lf_att.bounded_step_bound(), None);
        assert_eq!(
            check_locked_with_receipts(&m, &[mem_lf_att], true)
                .unwrap_err()
                .code,
            E_LINKSET_UNPROVED_RESOURCE_BOUND
        );

        // Case 3: VerifyLinkedPccReceipt with proved_stack_bound=Some(64) but static_step_bound=None
        // wrapped in a bundle claiming step_grade=Some(512) -> MUST NOT backfill step bound and MUST
        // fail closed with E_LINKSET_UNPROVED_RESOURCE_BOUND!
        let linked_no_step = make_genuine_linked_pcc_receipt_json(
            &single_node.impl_id,
            LEAF_CODE_BYTES,
            64,
            None,
        );
        let linked_no_step_bundle = make_bundle_from_receipt_json(
            &single_node,
            LEAF_CODE_BYTES,
            PCC_LINKED_RECEIPT_SCHEMA,
            linked_no_step,
        );
        let linked_no_step_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &linked_no_step_bundle,
            &linked_no_step_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&linked_no_step_bundle),
            true,
        )
        .expect("linked receipt with None step bound verifies with honest proved_step_bound=None");
        assert_eq!(linked_no_step_att.proved_stack_bound(), Some(64));
        assert_eq!(linked_no_step_att.proved_step_bound(), None);
        assert_eq!(
            check_locked_with_receipts(&m, &[linked_no_step_att], true)
                .unwrap_err()
                .code,
            E_LINKSET_UNPROVED_RESOURCE_BOUND
        );
    }

    #[test]
    fn linked_avx512_callee_and_mem_avx2_popcnt_isa_requirements_are_enforced_fail_closed() {
        // R18 P1 #1(b): VerifyLinkedPccReceipt with an AVX-512 callee is REJECTED if the bundle OR
        // manifest node omits `"avx512bw"` or `"avx512f"`!
        let base_m = make_shared_state_diamond();
        let mut node = base_m.nodes[0].clone();
        node.callee_assumptions = vec![];
        // R19 P1 #1: a linked caller with >= 1 callee has proved_step_bound=None (caller-only steps
        // are not an unconditional whole-call step bound), so step_grade must be None here.
        node.step_grade = None;
        node.isa_required = vec![
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];

        let bytes_eq_code = hex_to_bytes(BYTES_EQ_TEXT_HEX).expect("canonical bytes_eq_avx512 hex");
        let bytes_eq_b3 = blake3::hash(&bytes_eq_code).to_hex().to_string();
        let (caller_avx512_code, caller_avx512_offs) =
            assemble_linked_image_bytes(LEAF_CODE_BYTES, &[&bytes_eq_code]);
        node.artifact_blake3 = Some(blake3::hash(&caller_avx512_code).to_hex().to_string());
        node.rx_bytes = caller_avx512_code.len() as u64;
        let avx512_callee = crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "bytes_eq_avx512".to_string(),
            depth: 1,
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::BytesEqAvx512)
                .expect("canonical bytes_eq_avx512 ssa"),
            raw_text_blake3: bytes_eq_b3.clone(),
            text_blake3: hash_pcc_text_bytes(&bytes_eq_code),
            target_offset: caller_avx512_offs[0],
            byte_len: bytes_eq_code.len(),
            arity: 3,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: IsaRequirement::Avx512BwZmmXcr0,
            contract_max_stack_bytes: None,
            body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes_eq_code.len() as u64,
            }],
        };
        assert_realizable_linked_image_geometry(&caller_avx512_code, std::slice::from_ref(&avx512_callee));
        let linked_avx512 = make_genuine_linked_pcc_receipt_with_callees(
            &node.impl_id,
            &caller_avx512_code,
            node.max_stack_bytes as usize,
            node.step_grade,
            vec![avx512_callee],
        );
        let linked_avx512_json =
            serde_json::to_value(&linked_avx512).expect("serialize linked avx512 receipt");

        // Bundle omitting `avx512bw` -> rejected with E_LINKSET_ISA_UNPROVED_OR_MISMATCH!
        let mut node_missing_bw = node.clone();
        node_missing_bw.isa_required = vec![
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let bad_bundle_bw = make_bundle_from_receipt_json(
            &node_missing_bw,
            &caller_avx512_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            linked_avx512_json.clone(),
        );
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_bundle_bw, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // Bundle omitting `avx512f` -> rejected with E_LINKSET_ISA_UNPROVED_OR_MISMATCH!
        let mut node_missing_f = node.clone();
        node_missing_f.isa_required = vec![
            "avx512bw".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let bad_bundle_f = make_bundle_from_receipt_json(
            &node_missing_f,
            &caller_avx512_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            linked_avx512_json.clone(),
        );
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_bundle_f, true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // Valid bundle declaring `avx512bw`, `avx512f`, AND OS XCR0 vector state, paired against a
        // manifest node omitting `avx512bw` -> `check_locked_with_receipts` rejects with
        // E_LINKSET_ISA_UNPROVED_OR_MISMATCH!
        let good_bundle = make_bundle_from_receipt_json(
            &node,
            &caller_avx512_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            linked_avx512_json,
        );
        let good_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &good_bundle,
            &good_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&good_bundle),
            true,
        )
        .expect("bundle with avx512bw + avx512f + XCR0 verifies");
        assert!(good_att.proved_isa_required().contains("avx512bw"));
        assert!(good_att.proved_isa_required().contains("avx512f"));
        assert!(good_att.proved_isa_required().contains("xcr0_ymm"));
        assert!(good_att.proved_isa_required().contains("xcr0_zmm"));
        assert!(good_att.proved_isa_required().contains("xcr0_opmask"));

        let mut m_missing_isa = base_m.clone();
        m_missing_isa.root_idx = 0;
        m_missing_isa.nodes = vec![node_missing_bw];
        m_missing_isa.edges = vec![];
        rehash(&mut m_missing_isa);
        assert_eq!(
            check_locked_with_receipts(&m_missing_isa, std::slice::from_ref(&good_att), true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // R21 P0-1: Zero-edge manifest paired with a 1-callee AVX-512 receipt MUST fail closed!
        let mut m_undeclared_edge = base_m.clone();
        m_undeclared_edge.root_idx = 0;
        m_undeclared_edge.nodes = vec![node.clone()];
        m_undeclared_edge.edges = vec![];
        rehash(&mut m_undeclared_edge);
        let mut avx512_policy = default_policy();
        avx512_policy.isa_profile.push("avx512bw".to_string());
        avx512_policy.isa_profile.push("avx512f".to_string());
        avx512_policy.isa_profile.push("xcr0_opmask".to_string());
        avx512_policy.isa_profile.push("xcr0_ymm".to_string());
        avx512_policy.isa_profile.push("xcr0_zmm".to_string());
        assert_eq!(
            authorize_now_with_receipts(
                &m_undeclared_edge,
                &avx512_policy,
                std::slice::from_ref(&good_att),
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // Manifest node WITH `avx512bw`, `avx512f`, OS XCR0, AND matching declared edge to
        // canonical `bytes_eq_avx512` leaf + matching policy -> PASSES!
        let mut callee_leaf_node = node.clone();
        callee_leaf_node.impl_id = "impl_0_bytes_eq_avx512".to_string();
        callee_leaf_node.contract_id = "ctr_bytes_eq_avx512".to_string();
        callee_leaf_node.abi_id = "abi_bytes_eq_avx512".to_string();
        callee_leaf_node.artifact_blake3 = Some(bytes_eq_b3);
        callee_leaf_node.max_stack_bytes = LeafKernel::BytesEqAvx512.static_stack_bound_bytes();
        callee_leaf_node.live_stack_bytes = 0;
        callee_leaf_node.rx_pages = vec![10];
        callee_leaf_node.rx_bytes = bytes_eq_code.len() as u64;
        callee_leaf_node.rank = 0;
        callee_leaf_node.callee_assumptions = vec![];

        let mut caller_node = node.clone();
        caller_node.impl_id = "impl_1_avx512_caller".to_string();
        caller_node.rx_pages = vec![11];
        caller_node.rank = 1;
        caller_node.callee_assumptions = vec![CallSiteAssumption {
            site_id: 0,
            expected_contract_id: callee_leaf_node.contract_id.clone(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: callee_leaf_node.max_stack_bytes,
            allowed_clobbers: callee_leaf_node.clobbers.clone(),
            step_grade: None,
            caps: callee_leaf_node.caps.clone(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: 32,
            call_overhead: 16,
        }];
        let caller_bundle = make_bundle_from_receipt_json(
            &caller_node,
            &caller_avx512_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&linked_avx512).expect("serialize linked avx512"),
        );
        let caller_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &caller_bundle,
            &caller_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&caller_bundle),
            true,
        )
        .expect("caller AVX-512 attestation verifies");
        let callee_leaf_receipt =
            make_canonical_leaf_receipt(LeafKernel::BytesEqAvx512, &bytes_eq_code);
        let callee_leaf_bundle = make_bundle_from_receipt_json(
            &callee_leaf_node,
            &bytes_eq_code,
            PCC_LEAF_RECEIPT_SCHEMA,
            serde_json::to_value(&callee_leaf_receipt).expect("serialize leaf receipt"),
        );
        let callee_leaf_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &callee_leaf_bundle,
            &callee_leaf_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&callee_leaf_bundle),
            true,
        )
        .expect("canonical bytes_eq_avx512 leaf attestation verifies");

        let mut m_full_isa = base_m;
        m_full_isa.root_idx = 1;
        m_full_isa.nodes = vec![callee_leaf_node, caller_node];
        m_full_isa.edges = vec![LinkEdge {
            caller_idx: 1,
            site_id: 0,
            callee_idx: 0,
            state_token: None,
            subsumption_blake3: None,
        }];
        rehash(&mut m_full_isa);
        let admitted = authorize_now_with_receipts(
            &m_full_isa,
            &avx512_policy,
            &[callee_leaf_att, caller_att],
            true,
        )
        .expect("AVX-512 linked caller + canonical leaf with full ISA + XCR0 passes");
        assert!(admitted.admitted);

        // R18 P1 #1(c) + R20 P1 #3: VerifyMemPccReceipt with `requires_avx2_popcnt: true` MUST
        // require `"avx2"`, `"popcnt"`, AND `"xcr0_ymm"`!
        let mem_avx2_popcnt = make_mem_pcc_receipt(
            &node.impl_id,
            LEAF_CODE_BYTES,
            ProofMode::Avx2Unbounded,
            ProofScope::Unbounded {
                max_admissible_len: u64::MAX,
            },
            0,
            true,
            false,
        );
        let mem_json =
            serde_json::to_value(&mem_avx2_popcnt).expect("serialize mem avx2+popcnt receipt");

        // Only `avx2` (omitting `popcnt`/`xcr0_ymm`) -> REJECTED!
        let mut node_only_avx2 = node.clone();
        node_only_avx2.isa_required = vec!["avx2".to_string()];
        let bundle_only_avx2 = make_bundle_from_receipt_json(
            &node_only_avx2,
            LEAF_CODE_BYTES,
            PCC_MEM_PROOF_SCHEMA_V3,
            mem_json.clone(),
        );
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(
                &bundle_only_avx2,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // Only `popcnt` (omitting `avx2`/`xcr0_ymm`) -> REJECTED!
        let mut node_only_popcnt = node.clone();
        node_only_popcnt.isa_required = vec!["popcnt".to_string()];
        let bundle_only_popcnt = make_bundle_from_receipt_json(
            &node_only_popcnt,
            LEAF_CODE_BYTES,
            PCC_MEM_PROOF_SCHEMA_V3,
            mem_json.clone(),
        );
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(
                &bundle_only_popcnt,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // `avx2` + `popcnt` + `xcr0_ymm` -> authenticates with complete proved_isa_required!
        let mut node_avx2_popcnt = node;
        node_avx2_popcnt.isa_required = vec![
            "avx2".to_string(),
            "popcnt".to_string(),
            "xcr0_ymm".to_string(),
        ];
        let bundle_both = make_bundle_from_receipt_json(
            &node_avx2_popcnt,
            LEAF_CODE_BYTES,
            PCC_MEM_PROOF_SCHEMA_V3,
            mem_json,
        );
        let off_both =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bundle_both, true)
                .expect("mem avx2+popcnt+xcr0_ymm bundle verifies");
        assert!(off_both.proved_isa_required().contains("avx2"));
        assert!(off_both.proved_isa_required().contains("popcnt"));
        assert!(off_both.proved_isa_required().contains("xcr0_ymm"));
        assert_eq!(off_both.proved_stack_bound(), None);
    }

    #[test]
    fn receipt_envelope_uses_dedicated_domain_disjoint_from_layer4_impl_cert() {
        // R18 P2 #1: linkset receipt envelope MUST use `"noble-linkset-receipt-envelope/v1"`,
        // disjoint from canonical Layer-4 `"noble-impl-cert/v1"`, and explicitly carry & bind
        // canonical Layer-4 `impl_cert_blake3`!
        assert_eq!(
            PCC_RECEIPT_ENVELOPE_DOMAIN,
            "noble-linkset-receipt-envelope/v1"
        );
        assert_ne!(
            PCC_RECEIPT_ENVELOPE_DOMAIN,
            noble_ssa::identity::DOMAIN_IMPL_CERT
        );

        let m = make_shared_state_diamond();
        let b0 = make_verified_bundle_for_node(&m.nodes[0], LEAF_CODE_BYTES);
        let code_blake3 = blake3::hash(LEAF_CODE_BYTES).to_hex().to_string();
        let receipt_blake3 = compute_pcc_receipt_blake3(&b0.pcc_receipt).expect("receipt hash");
        let layer4 = make_layer4_impl_cert_blake3(&m.nodes[0], &code_blake3);
        assert_eq!(b0.impl_cert_blake3, layer4);
        assert_ne!(b0.receipt_envelope_blake3, b0.impl_cert_blake3);

        // Changing `impl_cert_blake3` or `target_fabric` MUST change `receipt_envelope_blake3`!
        let mut altered_binding = NodeReceiptBinding {
            impl_id: b0.impl_id.clone(),
            contract_id: b0.contract_id.clone(),
            abi_id: b0.abi_id.clone(),
            target_fabric: b0.target_fabric,
            expected_artifact_blake3: b0.artifact_blake3.clone(),
            impl_cert_blake3: blake3_domain("noble-impl-cert/v1", b"different-layer4-cert"),
            isa_required: b0.isa_required.clone(),
            max_stack_bytes: b0.max_stack_bytes,
            clobbers: b0.clobbers.clone(),
            step_grade: b0.step_grade,
        };
        let altered_env = compute_receipt_envelope_blake3(
            &altered_binding,
            &code_blake3,
            PCC_LINKED_RECEIPT_SCHEMA,
            &receipt_blake3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .expect("altered envelope");
        assert_ne!(altered_env, b0.receipt_envelope_blake3);

        altered_binding.impl_cert_blake3 = layer4;
        let restored_env = compute_receipt_envelope_blake3(
            &altered_binding,
            &code_blake3,
            PCC_LINKED_RECEIPT_SCHEMA,
            &receipt_blake3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .expect("restored envelope");
        assert_eq!(restored_env, b0.receipt_envelope_blake3);
    }

    #[test]
    fn independent_origins_with_distinct_repr_ids_pass() {
        let (d1, r1) = repr_kv_soa_fnv1a();
        let (d2, r2) = repr_kv_soa_siphash();
        assert_ne!(r1, r2, "fnv1a and siphash dict_ops MUST yield distinct repr_id");

        let mut base = make_shared_state_diamond();
        let mut n0 = base.nodes[0].clone();
        n0.impl_id = "impl_0_store_a_fnv1a".to_string();
        n0.contract_id = "ctr_store_a".to_string();
        n0.repr_id = Some(r1);
        n0.repr_descriptor = Some(d1);
        n0.rx_pages = vec![20];

        let mut n1 = base.nodes[0].clone();
        n1.impl_id = "impl_1_store_b_siphash".to_string();
        n1.contract_id = "ctr_store_b".to_string();
        n1.repr_id = Some(r2);
        n1.repr_descriptor = Some(d2);
        n1.rx_pages = vec![21];

        let mut root = base.nodes[3].clone();
        root.impl_id = "impl_2_dual_root".to_string();
        root.rank = 1;
        root.rx_pages = vec![22];
        root.callee_assumptions[0].expected_contract_id = "ctr_store_a".to_string();
        root.callee_assumptions[1].expected_contract_id = "ctr_store_b".to_string();

        base.root_idx = 2;
        base.heap_budget = 16384;
        base.nodes = vec![n0, n1, root];
        base.edges = vec![
            LinkEdge {
                caller_idx: 2,
                site_id: 0,
                callee_idx: 0,
                state_token: Some(1),
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 2,
                site_id: 1,
                callee_idx: 1,
                state_token: Some(2),
                subsumption_blake3: None,
            },
        ];
        rehash(&mut base);

        let rec = authorize_now(&base, &default_policy())
            .expect("independent origins with distinct repr_ids must pass");
        assert_eq!(rec.locked.coherent_state_origins, 2);
    }

    #[test]
    fn historical_hash_invariant_under_post_freeze_revocation() {
        let m = make_shared_state_diamond();
        let orig_hash = compute_linkset_blake3(&m);
        assert!(authorize_now(&m, &default_policy()).is_ok());

        let mut revoked_policy = default_policy();
        revoked_policy
            .revoked_impls
            .push("impl_0_kv_leaf_avx2".to_string());

        assert_eq!(compute_linkset_blake3(&m), orig_hash);
        let locked = check_locked(&m).expect("check_locked must remain independent of revocations");
        assert_eq!(locked.linkset_blake3, orig_hash);
        let err = authorize_now(&m, &revoked_policy).unwrap_err();
        assert_eq!(err.code, E_LINKSET_REVOKED_CERT);
    }

    #[test]
    fn tampered_manifest_without_rehash_rejected() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].arena_bytes = 2048;
        let err = check_locked(&m).unwrap_err();
        assert_eq!(err.code, E_LINKSET_HASH_MISMATCH);
    }

    #[test]
    fn neg_01_xy_cycle() {
        let mut m = make_shared_state_diamond();
        let mut x = m.nodes[1].clone();
        x.impl_id = "impl_x".to_string();
        x.contract_id = "ctr_x".to_string();
        x.rank = 1;
        x.max_stack_bytes = 256;
        x.step_grade = Some(96);
        x.callee_assumptions[0].expected_contract_id = "ctr_y".to_string();
        x.callee_assumptions[0].max_stack_bytes = 256;
        x.callee_assumptions[0].step_grade = Some(128);

        let mut y = m.nodes[2].clone();
        y.impl_id = "impl_y".to_string();
        y.contract_id = "ctr_y".to_string();
        y.rank = 0;
        y.max_stack_bytes = 256;
        y.step_grade = Some(80);
        y.callee_assumptions[0].expected_contract_id = "ctr_x".to_string();
        y.callee_assumptions[0].max_stack_bytes = 256;
        y.callee_assumptions[0].step_grade = Some(128);

        m.root_idx = 0;
        m.nodes = vec![x, y];
        m.edges = vec![
            LinkEdge {
                caller_idx: 0,
                site_id: 0,
                callee_idx: 1,
                state_token: None,
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
        ];
        rehash(&mut m);
        assert_eq!(check_locked(&m).unwrap_err().code, E_LINKSET_CYCLE);
    }

    #[test]
    fn neg_02_repr_mismatch() {
        let mut m = make_shared_state_diamond();
        let (aos_desc, aos_id) = repr_kv_aos_fnv1a();
        m.nodes[2].repr_id = Some(aos_id);
        m.nodes[2].repr_descriptor = Some(aos_desc);
        rehash(&mut m);
        assert_eq!(check_locked(&m).unwrap_err().code, E_LINKSET_REPR_MISMATCH);
    }

    #[test]
    fn neg_03_dict_incoherence() {
        let mut m = make_shared_state_diamond();
        let (sip_desc, sip_id) = repr_kv_soa_siphash();
        m.nodes[2].repr_id = Some(sip_id);
        m.nodes[2].repr_descriptor = Some(sip_desc);
        rehash(&mut m);
        assert_eq!(check_locked(&m).unwrap_err().code, E_LINKSET_REPR_MISMATCH);
    }

    #[test]
    fn neg_04_stack_exceeded() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].max_stack_bytes = 72;
        rehash(&mut m);
        assert_eq!(check_locked(&m).unwrap_err().code, E_LINKSET_STACK_EXCEEDED);
    }

    #[test]
    fn neg_05_absent_step_grade() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].step_grade = None;
        rehash(&mut m);
        assert_eq!(
            check_locked(&m).unwrap_err().code,
            E_LINKSET_ABSENT_STEP_GRADE
        );
    }

    #[test]
    fn neg_06_extra_clobber() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].clobbers = vec!["r10".to_string(), "r12".to_string()];
        rehash(&mut m);
        assert_eq!(check_locked(&m).unwrap_err().code, E_LINKSET_EXTRA_CLOBBER);
    }

    #[test]
    fn neg_07_cap_leak_and_diamond_arm() {
        let mut m1 = make_shared_state_diamond();
        m1.nodes[0].caps = vec!["DMA".to_string(), "Net".to_string()];
        rehash(&mut m1);
        assert_eq!(check_locked(&m1).unwrap_err().code, E_LINKSET_CAP_LEAK);

        let mut m2 = make_shared_state_diamond();
        m2.nodes[2].caps = vec![];
        rehash(&mut m2);
        assert_eq!(check_locked(&m2).unwrap_err().code, E_LINKSET_CAP_LEAK);
    }

    #[test]
    fn neg_08_tier_disallowed() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].tier = VerifyTier::T2PortableBytecode;
        rehash(&mut m);
        assert!(check_locked(&m).is_ok());
        assert_eq!(
            authorize_now(&m, &default_policy()).unwrap_err().code,
            E_LINKSET_TIER_DISALLOWED
        );
    }

    #[test]
    fn neg_09_revoked_cert() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].impl_id = "impl_0_revoked".to_string();
        rehash(&mut m);
        let mut p = default_policy();
        p.revoked_impls.push("impl_0_revoked".to_string());
        assert!(check_locked(&m).is_ok());
        assert_eq!(
            authorize_now(&m, &p).unwrap_err().code,
            E_LINKSET_REVOKED_CERT
        );
    }

    #[test]
    fn neg_10_isa_unsupported() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].isa_required = vec!["avx512".to_string()];
        rehash(&mut m);
        assert!(check_locked(&m).is_ok());
        assert_eq!(
            authorize_now(&m, &default_policy()).unwrap_err().code,
            E_LINKSET_ISA_UNSUPPORTED
        );
    }

    #[test]
    fn neg_11_rx_budget_exceeded() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].rx_pages = vec![10, 13];
        rehash(&mut m);
        assert_eq!(
            check_locked(&m).unwrap_err().code,
            E_LINKSET_RX_BUDGET_EXCEEDED
        );
    }

    #[test]
    fn neg_12_unreachable_node() {
        let mut m = make_shared_state_diamond();
        let mut orphan = m.nodes[0].clone();
        orphan.impl_id = "impl_9_orphan".to_string();
        m.nodes.push(orphan);
        rehash(&mut m);
        assert_eq!(
            check_locked(&m).unwrap_err().code,
            E_LINKSET_UNREACHABLE_NODE
        );
    }

    #[test]
    fn neg_13_unsorted_and_shuffled_inputs_rejected() {
        let mut m1 = make_shared_state_diamond();
        m1.nodes.swap(0, 1);
        rehash(&mut m1);
        assert_eq!(
            check_locked(&m1).unwrap_err().code,
            E_LINKSET_UNSORTED_NODES
        );

        let mut m2 = make_shared_state_diamond();
        m2.edges.swap(0, 1);
        rehash(&mut m2);
        assert_eq!(
            check_locked(&m2).unwrap_err().code,
            E_LINKSET_UNSORTED_EDGES
        );

        let mut m3 = make_shared_state_diamond();
        m3.nodes[3].callee_assumptions.swap(0, 1);
        rehash(&mut m3);
        assert_eq!(
            check_locked(&m3).unwrap_err().code,
            E_LINKSET_UNSORTED_SITES
        );
    }

    #[test]
    fn neg_14_cross_fabric_call() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].target_fabric = TargetFabric::Wasm32;
        rehash(&mut m);
        assert_eq!(
            check_locked(&m).unwrap_err().code,
            E_LINKSET_CROSS_FABRIC_CALL
        );
    }

    #[test]
    fn neg_14b_cross_fabric_site_declared_callee_rejected() {
        // P0 audit fix: caller is X86_64, callee is Wasm32, AND caller's site explicitly declares
        // `assumed.target_fabric = Wasm32` — MUST STILL FAIL CLOSED with E_LINKSET_CROSS_FABRIC_CALL!
        let mut m = make_shared_state_diamond();
        m.nodes[0].target_fabric = TargetFabric::Wasm32;
        m.nodes[1].callee_assumptions[0].target_fabric = TargetFabric::Wasm32;
        m.nodes[2].callee_assumptions[0].target_fabric = TargetFabric::Wasm32;
        rehash(&mut m);
        assert_eq!(
            check_locked(&m).unwrap_err().code,
            E_LINKSET_CROSS_FABRIC_CALL
        );
    }

    #[test]
    fn neg_15_banned_checker() {
        let mut m = make_shared_state_diamond();
        m.nodes[0].checker_id = "legacy-broken-checker-v0".to_string();
        rehash(&mut m);
        assert!(check_locked(&m).is_ok());
        assert_eq!(
            authorize_now(&m, &default_policy()).unwrap_err().code,
            E_LINKSET_BANNED_CHECKER
        );
    }

    #[test]
    fn r19_p0_1_in_process_rejects_forged_contract_abi_cert_clobbers_and_offline_virtio_leaf() {
        // 1. Genuine in-process linked receipt + verifier-derived identity succeeds.
        let code = LEAF_CODE_BYTES;
        let code_blake3 = blake3::hash(code).to_hex().to_string();
        let receipt = make_genuine_linked_pcc_receipt_with_callees(
            "fn_in_proc_auth",
            code,
            64,
            Some(32),
            vec![],
        );
        let witness =
            InProcessVerifiedWitness::from_linked_receipt(&receipt).expect("in-process witness");
        let derived = witness
            .derive_node_identity(true)
            .expect("verifier-derived node identity");
        assert_eq!(derived.target_fabric, TargetFabric::X86_64);
        assert_eq!(
            derived.clobbers,
            SYSV_X86_64_CALLER_SAVED_CLOBBERS
                .iter()
                .map(|r| (*r).to_string())
                .collect::<Vec<_>>()
        );

        let valid_binding = NodeReceiptBinding {
            impl_id: "impl_in_proc_auth".to_string(),
            contract_id: derived.contract_id.clone(),
            abi_id: derived.abi_id.clone(),
            target_fabric: derived.target_fabric,
            expected_artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: derived.impl_cert_blake3.clone(),
            isa_required: vec![],
            max_stack_bytes: 64,
            clobbers: derived.clobbers.clone(),
            step_grade: Some(32),
        };
        let ok_att = NodeReceiptAttestation::from_in_process_verified(
            witness.clone(),
            &valid_binding,
            true,
        )
        .expect("exact verifier-derived in-process binding must pass");
        assert_eq!(ok_att.contract_id(), derived.contract_id);
        assert_eq!(ok_att.abi_id(), derived.abi_id);
        assert_eq!(ok_att.impl_cert_blake3(), derived.impl_cert_blake3);
        assert_eq!(ok_att.clobbers(), derived.clobbers.as_slice());

        // 2. Forged contract_id -> REJECTED fail-closed with E_LINKSET_BINDING_MISMATCH!
        let mut forged_contract = valid_binding.clone();
        forged_contract.contract_id = "ctr_forged_arbitrary".to_string();
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(
                witness.clone(),
                &forged_contract,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_BINDING_MISMATCH
        );

        // 3. Forged abi_id -> REJECTED fail-closed with E_LINKSET_BINDING_MISMATCH!
        let mut forged_abi = valid_binding.clone();
        forged_abi.abi_id = "abi_forged_arbitrary".to_string();
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(witness.clone(), &forged_abi, true)
                .unwrap_err()
                .code,
            E_LINKSET_BINDING_MISMATCH
        );

        // 4. Forged impl_cert_blake3 -> REJECTED fail-closed with E_LINKSET_BINDING_MISMATCH!
        let mut forged_cert = valid_binding.clone();
        forged_cert.impl_cert_blake3 = blake3_domain("noble-impl-cert/v1", b"forged-cert");
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(witness.clone(), &forged_cert, true)
                .unwrap_err()
                .code,
            E_LINKSET_BINDING_MISMATCH
        );

        // 5. Forged/narrowed clobbers -> REJECTED fail-closed with E_LINKSET_BINDING_MISMATCH!
        let mut forged_clobbers = valid_binding.clone();
        forged_clobbers.clobbers = vec!["r10".to_string()];
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(
                witness.clone(),
                &forged_clobbers,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_BINDING_MISMATCH
        );

        // 6. Wrong target_fabric -> REJECTED fail-closed with E_LINKSET_TARGET_FABRIC_MISMATCH!
        let mut forged_fabric = valid_binding;
        forged_fabric.target_fabric = TargetFabric::Aarch64;
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(witness, &forged_fabric, true)
                .unwrap_err()
                .code,
            E_LINKSET_TARGET_FABRIC_MISMATCH
        );

        // 7. R24 P1 #2: Both VirtIO leaves now pin exact canonical proved bytes in `pcc_leaf.rs`
        //    (119 B `virtio_rx_consume_validate`, 84 B `virtio_rx_recycle_avail`)!
        //    Forged same-length NOP VirtIO leaf receipts MUST fail closed with
        //    `E_LINKSET_LEAF_NONCANONICAL_BYTES`, while exact canonical VirtIO leaf receipts pass!
        for virtio_leaf in [
            LeafKernel::VirtioRxConsumeValidate,
            LeafKernel::VirtioRxRecycleAvail,
        ] {
            let fake_virtio_bytes = vec![0x90u8; virtio_leaf.expected_len()];
            let virtio_receipt = make_canonical_leaf_receipt(virtio_leaf, &fake_virtio_bytes);
            let virtio_json = serde_json::to_string(&virtio_receipt).expect("virtio leaf json");
            let virtio_binding = NodeReceiptBinding {
                impl_id: format!("impl_{}", virtio_leaf.canonical_name()),
                contract_id: "ctr_virtio".to_string(),
                abi_id: "abi_virtio".to_string(),
                target_fabric: TargetFabric::X86_64,
                expected_artifact_blake3: blake3::hash(&fake_virtio_bytes).to_hex().to_string(),
                impl_cert_blake3: blake3_domain("noble-impl-cert/v1", b"virtio-leaf"),
                isa_required: vec![],
                max_stack_bytes: virtio_leaf.static_stack_bound_bytes(),
                clobbers: SYSV_X86_64_CALLER_SAVED_CLOBBERS
                    .iter()
                    .map(|r| (*r).to_string())
                    .collect(),
                step_grade: None,
            };
            assert_eq!(
                verify_offline_receipt_json(&virtio_json, &virtio_binding, true)
                    .unwrap_err()
                    .code,
                E_LINKSET_LEAF_NONCANONICAL_BYTES
            );

            // Also reject on consumer-trusted external commitment path!
            let mut virtio_node = make_shared_state_diamond().nodes[0].clone();
            virtio_node.impl_id = virtio_binding.impl_id.clone();
            virtio_node.artifact_blake3 = Some(virtio_binding.expected_artifact_blake3.clone());
            virtio_node.max_stack_bytes = virtio_leaf.static_stack_bound_bytes();
            virtio_node.live_stack_bytes = 0;
            virtio_node.step_grade = None;
            virtio_node.isa_required = vec![];
            virtio_node.rx_bytes = fake_virtio_bytes.len() as u64;
            let virtio_bundle = make_bundle_from_receipt_json(
                &virtio_node,
                &fake_virtio_bytes,
                PCC_LEAF_RECEIPT_SCHEMA,
                serde_json::to_value(&virtio_receipt).expect("virtio value"),
            );
            assert_eq!(
                NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
                    &virtio_bundle,
                    &virtio_bundle.receipt_envelope_blake3,
                    &trusted_commitment_for_bundle(&virtio_bundle),
                    true,
                )
                .unwrap_err()
                .code,
                E_LINKSET_LEAF_NONCANONICAL_BYTES
            );

            // Authentic canonical VirtIO bytes pass offline verification cleanly!
            let real_virtio_bytes = hex_to_bytes(canonical_leaf_text_hex(virtio_leaf))
                .expect("canonical virtio bytes");
            assert_eq!(real_virtio_bytes.len(), virtio_leaf.expected_len());
            let real_virtio_receipt =
                make_canonical_leaf_receipt(virtio_leaf, &real_virtio_bytes);
            let real_virtio_json =
                serde_json::to_string(&real_virtio_receipt).expect("real virtio json");
            let mut real_virtio_binding = virtio_binding.clone();
            real_virtio_binding.expected_artifact_blake3 =
                blake3::hash(&real_virtio_bytes).to_hex().to_string();
            verify_offline_receipt_json(&real_virtio_json, &real_virtio_binding, true)
                .expect("canonical VirtIO leaf receipt must verify cleanly");
        }
    }

    #[test]
    fn r19_p1_1_linked_caller_with_callee_separates_caller_steps_from_whole_call_step_bound() {
        let base_m = make_shared_state_diamond();
        let mut node = base_m.nodes[0].clone();
        node.callee_assumptions = vec![];
        node.max_stack_bytes = 64;
        node.live_stack_bytes = 16;
        node.step_grade = Some(42);
        node.isa_required = vec![];
        node.rx_bytes = LEAF_CODE_BYTES.len() as u64;

        let fnv_code = hex_to_bytes(FNV1A_TEXT_HEX).expect("canonical 47-byte fnv1a_hash_u8");
        let fnv_b3 = blake3::hash(&fnv_code).to_hex().to_string();
        let (caller_with_fnv_code, caller_with_fnv_offs) =
            assemble_linked_image_bytes(LEAF_CODE_BYTES, &[&fnv_code]);
        node.artifact_blake3 = Some(blake3::hash(&caller_with_fnv_code).to_hex().to_string());
        node.rx_bytes = caller_with_fnv_code.len() as u64;
        let fnv_callee = crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "fnv1a_hash_u8".to_string(),
            depth: 1,
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::Fnv1aHashU8)
                .expect("canonical fnv1a_hash_u8 ssa"),
            raw_text_blake3: fnv_b3.clone(),
            text_blake3: hash_pcc_text_bytes(&fnv_code),
            target_offset: caller_with_fnv_offs[0],
            byte_len: fnv_code.len(),
            arity: 2,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_max_stack_bytes: None,
            body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                start_offset: 0,
                end_offset: fnv_code.len() as u64,
            }],
        };
        assert_realizable_linked_image_geometry(
            &caller_with_fnv_code,
            std::slice::from_ref(&fnv_callee),
        );
        let linked_with_callee = make_genuine_linked_pcc_receipt_with_callees(
            &node.impl_id,
            &caller_with_fnv_code,
            64,
            Some(42),
            vec![fnv_callee],
        );
        assert!(linked_with_callee.inclusive_resource_verified);
        assert_eq!(linked_with_callee.static_step_bound, Some(42));
        assert_eq!(linked_with_callee.callees.len(), 1);

        let bundle = make_bundle_from_receipt_json(
            &node,
            &caller_with_fnv_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&linked_with_callee).expect("serialize linked receipt"),
        );
        let att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &bundle,
            &bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&bundle),
            true,
        )
        .expect("bundle authenticates with caller-only step bound separated");
        assert_eq!(
            att.proved_step_bound(),
            None,
            "linked caller with >=1 callee MUST NOT promote caller-only steps to unconditional whole-call proved_step_bound"
        );
        assert_eq!(att.proved_caller_step_bound(), Some(42));
        assert_eq!(att.embedded_callees().len(), 1);

        // Attempting to admit a manifest node claiming unconditional step_grade=Some(42) MUST fail closed!
        let mut m_with_step = base_m.clone();
        m_with_step.root_idx = 0;
        m_with_step.nodes = vec![node.clone()];
        m_with_step.edges = vec![];
        rehash(&mut m_with_step);
        let policy = default_policy();
        assert_eq!(
            authorize_now_with_receipts(&m_with_step, &policy, std::slice::from_ref(&att), true)
                .unwrap_err()
                .code,
            E_LINKSET_UNPROVED_RESOURCE_BOUND
        );

        // R21 P0-1 NEGATIVE COUNTEREXAMPLE: Removing step_grade on a 0-edge manifest while the
        // receipt embeds 1 callee (`fnv1a_hash_u8`) MUST fail closed with
        // `E_LINKSET_UNDECLARED_EMBEDDED_CALLEE`!
        let mut node_no_step = node.clone();
        node_no_step.step_grade = None;
        let mut m_no_step = base_m.clone();
        m_no_step.root_idx = 0;
        m_no_step.nodes = vec![node_no_step.clone()];
        m_no_step.edges = vec![];
        rehash(&mut m_no_step);
        assert_eq!(
            authorize_now_with_receipts(&m_no_step, &policy, std::slice::from_ref(&att), true)
                .unwrap_err()
                .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // Declaring the matching outgoing edge to attested canonical `fnv1a_hash_u8` leaf with
        // `step_grade = None` on the caller admits cleanly!
        let mut fnv_node = node_no_step.clone();
        fnv_node.impl_id = "impl_0_fnv1a_leaf".to_string();
        fnv_node.contract_id = "ctr_fnv1a_leaf".to_string();
        fnv_node.abi_id = "abi_fnv1a_leaf".to_string();
        fnv_node.artifact_blake3 = Some(fnv_b3);
        fnv_node.max_stack_bytes = LeafKernel::Fnv1aHashU8.static_stack_bound_bytes();
        fnv_node.live_stack_bytes = 0;
        fnv_node.rx_pages = vec![10];
        fnv_node.rx_bytes = fnv_code.len() as u64;
        fnv_node.rank = 0;
        fnv_node.callee_assumptions = vec![];

        let mut caller_no_step = node_no_step;
        caller_no_step.impl_id = "impl_1_caller_no_step".to_string();
        caller_no_step.rx_pages = vec![11];
        caller_no_step.rank = 1;
        caller_no_step.callee_assumptions = vec![CallSiteAssumption {
            site_id: 0,
            expected_contract_id: fnv_node.contract_id.clone(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: fnv_node.max_stack_bytes,
            allowed_clobbers: fnv_node.clobbers.clone(),
            step_grade: None,
            caps: fnv_node.caps.clone(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: 16,
            call_overhead: 8,
        }];
        let caller_bundle = make_bundle_from_receipt_json(
            &caller_no_step,
            &caller_with_fnv_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&linked_with_callee).expect("serialize linked receipt"),
        );
        let caller_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &caller_bundle,
            &caller_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&caller_bundle),
            true,
        )
        .expect("caller attestation verifies");
        let fnv_leaf_receipt = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &fnv_code);
        let fnv_bundle = make_bundle_from_receipt_json(
            &fnv_node,
            &fnv_code,
            PCC_LEAF_RECEIPT_SCHEMA,
            serde_json::to_value(&fnv_leaf_receipt).expect("serialize fnv leaf"),
        );
        let fnv_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &fnv_bundle,
            &fnv_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&fnv_bundle),
            true,
        )
        .expect("fnv1a leaf attestation verifies");
        let mut m_linked_no_step = base_m.clone();
        m_linked_no_step.root_idx = 1;
        m_linked_no_step.nodes = vec![fnv_node, caller_no_step];
        m_linked_no_step.edges = vec![LinkEdge {
            caller_idx: 1,
            site_id: 0,
            callee_idx: 0,
            state_token: None,
            subsumption_blake3: None,
        }];
        rehash(&mut m_linked_no_step);
        let ok_no_step =
            authorize_now_with_receipts(&m_linked_no_step, &policy, &[fnv_att, caller_att], true)
                .expect("caller with step_grade=None and matching declared callee edge admits");
        assert!(ok_no_step.admitted);

        // Conversely, a zero-callee linked receipt DOES prove whole-call step bound == 42!
        let mut node_zero = node;
        node_zero.artifact_blake3 = Some(blake3::hash(LEAF_CODE_BYTES).to_hex().to_string());
        node_zero.rx_bytes = LEAF_CODE_BYTES.len() as u64;
        let linked_zero_callees = make_genuine_linked_pcc_receipt_with_callees(
            &node_zero.impl_id,
            LEAF_CODE_BYTES,
            64,
            Some(42),
            vec![],
        );
        let bundle_zero = make_bundle_from_receipt_json(
            &node_zero,
            LEAF_CODE_BYTES,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&linked_zero_callees).expect("serialize zero-callee receipt"),
        );
        let att_zero = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &bundle_zero,
            &bundle_zero.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&bundle_zero),
            true,
        )
        .expect("zero-callee linked receipt verifies");
        assert_eq!(att_zero.proved_step_bound(), Some(42));
        assert_eq!(att_zero.proved_caller_step_bound(), Some(42));
        m_with_step.nodes = vec![node_zero];
        rehash(&mut m_with_step);
        let ok_zero = authorize_now_with_receipts(&m_with_step, &policy, &[att_zero], true)
            .expect("zero-callee linked caller admits unconditional step_grade=Some(42)");
        assert!(ok_zero.admitted);
    }

    #[test]
    fn r19_p1_2_transitive_isa_store_world_non_builtin_envelope_union_and_linked_orthogonal_features()
    {
        let base_m = make_shared_state_diamond();

        // (a) Non-builtin `ssa:...` StoreWorld child (`builtin_kind: None`, opaque custom name)
        //     carrying `["avx512bw", "popcnt"]` MUST propagate into `proved_isa_required` and be
        //     enforced by linkset admission!
        let child_code = LEAF_CODE_BYTES;
        let child_raw_b3 = blake3::hash(child_code).to_hex().to_string();
        let (sw_code_vec, sw_offs) = assemble_linked_image_bytes(ROOT_CODE_BYTES, &[child_code]);
        let sw_code = sw_code_vec.as_slice();
        let sw_raw_b3 = blake3::hash(sw_code).to_hex().to_string();
        let sw_receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            program: "ssa:custom_router".to_string(),
            fn_name: "custom_router".to_string(),
            ssa_blake3: Some(blake3_domain("noble-test-sw-ssa/v1", b"custom_router")),
            stmt_blake3: blake3_domain("noble-test-sw-stmt/v1", sw_code),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: blake3_domain("noble-test-sw-elf/v1", b"custom_router.so"),
            extraction_mode: Some(crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol),
            caller_len: sw_offs[0],
            linked_text_len: sw_code.len(),
            frame_bytes: 48,
            static_stack_bound_bytes: 64,
            linked_text_blake3: hash_pcc_text_bytes(sw_code),
            raw_linked_text_blake3: sw_raw_b3.clone(),
            verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(sw_code),
            vaddr_start: 0x20_8000,
            vaddr_end: 0x20_8000 + sw_code.len() as u64,
            callees: vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "ssa_child_opaque_helper".to_string(),
                builtin_kind: None,
                ssa_blake3: blake3_domain("noble-test-ssa/v1", b"impl_0_ssa_child_opaque_helper"),
                raw_text_blake3: child_raw_b3.clone(),
                text_blake3: hash_pcc_text_bytes(child_code),
                target_offset: sw_offs[0],
                byte_len: child_code.len(),
                arity: 2,
                static_stack_bytes: 16,
                isa_required: vec!["avx512bw".to_string(), "popcnt".to_string()],
                body_subranges: vec![crate::pcc_store_world::CodeBodySubrange {
                    start_offset: 0,
                    end_offset: child_code.len() as u64,
                }],
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "ssa_child_opaque_helper".to_string(),
                callee_code_blake3: child_raw_b3.clone(),
                callee_ssa_blake3: blake3_domain(
                    "noble-test-ssa/v1",
                    b"impl_0_ssa_child_opaque_helper",
                ),
                callee_contract_blake3: None,
            }],
            transitive_isa_required: vec!["avx512bw".to_string(), "popcnt".to_string()],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 100,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 20,
                    nanoda_declarations_checked: 64,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 10,
                    exported_bytes: 2048,
                    export_blake3: blake3_domain("noble-test-sw-exp/v1", sw_code),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 120,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: vec![],
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let sw_val = serde_json::to_value(&sw_receipt).expect("sw value");

        let mut sw_node = base_m.nodes[0].clone();
        sw_node.impl_id = "impl_sw_custom_router".to_string();
        sw_node.artifact_blake3 = Some(sw_raw_b3);
        sw_node.callee_assumptions = vec![];
        sw_node.step_grade = None;
        sw_node.max_stack_bytes = 64;
        sw_node.live_stack_bytes = 16;
        sw_node.rx_bytes = sw_code.len() as u64;
        // Missing `popcnt` in bundle -> rejected!
        sw_node.isa_required = vec!["avx512bw".to_string()];
        let sw_bundle_missing_popcnt = make_bundle_from_receipt_json(
            &sw_node,
            sw_code,
            PCC_STORE_WORLD_RECEIPT_SCHEMA,
            sw_val.clone(),
        );
        assert_eq!(
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(
                &sw_bundle_missing_popcnt,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // Full ISA in bundle (including OS XCR0 for avx512bw), plus (b) extra committed `"bmi2"`
        // on the authenticated envelope -> `"bmi2"` MUST NOT be silently dropped!
        sw_node.isa_required = vec![
            "avx512bw".to_string(),
            "bmi2".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let sw_bundle_full = make_bundle_from_receipt_json(
            &sw_node,
            sw_code,
            PCC_STORE_WORLD_RECEIPT_SCHEMA,
            sw_val,
        );
        let sw_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &sw_bundle_full,
            &sw_bundle_full.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&sw_bundle_full),
            true,
        )
        .expect("StoreWorld bundle with full ISA + XCR0 + committed bmi2 authenticates");
        assert!(sw_att.proved_isa_required().contains("avx512bw"));
        assert!(sw_att.proved_isa_required().contains("popcnt"));
        assert!(sw_att.proved_isa_required().contains("xcr0_ymm"));
        assert!(sw_att.proved_isa_required().contains("xcr0_zmm"));
        assert!(sw_att.proved_isa_required().contains("xcr0_opmask"));
        assert!(
            sw_att.proved_isa_required().contains("bmi2"),
            "envelope-committed extra ISA feature `bmi2` MUST NOT be dropped"
        );

        // Manifest node omitting `"bmi2"` -> REJECTED!
        let mut sw_node_no_bmi2 = sw_node.clone();
        sw_node_no_bmi2.isa_required = vec![
            "avx512bw".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let mut m_no_bmi2 = base_m.clone();
        m_no_bmi2.root_idx = 0;
        m_no_bmi2.nodes = vec![sw_node_no_bmi2];
        m_no_bmi2.edges = vec![];
        rehash(&mut m_no_bmi2);
        assert_eq!(
            check_locked_with_receipts(&m_no_bmi2, std::slice::from_ref(&sw_att), true)
                .unwrap_err()
                .code,
            E_LINKSET_ISA_UNPROVED_OR_MISMATCH
        );

        // R21 P0-1: 0-edge manifest paired with 1-callee StoreWorld receipt -> REJECTED!
        let mut m_sw_no_edge = base_m.clone();
        m_sw_no_edge.root_idx = 0;
        m_sw_no_edge.nodes = vec![sw_node.clone()];
        m_sw_no_edge.edges = vec![];
        rehash(&mut m_sw_no_edge);
        assert_eq!(
            check_locked_with_receipts(&m_sw_no_edge, std::slice::from_ref(&sw_att), true)
                .unwrap_err()
                .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // Build matching 2-node manifest (`sw_node` -> `child_node`) so bidirectional depgraph
        // closure holds, then verify policy `isa_profile` omitting `"bmi2"` is REJECTED and
        // complete policy ADMITS cleanly!
        let mut child_node = sw_node.clone();
        child_node.impl_id = "impl_0_ssa_child_opaque_helper".to_string();
        child_node.contract_id = "ctr_ssa_child_opaque_helper".to_string();
        child_node.abi_id = "abi_ssa_child_opaque_helper".to_string();
        child_node.artifact_blake3 = Some(child_raw_b3);
        child_node.max_stack_bytes = 16;
        child_node.live_stack_bytes = 0;
        child_node.rx_pages = vec![10];
        child_node.rx_bytes = child_code.len() as u64;
        child_node.rank = 0;
        child_node.callee_assumptions = vec![];
        child_node.isa_required = vec![
            "avx512bw".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let child_bundle = make_verified_bundle_for_node(&child_node, child_code);
        let child_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &child_bundle,
            &child_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&child_bundle),
            true,
        )
        .expect("child attestation verifies");

        sw_node.rx_pages = vec![11];
        sw_node.rank = 1;
        sw_node.callee_assumptions = vec![CallSiteAssumption {
            site_id: 0,
            expected_contract_id: child_node.contract_id.clone(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: 16,
            allowed_clobbers: child_node.clobbers.clone(),
            step_grade: None,
            caps: child_node.caps.clone(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: 16,
            call_overhead: 8,
        }];
        let mut m_full = base_m.clone();
        m_full.root_idx = 1;
        m_full.nodes = vec![child_node, sw_node];
        m_full.edges = vec![LinkEdge {
            caller_idx: 1,
            site_id: 0,
            callee_idx: 0,
            state_token: None,
            subsumption_blake3: None,
        }];
        rehash(&mut m_full);
        let mut pol_no_bmi2 = default_policy();
        pol_no_bmi2.isa_profile = vec![
            "avx512bw".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        assert_eq!(
            authorize_now_with_receipts(
                &m_full,
                &pol_no_bmi2,
                &[child_att.clone(), sw_att.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_ISA_UNSUPPORTED
        );

        // Policy with all features (`avx512bw`, `bmi2`, `popcnt`, `xcr0_*`) -> PASSES!
        let mut pol_all = pol_no_bmi2;
        pol_all.isa_profile.push("bmi2".to_string());
        let ok_sw = authorize_now_with_receipts(&m_full, &pol_all, &[child_att, sw_att], true)
            .expect("StoreWorld node with full non-builtin + envelope ISA admits");
        assert!(ok_sw.admitted);

        // (c) Scalar linked callee set union preserves orthogonal features (`avx2`, `popcnt`, `bmi2`,
        //     `bmi1`, `avx512bw`, `avx512f`, `xcr0_ymm`, `xcr0_zmm`, `xcr0_opmask`) instead of
        //     collapsing via `.max()`!
        let k1_avx2_code = hex_to_bytes(noble_ssa::nssa_call_ir::K1_AVX2_LUT_TEXT_HEX)
            .expect("canonical k1_avx2_lut hex");
        let resp_code = hex_to_bytes(RESP_INDEX_LF_TEXT_HEX).expect("canonical resp_index hex");
        let (orth_code, orth_offs) =
            assemble_linked_image_bytes(LEAF_CODE_BYTES, &[&k1_avx2_code, &resp_code]);
        let k1_callee = crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "k1_avx2_lut".to_string(),
            depth: 1,
            ssa_blake3: noble_ssa::pcc_ssa::hash_pcc_ssa_source(
                noble_ssa::nssa_call_ir::K1_AVX2_LUT_CANONICAL_SSA,
            ),
            raw_text_blake3: blake3::hash(&k1_avx2_code).to_hex().to_string(),
            text_blake3: hash_pcc_text_bytes(&k1_avx2_code),
            target_offset: orth_offs[0],
            byte_len: k1_avx2_code.len(),
            arity: 3,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: IsaRequirement::Avx2YmmXcr0,
            contract_max_stack_bytes: None,
            body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                start_offset: 0,
                end_offset: k1_avx2_code.len() as u64,
            }],
        };
        let resp_callee = crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx: 1,
            name: "resp_index_lf_avx512".to_string(),
            depth: 1,
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::RespIndexLfAvx512)
                .expect("canonical resp_index ssa"),
            raw_text_blake3: blake3::hash(&resp_code).to_hex().to_string(),
            text_blake3: hash_pcc_text_bytes(&resp_code),
            target_offset: orth_offs[1],
            byte_len: resp_code.len(),
            arity: 4,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: IsaRequirement::Avx512BwZmmXcr0,
            contract_max_stack_bytes: None,
            body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                start_offset: 0,
                end_offset: resp_code.len() as u64,
            }],
        };
        assert_realizable_linked_image_geometry(
            &orth_code,
            &[k1_callee.clone(), resp_callee.clone()],
        );
        let mut linked_orth = make_genuine_linked_pcc_receipt_with_callees(
            "impl_orth_linked",
            &orth_code,
            64,
            None,
            vec![k1_callee, resp_callee],
        );
        linked_orth.transitive_isa_required = vec![
            "avx2".to_string(),
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "bmi1".to_string(),
            "bmi2".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let mut orth_node = base_m.nodes[0].clone();
        orth_node.impl_id = "impl_orth_linked".to_string();
        orth_node.artifact_blake3 = Some(blake3::hash(&orth_code).to_hex().to_string());
        orth_node.rx_bytes = orth_code.len() as u64;
        orth_node.callee_assumptions = vec![];
        orth_node.step_grade = None;
        orth_node.isa_required = vec![
            "avx2".to_string(),
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "bmi1".to_string(),
            "bmi2".to_string(),
            "popcnt".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let orth_bundle = make_bundle_from_receipt_json(
            &orth_node,
            &orth_code,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&linked_orth).expect("orth json"),
        );
        let orth_off =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&orth_bundle, true)
                .expect("orthogonal linked ISA bundle verifies");
        assert_eq!(orth_off.embedded_callees().len(), 2);
        for feat in [
            "avx2",
            "popcnt",
            "bmi1",
            "bmi2",
            "avx512bw",
            "avx512f",
            "xcr0_ymm",
            "xcr0_zmm",
            "xcr0_opmask",
        ] {
            assert!(
                orth_off.proved_isa_required().contains(feat),
                "missing orthogonal ISA feature `{feat}`"
            );
        }
    }

    #[test]
    fn r19_p1_3_single_node_manifest_target_fabric_mismatch_rejected_fail_closed() {
        let base_m = make_shared_state_diamond();
        let mut x86_node = base_m.nodes[0].clone();
        x86_node.callee_assumptions = vec![];
        x86_node.target_fabric = TargetFabric::X86_64;
        x86_node.rx_bytes = LEAF_CODE_BYTES.len() as u64;

        let x86_bundle = make_verified_bundle_for_node(&x86_node, LEAF_CODE_BYTES);
        let x86_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &x86_bundle,
            &x86_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&x86_bundle),
            true,
        )
        .expect("x86_64 attestation verifies");
        assert_eq!(x86_att.target_fabric(), TargetFabric::X86_64);

        let x86_off =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&x86_bundle, true)
                .expect("x86_64 offline bundle verifies");
        assert_eq!(x86_off.target_fabric(), TargetFabric::X86_64);

        // Single-node ZERO-edge manifests declaring Aarch64, Riscv64, or Wasm32 MUST ALL be
        // rejected fail-closed with E_LINKSET_TARGET_FABRIC_MISMATCH!
        for bad_fabric in [
            TargetFabric::Aarch64,
            TargetFabric::Riscv64,
            TargetFabric::Wasm32,
        ] {
            let mut wrong_node = x86_node.clone();
            wrong_node.target_fabric = bad_fabric;
            let mut m_wrong = base_m.clone();
            m_wrong.root_idx = 0;
            m_wrong.nodes = vec![wrong_node.clone()];
            m_wrong.edges = vec![];
            rehash(&mut m_wrong);

            assert_eq!(
                check_locked_with_receipts(&m_wrong, std::slice::from_ref(&x86_att), true)
                    .unwrap_err()
                    .code,
                E_LINKSET_TARGET_FABRIC_MISMATCH
            );
            assert_eq!(
                check_locked_with_offline_bundles(&m_wrong, std::slice::from_ref(&x86_off), true)
                    .unwrap_err()
                    .code,
                E_LINKSET_TARGET_FABRIC_MISMATCH
            );

            // Also verify a bundle claiming a non-x86_64 target_fabric around an x86_64 receipt
            // is rejected fail-closed with E_LINKSET_TARGET_FABRIC_MISMATCH!
            let bad_bundle = make_verified_bundle_for_node(&wrong_node, LEAF_CODE_BYTES);
            assert_ne!(
                bad_bundle.receipt_envelope_blake3,
                x86_bundle.receipt_envelope_blake3,
                "receipt_envelope_blake3 MUST commit to target_fabric"
            );
            assert_eq!(
                OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&bad_bundle, true)
                    .unwrap_err()
                    .code,
                E_LINKSET_TARGET_FABRIC_MISMATCH
            );
        }
    }

    #[test]
    fn r19_p1_4_root_stack_and_rx_budgets_enforced_against_verified_attestations() {
        let base_m = make_shared_state_diamond();
        let policy = default_policy();

        // Build a 490-byte x86_64 artifact with 120 B proved stack bound.
        let code_490 = vec![0x90u8; 490];
        let code_490_b3 = blake3::hash(&code_490).to_hex().to_string();

        let mut root_node = base_m.nodes[0].clone();
        root_node.impl_id = "impl_root_490b_120s".to_string();
        root_node.artifact_blake3 = Some(code_490_b3);
        root_node.callee_assumptions = vec![];
        root_node.max_stack_bytes = 120;
        root_node.live_stack_bytes = 0; // Deliberately 0 to test proved stack enforcement!
        root_node.step_grade = None;
        root_node.rx_pages = vec![];
        root_node.rx_bytes = 490;

        let bundle = make_verified_bundle_for_node(&root_node, &code_490);
        let att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &bundle,
            &bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&bundle),
            true,
        )
        .expect("490 B / 120 B stack attestation verifies");
        assert_eq!(att.verified_artifact_bytes(), 490);
        assert_eq!(att.proved_stack_bound(), Some(120));

        // (a) Single-node root with 120 B proved stack & live_stack_bytes=0 MUST fail closed
        //     against root_max_stack_bytes=64 with E_LINKSET_ROOT_STACK_EXCEEDED!
        let mut m_tight_stack = base_m.clone();
        m_tight_stack.root_idx = 0;
        m_tight_stack.nodes = vec![root_node.clone()];
        m_tight_stack.edges = vec![];
        m_tight_stack.rx_page_budget = 1;
        m_tight_stack.rx_byte_budget = Some(490);
        m_tight_stack.root_max_stack_bytes = Some(64);
        rehash(&mut m_tight_stack);
        assert_eq!(
            authorize_now_with_receipts(&m_tight_stack, &policy, std::slice::from_ref(&att), true)
                .unwrap_err()
                .code,
            E_LINKSET_ROOT_STACK_EXCEEDED
        );

        // (b1) Single-node root with 490 verified text bytes MUST fail closed if node.rx_bytes < 490
        //      (e.g. rx_bytes: 0 or 489) with E_LINKSET_RX_BUDGET_BELOW_VERIFIED_BYTES!
        for low_rx in [0u64, 489u64] {
            let mut m_low_rx = m_tight_stack.clone();
            m_low_rx.root_max_stack_bytes = Some(120);
            m_low_rx.nodes[0].rx_bytes = low_rx;
            rehash(&mut m_low_rx);
            assert_eq!(
                authorize_now_with_receipts(&m_low_rx, &policy, std::slice::from_ref(&att), true)
                    .unwrap_err()
                    .code,
                E_LINKSET_RX_BUDGET_BELOW_VERIFIED_BYTES
            );
        }

        // (b2) Single-node root with 490 verified text bytes MUST fail closed if rx_byte_budget < 490
        //      or rx_page_budget == 0 with E_LINKSET_RX_BUDGET_EXCEEDED!
        let mut m_tight_rx_bytes = m_tight_stack.clone();
        m_tight_rx_bytes.root_max_stack_bytes = Some(120);
        m_tight_rx_bytes.rx_byte_budget = Some(489);
        rehash(&mut m_tight_rx_bytes);
        assert_eq!(
            authorize_now_with_receipts(
                &m_tight_rx_bytes,
                &policy,
                std::slice::from_ref(&att),
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_RX_BUDGET_EXCEEDED
        );

        let mut m_zero_rx_pages = m_tight_stack.clone();
        m_zero_rx_pages.root_max_stack_bytes = Some(120);
        m_zero_rx_pages.rx_page_budget = 0;
        rehash(&mut m_zero_rx_pages);
        assert_eq!(
            authorize_now_with_receipts(
                &m_zero_rx_pages,
                &policy,
                std::slice::from_ref(&att),
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_RX_BUDGET_EXCEEDED
        );

        // (c) With honest root_max_stack_bytes=120, rx_bytes=490, rx_byte_budget=490,
        //     rx_page_budget=1 -> PASSES and reports exact verified bounds!
        let mut m_ok = m_tight_stack;
        m_ok.root_max_stack_bytes = Some(120);
        rehash(&mut m_ok);
        let admitted = authorize_now_with_receipts(&m_ok, &policy, &[att], true)
            .expect("honest root stack (120 B) and RX budget (490 B) must admit");
        assert!(admitted.admitted);
        assert_eq!(admitted.locked.root_peak_stack_bytes, 120);
        assert_eq!(admitted.locked.total_rx_bytes, 490);
        assert_eq!(admitted.locked.distinct_rx_pages, 1);
    }

    #[test]
    fn r20_p0_1_live_edge_always_enforces_attested_contract_id_even_with_matching_expected_spec_id()
    {
        let mut base = make_shared_state_diamond();
        let shared_spec = "spec_unauthenticated_bypass_attempt".to_string();
        for node in &mut base.nodes {
            node.spec_id = Some(shared_spec.clone());
        }
        let policy = default_policy();
        let atts = verify_diamond_attestations(&base);

        // 1. Edge with matching `expected_spec_id` but MISMATCHED `expected_contract_id`:
        //    structural `check_locked` permits spec-only subsumption, while live receipt-backed
        //    admission MUST reject fail-closed with `E_LINKSET_EDGE_CONTRACT_UNATTESTED`!
        let mut m_mismatch = base.clone();
        m_mismatch.nodes[1].callee_assumptions[0].expected_spec_id = Some(shared_spec.clone());
        m_mismatch.nodes[1].callee_assumptions[0].expected_contract_id =
            "ctr_totally_different_contract".to_string();
        rehash(&mut m_mismatch);

        assert!(
            check_locked(&m_mismatch).is_ok(),
            "structural check_locked remains compatible with D2 spec-based structural checks"
        );
        assert_eq!(
            check_locked_with_receipts(&m_mismatch, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_EDGE_CONTRACT_UNATTESTED
        );
        assert_eq!(
            authorize_now_with_receipts(&m_mismatch, &policy, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_EDGE_CONTRACT_UNATTESTED
        );

        // 2. Edge with matching `expected_spec_id` but EMPTY `expected_contract_id`:
        //    MUST reject fail-closed with `E_LINKSET_EDGE_CONTRACT_UNATTESTED`!
        let mut m_empty = base.clone();
        m_empty.nodes[1].callee_assumptions[0].expected_spec_id = Some(shared_spec.clone());
        m_empty.nodes[1].callee_assumptions[0].expected_contract_id = String::new();
        rehash(&mut m_empty);
        assert_eq!(
            authorize_now_with_receipts(&m_empty, &policy, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_EDGE_CONTRACT_UNATTESTED
        );

        // 3. Edge with matching `expected_contract_id` but MISMATCHED `expected_spec_id`:
        //    `expected_spec_id` is enforced strictly as an ADDITIONAL check -> REJECTED!
        let mut m_bad_spec = base.clone();
        m_bad_spec.nodes[1].callee_assumptions[0].expected_spec_id =
            Some("spec_wrong_additional_check".to_string());
        rehash(&mut m_bad_spec);
        assert_eq!(
            authorize_now_with_receipts(&m_bad_spec, &policy, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_CONTRACT_MISMATCH
        );

        // 4. Edge where BOTH `expected_spec_id` AND `expected_contract_id` match attested callee:
        //    PASSES live receipt-backed admission!
        let mut m_both = base;
        m_both.nodes[1].callee_assumptions[0].expected_spec_id = Some(shared_spec);
        rehash(&mut m_both);
        let ok = authorize_now_with_receipts(&m_both, &policy, &atts, true)
            .expect("matching attested contract_id AND expected_spec_id must admit");
        assert!(ok.admitted);
    }

    #[test]
    fn r20_p1_1_revocation_by_verifier_derived_digest_survives_impl_id_rename() {
        let code = LEAF_CODE_BYTES;
        let code_blake3 = blake3::hash(code).to_hex().to_string();
        let receipt = make_genuine_linked_pcc_receipt_with_callees(
            "fn_revocable_kernel",
            code,
            64,
            Some(32),
            vec![],
        );
        let witness =
            InProcessVerifiedWitness::from_linked_receipt(&receipt).expect("in-process witness");
        let derived = witness
            .derive_node_identity(true)
            .expect("verifier-derived identity");

        let make_att_and_manifest = |label: &str| {
            let binding = NodeReceiptBinding {
                impl_id: label.to_string(),
                contract_id: derived.contract_id.clone(),
                abi_id: derived.abi_id.clone(),
                target_fabric: derived.target_fabric,
                expected_artifact_blake3: code_blake3.clone(),
                impl_cert_blake3: derived.impl_cert_blake3.clone(),
                isa_required: derived.isa_required.clone(),
                max_stack_bytes: 64,
                clobbers: derived.clobbers.clone(),
                step_grade: Some(32),
            };
            let att = NodeReceiptAttestation::from_in_process_verified(
                witness.clone(),
                &binding,
                true,
            )
            .expect("in-process attestation");

            let mut m = make_shared_state_diamond();
            let mut node = m.nodes[0].clone();
            node.impl_id = label.to_string();
            node.contract_id = derived.contract_id.clone();
            node.abi_id = derived.abi_id.clone();
            // Deliberately omit `node.artifact_blake3` in manifest so revocation MUST catch the
            // attested receipt core even when the manifest omits artifact_blake3 and renames impl_id!
            node.artifact_blake3 = None;
            node.isa_required = derived.isa_required.clone();
            node.clobbers = derived.clobbers.clone();
            node.max_stack_bytes = 64;
            node.live_stack_bytes = 32;
            node.step_grade = Some(32);
            node.rx_bytes = code.len() as u64;
            node.callee_assumptions = vec![];
            m.root_idx = 0;
            m.nodes = vec![node];
            m.edges = vec![];
            rehash(&mut m);
            (att, m)
        };

        let (att_orig, _m_orig) = make_att_and_manifest("impl_original_name");
        let (att_renamed, m_renamed) = make_att_and_manifest("impl_renamed_evasion");

        assert_eq!(att_orig.derived_impl_id(), derived.derived_impl_id);
        assert_eq!(att_orig.derived_impl_id(), att_renamed.derived_impl_id());
        assert_eq!(att_orig.impl_cert_blake3(), att_renamed.impl_cert_blake3());
        assert_eq!(att_orig.artifact_blake3(), att_renamed.artifact_blake3());

        // Clean policy admits renamed node.
        let clean_policy = default_policy();
        let admitted = authorize_now_with_receipts(
            &m_renamed,
            &clean_policy,
            std::slice::from_ref(&att_renamed),
            true,
        )
        .expect("unrevoked node admits");
        assert!(admitted.admitted);

        // Revoking by ANY of `artifact_blake3`, `impl_cert_blake3`, or `derived_impl_id` MUST
        // reject the renamed `impl_renamed_evasion` node fail-closed with `E_LINKSET_REVOKED_CERT`!
        for revoked_digest in [
            att_orig.artifact_blake3().to_string(),
            att_orig.impl_cert_blake3().to_string(),
            att_orig.derived_impl_id().to_string(),
        ] {
            let mut pol = default_policy();
            pol.revoked_impls.push(revoked_digest);
            assert_eq!(
                authorize_now_with_receipts(
                    &m_renamed,
                    &pol,
                    std::slice::from_ref(&att_renamed),
                    true,
                )
                .unwrap_err()
                .code,
                E_LINKSET_REVOKED_CERT
            );
        }
    }

    #[test]
    fn r20_p1_2_avx512_in_process_reports_zmm_and_opmask_clobbers_and_rejects_gpr_only_edge() {
        let bytes_eq_code = hex_to_bytes(BYTES_EQ_TEXT_HEX).expect("canonical bytes_eq_avx512 hex");
        let bytes_eq_b3 = blake3::hash(&bytes_eq_code).to_hex().to_string();
        let leaf_receipt = make_canonical_leaf_receipt(LeafKernel::BytesEqAvx512, &bytes_eq_code);
        let leaf_witness =
            InProcessVerifiedWitness::from_leaf_receipt(&leaf_receipt).expect("leaf witness");
        let leaf_derived = leaf_witness
            .derive_node_identity(true)
            .expect("derived AVX-512 identity");

        // Must report vector (`xmm*`, `ymm*`, `zmm*`) AND opmask (`k0..k7`) clobbers!
        assert!(leaf_derived.clobbers.contains(&"rax".to_string()));
        assert!(leaf_derived.clobbers.contains(&"xmm0".to_string()));
        assert!(leaf_derived.clobbers.contains(&"ymm0".to_string()));
        assert!(leaf_derived.clobbers.contains(&"zmm0".to_string()));
        assert!(leaf_derived.clobbers.contains(&"zmm31".to_string()));
        assert!(leaf_derived.clobbers.contains(&"k0".to_string()));
        assert!(leaf_derived.clobbers.contains(&"k1".to_string()));
        assert!(leaf_derived.clobbers.contains(&"k7".to_string()));

        // Attempting to forge GPR-only clobbers for an in-process AVX-512 kernel MUST fail closed!
        let gpr_only: Vec<String> = SYSV_X86_64_CALLER_SAVED_CLOBBERS
            .iter()
            .map(|r| (*r).to_string())
            .collect();
        let forged_gpr_binding = NodeReceiptBinding {
            impl_id: "impl_0_bytes_eq_avx512".to_string(),
            contract_id: leaf_derived.contract_id.clone(),
            abi_id: leaf_derived.abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: bytes_eq_b3.clone(),
            impl_cert_blake3: leaf_derived.impl_cert_blake3.clone(),
            isa_required: leaf_derived.isa_required.clone(),
            max_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes(),
            clobbers: gpr_only.clone(),
            step_grade: None,
        };
        assert_eq!(
            NodeReceiptAttestation::from_in_process_verified(
                leaf_witness.clone(),
                &forged_gpr_binding,
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_BINDING_MISMATCH
        );

        let valid_leaf_binding = NodeReceiptBinding {
            clobbers: leaf_derived.clobbers.clone(),
            ..forged_gpr_binding
        };
        let leaf_att = NodeReceiptAttestation::from_in_process_verified(
            leaf_witness,
            &valid_leaf_binding,
            true,
        )
        .expect("honest AVX-512 leaf attestation verifies");

        // Build a caller calling `bytes_eq_avx512`:
        // First, R21 P0-1 NEGATIVE COUNTEREXAMPLE: a 0-callee caller receipt paired with a 1-edge
        // manifest MUST fail closed with `E_LINKSET_UNVERIFIED_MANIFEST_EDGE` even when clobbers
        // permit AVX-512!
        let caller_code = ROOT_CODE_BYTES;
        let caller_b3 = blake3::hash(caller_code).to_hex().to_string();
        let caller_receipt_zero_callees = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_scalar_caller",
            caller_code,
            64,
            None,
            vec![],
        );
        let caller_witness_zero =
            InProcessVerifiedWitness::from_linked_receipt(&caller_receipt_zero_callees)
                .expect("zero-callee caller witness");
        let caller_derived_zero = caller_witness_zero
            .derive_node_identity(true)
            .expect("zero-callee caller derived identity");
        let caller_binding_zero = NodeReceiptBinding {
            impl_id: "impl_1_scalar_caller".to_string(),
            contract_id: caller_derived_zero.contract_id.clone(),
            abi_id: caller_derived_zero.abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: caller_b3.clone(),
            impl_cert_blake3: caller_derived_zero.impl_cert_blake3.clone(),
            isa_required: caller_derived_zero.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: caller_derived_zero.clobbers.clone(),
            step_grade: None,
        };
        let caller_att_zero = NodeReceiptAttestation::from_in_process_verified(
            caller_witness_zero,
            &caller_binding_zero,
            true,
        )
        .expect("zero-callee caller attestation verifies");

        let leaf_node = LinkNode {
            impl_id: "impl_0_bytes_eq_avx512".to_string(),
            spec_id: None,
            contract_id: leaf_derived.contract_id.clone(),
            abi_id: leaf_derived.abi_id.clone(),
            artifact_blake3: Some(bytes_eq_b3.clone()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: leaf_derived.isa_required.clone(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes(),
            live_stack_bytes: 0,
            clobbers: leaf_derived.clobbers.clone(),
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![1],
            rx_bytes: bytes_eq_code.len() as u64,
            arena_bytes: 0,
            rank: 0,
            callee_assumptions: vec![],
        };
        let caller_node_zero_callees = LinkNode {
            impl_id: "impl_1_scalar_caller".to_string(),
            spec_id: None,
            contract_id: caller_derived_zero.contract_id,
            abi_id: caller_derived_zero.abi_id,
            artifact_blake3: Some(caller_b3.clone()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: caller_derived_zero.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 64,
            live_stack_bytes: 16,
            clobbers: caller_derived_zero.clobbers,
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![2],
            rx_bytes: caller_code.len() as u64,
            arena_bytes: 0,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: leaf_derived.contract_id.clone(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes(),
                allowed_clobbers: leaf_derived.clobbers.clone(),
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: 16,
                call_overhead: 8,
            }],
        };

        let mut full_policy = default_policy();
        full_policy.isa_profile = vec![
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];

        let mut m_unverified_edge = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![leaf_node.clone(), caller_node_zero_callees],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(64),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_unverified_edge);
        assert_eq!(
            authorize_now_with_receipts(
                &m_unverified_edge,
                &full_policy,
                &[leaf_att.clone(), caller_att_zero],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_MANIFEST_EDGE
        );

        // Now build a genuine linked caller receipt embedding `bytes_eq_avx512` (1:1 with the
        // manifest edge), verify GPR-only `allowed_clobbers` rejects with `E_LINKSET_EXTRA_CLOBBER`,
        // and verify allowing the full AVX-512 clobber set ADMITS cleanly!
        let (caller_linked_code, caller_linked_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&bytes_eq_code]);
        let caller_linked_b3 = blake3::hash(&caller_linked_code).to_hex().to_string();
        let embedded_bytes_eq = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "bytes_eq_avx512",
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::BytesEqAvx512)
                .expect("canonical bytes_eq_avx512 ssa"),
            code_bytes: &bytes_eq_code,
            target_offset: caller_linked_offs[0],
            static_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes() as usize,
            isa_required: IsaRequirement::Avx512BwZmmXcr0,
            contract_blake3: None,
        });
        assert_realizable_linked_image_geometry(
            &caller_linked_code,
            std::slice::from_ref(&embedded_bytes_eq),
        );
        let caller_receipt = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_scalar_caller",
            &caller_linked_code,
            64,
            None,
            vec![embedded_bytes_eq],
        );
        let caller_witness =
            InProcessVerifiedWitness::from_linked_receipt(&caller_receipt).expect("caller witness");
        let caller_derived = caller_witness
            .derive_node_identity(true)
            .expect("caller derived identity");
        let caller_binding = NodeReceiptBinding {
            impl_id: "impl_1_scalar_caller".to_string(),
            contract_id: caller_derived.contract_id.clone(),
            abi_id: caller_derived.abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: caller_linked_b3.clone(),
            impl_cert_blake3: caller_derived.impl_cert_blake3.clone(),
            isa_required: caller_derived.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: caller_derived.clobbers.clone(),
            step_grade: None,
        };
        let caller_att = NodeReceiptAttestation::from_in_process_verified(
            caller_witness,
            &caller_binding,
            true,
        )
        .expect("caller attestation verifies");

        let mut caller_node = LinkNode {
            impl_id: "impl_1_scalar_caller".to_string(),
            spec_id: None,
            contract_id: caller_derived.contract_id,
            abi_id: caller_derived.abi_id,
            artifact_blake3: Some(caller_linked_b3),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: caller_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 64,
            live_stack_bytes: 16,
            clobbers: caller_derived.clobbers,
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![2],
            rx_bytes: caller_linked_code.len() as u64,
            arena_bytes: 0,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: leaf_derived.contract_id,
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes(),
                allowed_clobbers: gpr_only,
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: 16,
                call_overhead: 8,
            }],
        };

        let mut m_gpr_edge = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![leaf_node.clone(), caller_node.clone()],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(64),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_gpr_edge);

        assert_eq!(
            authorize_now_with_receipts(
                &m_gpr_edge,
                &full_policy,
                &[leaf_att.clone(), caller_att.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_EXTRA_CLOBBER
        );

        // Allowing the full AVX-512 clobber set admits cleanly!
        caller_node.callee_assumptions[0].allowed_clobbers = leaf_derived.clobbers;
        let mut m_ok = m_gpr_edge;
        m_ok.nodes = vec![leaf_node, caller_node];
        rehash(&mut m_ok);
        let admitted =
            authorize_now_with_receipts(&m_ok, &full_policy, &[leaf_att, caller_att], true)
                .expect("edge permitting AVX-512 zmm/opmask clobbers admits");
        assert!(admitted.admitted);

        // Also check AVX2 derivation emits `ymm0..ymm15` + `xmm0..xmm15` without `zmm*`/`k*`.
        let avx2_set: BTreeSet<String> = ["avx2", "popcnt", "xcr0_ymm"]
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        let avx2_clobbers = derive_sysv_x86_64_clobbers(&avx2_set);
        assert!(avx2_clobbers.contains(&"ymm0".to_string()));
        assert!(avx2_clobbers.contains(&"ymm15".to_string()));
        assert!(avx2_clobbers.contains(&"xmm0".to_string()));
        assert!(!avx2_clobbers.contains(&"zmm0".to_string()));
        assert!(!avx2_clobbers.contains(&"k0".to_string()));
    }

    #[test]
    fn r20_p1_3_xcr0_vector_state_enforced_in_isa_expansion_and_policy_profile() {
        let bytes_eq_code = hex_to_bytes(BYTES_EQ_TEXT_HEX).expect("canonical bytes_eq_avx512 hex");
        let bytes_eq_b3 = blake3::hash(&bytes_eq_code).to_hex().to_string();
        let leaf_receipt = make_canonical_leaf_receipt(LeafKernel::BytesEqAvx512, &bytes_eq_code);
        let leaf_witness =
            InProcessVerifiedWitness::from_leaf_receipt(&leaf_receipt).expect("leaf witness");
        let derived = leaf_witness
            .derive_node_identity(true)
            .expect("derived identity");

        assert!(derived.isa_required.contains(&"avx512bw".to_string()));
        assert!(derived.isa_required.contains(&"avx512f".to_string()));
        assert!(derived.isa_required.contains(&"xcr0_ymm".to_string()));
        assert!(derived.isa_required.contains(&"xcr0_zmm".to_string()));
        assert!(derived.isa_required.contains(&"xcr0_opmask".to_string()));

        let binding = NodeReceiptBinding {
            impl_id: "impl_bytes_eq_xcr0".to_string(),
            contract_id: derived.contract_id.clone(),
            abi_id: derived.abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: bytes_eq_b3.clone(),
            impl_cert_blake3: derived.impl_cert_blake3.clone(),
            isa_required: derived.isa_required.clone(),
            max_stack_bytes: LeafKernel::BytesEqAvx512.static_stack_bound_bytes(),
            clobbers: derived.clobbers.clone(),
            step_grade: None,
        };
        let att = NodeReceiptAttestation::from_in_process_verified(leaf_witness, &binding, true)
            .expect("AVX-512 leaf attestation with full XCR0 verifies");

        let mut m = make_shared_state_diamond();
        let mut node = m.nodes[0].clone();
        node.impl_id = binding.impl_id;
        node.contract_id = derived.contract_id;
        node.abi_id = derived.abi_id;
        node.artifact_blake3 = Some(bytes_eq_b3);
        node.isa_required = derived.isa_required;
        node.clobbers = derived.clobbers;
        node.max_stack_bytes = LeafKernel::BytesEqAvx512.static_stack_bound_bytes();
        node.live_stack_bytes = 0;
        node.step_grade = None;
        node.rx_bytes = bytes_eq_code.len() as u64;
        node.callee_assumptions = vec![];
        m.root_idx = 0;
        m.nodes = vec![node];
        m.edges = vec![];
        rehash(&mut m);

        // Policy with CPUID `avx512bw`/`avx512f` ONLY (missing `xcr0_zmm` and `xcr0_opmask`) -> REJECTED!
        for incomplete_profile in [
            vec!["avx512bw", "avx512f"],
            vec!["avx512bw", "avx512f", "xcr0_ymm"],
            vec!["avx512bw", "avx512f", "xcr0_ymm", "xcr0_zmm"],
            vec!["avx512bw", "avx512f", "xcr0_ymm", "xcr0_opmask"],
        ] {
            let mut pol = default_policy();
            pol.isa_profile = incomplete_profile.iter().map(|s| (*s).to_string()).collect();
            let err = authorize_now_with_receipts(&m, &pol, std::slice::from_ref(&att), true)
                .unwrap_err();
            assert!(
                err.code == E_LINKSET_ISA_UNSUPPORTED
                    || err.code == E_LINKSET_ISA_UNPROVED_OR_MISMATCH,
                "unexpected error code for missing XCR0 profile {incomplete_profile:?}: {}",
                err.code
            );
        }

        // Complete policy including `xcr0_ymm`, `xcr0_zmm`, `xcr0_opmask` -> ADMITTED!
        let mut complete_pol = default_policy();
        complete_pol.isa_profile = vec![
            "avx512bw".to_string(),
            "avx512f".to_string(),
            "xcr0_opmask".to_string(),
            "xcr0_ymm".to_string(),
            "xcr0_zmm".to_string(),
        ];
        let admitted = authorize_now_with_receipts(&m, &complete_pol, &[att], true)
            .expect("AVX-512 leaf with full XCR0 profile must admit");
        assert!(admitted.admitted);
    }

    #[test]
    fn r20_p1_4_rx_page_overcommit_rejects_shared_page_exceeding_capacity() {
        // Physically realizable caller image: 496 B caller prefix + 2,504 B embedded callee = 3,000 B!
        // Callee (2,504 B) + Caller (3,000 B) = 5,504 B > 4,096 B on shared page P0 -> OVERCOMMIT!
        let code_a = vec![0x90u8; 2504];
        let caller_prefix = vec![0xc3u8; 496];
        let (code_b, caller_offs) = assemble_linked_image_bytes(&caller_prefix, &[&code_a]);
        assert_eq!(code_b.len(), 3000);
        let code_a_b3 = blake3::hash(&code_a).to_hex().to_string();
        let code_b_b3 = blake3::hash(&code_b).to_hex().to_string();

        let base = make_shared_state_diamond();
        let mut callee = base.nodes[0].clone();
        callee.impl_id = "impl_0_2504b_callee".to_string();
        callee.contract_id = "ctr_2504b_callee".to_string();
        callee.abi_id = "abi_2504b_callee".to_string();
        callee.artifact_blake3 = Some(code_a_b3);
        callee.max_stack_bytes = 64;
        callee.live_stack_bytes = 16;
        callee.step_grade = Some(32);
        callee.rx_pages = vec![0];
        callee.rx_bytes = code_a.len() as u64;
        callee.callee_assumptions = vec![];

        let mut caller = base.nodes[1].clone();
        caller.impl_id = "impl_1_3000b_caller".to_string();
        caller.contract_id = "ctr_3000b_caller".to_string();
        caller.abi_id = "abi_3000b_caller".to_string();
        caller.artifact_blake3 = Some(code_b_b3);
        caller.max_stack_bytes = 128;
        caller.live_stack_bytes = 32;
        caller.step_grade = None;
        caller.rx_pages = vec![0]; // Both nodes (2,504 B + 3,000 B = 5,504 B) claim the SAME 4,096 B page P0!
        caller.rx_bytes = code_b.len() as u64;
        caller.callee_assumptions = vec![CallSiteAssumption {
            site_id: 0,
            expected_contract_id: "ctr_2504b_callee".to_string(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: 64,
            allowed_clobbers: vec!["r10".to_string()],
            step_grade: Some(32),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(512),
            expected_repr_id: None,
            caller_live_stack: 32,
            call_overhead: 16,
        }];

        let b_callee = make_verified_bundle_for_node(&callee, &code_a);
        let att_callee = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &b_callee,
            &b_callee.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&b_callee),
            true,
        )
        .expect("2504 B callee attestation");

        let caller_emb_callee = make_linked_callee_info_for_code(
            0,
            &callee.impl_id,
            &code_a,
            caller_offs[0],
            callee.max_stack_bytes as usize,
            IsaRequirement::BaselineX86_64,
            None,
        );
        assert_realizable_linked_image_geometry(&code_b, std::slice::from_ref(&caller_emb_callee));
        let caller_pcc_receipt = make_genuine_linked_pcc_receipt_with_callees(
            &caller.impl_id,
            &code_b,
            caller.max_stack_bytes as usize,
            None,
            vec![caller_emb_callee],
        );
        let b_caller = make_bundle_from_receipt_json(
            &caller,
            &code_b,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&caller_pcc_receipt).expect("serialize caller receipt"),
        );
        let att_caller = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &b_caller,
            &b_caller.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&b_caller),
            true,
        )
        .expect("3000 B caller attestation");

        let mut m_overcommit = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![callee.clone(), caller.clone()],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 1,
            rx_page_size: Some(4096),
            rx_byte_budget: None,
            heap_budget: 8192,
            max_instances: 4,
            root_max_stack_bytes: Some(128),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_overcommit);

        let policy = default_policy();
        assert_eq!(
            check_locked_with_receipts(
                &m_overcommit,
                &[att_callee.clone(), att_caller.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_RX_PAGE_OVERCOMMIT
        );
        assert_eq!(
            authorize_now_with_receipts(
                &m_overcommit,
                &policy,
                &[att_callee.clone(), att_caller.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_RX_PAGE_OVERCOMMIT
        );

        // Moving caller onto distinct page P1 with rx_page_budget=2 (5,504 B <= 8,192 B) -> ADMITS!
        let mut caller_p1 = caller;
        caller_p1.rx_pages = vec![1];
        let mut m_ok = m_overcommit;
        m_ok.nodes = vec![callee, caller_p1];
        m_ok.rx_page_budget = 2;
        rehash(&mut m_ok);
        let ok = authorize_now_with_receipts(&m_ok, &policy, &[att_callee, att_caller], true)
            .expect("disjoint pages [0] and [1] for 2504 B + 3000 B nodes must admit");
        assert!(ok.admitted);
        assert_eq!(ok.locked.distinct_rx_pages, 2);
        assert_eq!(ok.locked.total_rx_bytes, 5504);
    }

    #[test]
    fn r20_p2_1_receipt_derived_identity_uses_distinct_domain_tags() {
        assert_eq!(PCC_RECEIPT_CONTRACT_DOMAIN, "noble-linkset-receipt-contract/v1");
        assert_eq!(PCC_RECEIPT_ABI_DOMAIN, "noble-linkset-receipt-abi/v1");
        assert_eq!(PCC_RECEIPT_CERT_DOMAIN, "noble-linkset-receipt-cert/v1");
        assert_eq!(PCC_RECEIPT_DERIVED_IMPL_DOMAIN, "noble-linkset-receipt-impl/v1");

        assert_ne!(PCC_RECEIPT_CONTRACT_DOMAIN, noble_ssa::identity::DOMAIN_CONTRACT);
        assert_ne!(PCC_RECEIPT_ABI_DOMAIN, noble_ssa::identity::DOMAIN_ABI);
        assert_ne!(PCC_RECEIPT_CERT_DOMAIN, noble_ssa::identity::DOMAIN_IMPL_CERT);
        assert_ne!(PCC_RECEIPT_CERT_DOMAIN, PCC_RECEIPT_ENVELOPE_DOMAIN);

        let code = LEAF_CODE_BYTES;
        let receipt = make_genuine_linked_pcc_receipt_with_callees(
            "fn_domain_sep",
            code,
            64,
            Some(32),
            vec![],
        );
        let witness =
            InProcessVerifiedWitness::from_linked_receipt(&receipt).expect("in-process witness");
        let derived = witness
            .derive_node_identity(true)
            .expect("derived identity");

        // Recomputing with `noble-ssa/src/identity.rs` domain tags MUST NOT collide!
        #[derive(Serialize)]
        struct LegacyContractPayload<'a> {
            ssa_blake3: &'a str,
            stmt_blake3: &'a str,
            semantics_blake3: &'a str,
            proved_step_bound: u64,
        }
        let legacy_contract_bytes = canonical_json_bytes(&LegacyContractPayload {
            ssa_blake3: &receipt.ssa_blake3,
            stmt_blake3: &receipt.stmt_blake3,
            semantics_blake3: &receipt.semantics_blake3,
            proved_step_bound: 32,
        })
        .expect("canon");
        let legacy_contract_id =
            blake3_domain(noble_ssa::identity::DOMAIN_CONTRACT, &legacy_contract_bytes);
        assert_ne!(derived.contract_id, legacy_contract_id);

        let layer4_cert = noble_ssa::identity::build_impl_cert(&noble_ssa::identity::ImplCertInput {
            abi_id: derived.abi_id.clone(),
            artifact_blake3: receipt.raw_linked_text_blake3.clone(),
            core_sem_id: receipt.semantics_blake3.clone(),
            target_sem_id: receipt.semantics_blake3.clone(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            verification_tier: noble_ssa::identity::VerificationTier::T1NativeBytes,
            residual_assumptions: vec![],
            isa_required: derived.isa_required.clone(),
            target: Some(TargetFabric::X86_64.as_str().to_string()),
            sparse_grades: None,
        })
        .expect("layer4 cert");
        assert_ne!(derived.impl_cert_blake3, layer4_cert.impl_cert_blake3);
    }

    #[test]
    fn r21_p0_1_bidirectional_depgraph_closure_and_embedded_callee_revocation() {
        let base = make_shared_state_diamond();
        let policy = default_policy();

        let callee_a_code = LEAF_CODE_BYTES;
        let callee_b_code = INSERT_CODE_BYTES;
        let (caller_code_a, offs_a) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[callee_a_code]);
        let (caller_code_ab, offs_ab) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[callee_a_code, callee_b_code]);
        let (caller_code_aa, offs_aa) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[callee_a_code, callee_a_code]);
        let callee_a_b3 = blake3::hash(callee_a_code).to_hex().to_string();
        let callee_b_b3 = blake3::hash(callee_b_code).to_hex().to_string();
        let caller_a_b3 = blake3::hash(&caller_code_a).to_hex().to_string();
        let caller_ab_b3 = blake3::hash(&caller_code_ab).to_hex().to_string();
        let caller_aa_b3 = blake3::hash(&caller_code_aa).to_hex().to_string();
        let ctr_a_hex = blake3_domain("noble-contract/v1", b"r21-callee-a-contract");
        let ctr_b_hex = blake3_domain("noble-contract/v1", b"r21-callee-b-contract");

        let mut node_a = base.nodes[0].clone();
        node_a.impl_id = "impl_0_r21_callee_a".to_string();
        node_a.contract_id = ctr_a_hex.clone();
        node_a.abi_id = "abi_r21_a".to_string();
        node_a.artifact_blake3 = Some(callee_a_b3.clone());
        node_a.max_stack_bytes = 64;
        node_a.live_stack_bytes = 16;
        node_a.step_grade = Some(32);
        node_a.rx_pages = vec![1];
        node_a.rx_bytes = callee_a_code.len() as u64;
        node_a.rank = 0;
        node_a.callee_assumptions = vec![];

        let mut node_b = base.nodes[0].clone();
        node_b.impl_id = "impl_1_r21_callee_b".to_string();
        node_b.contract_id = ctr_b_hex.clone();
        node_b.abi_id = "abi_r21_b".to_string();
        node_b.artifact_blake3 = Some(callee_b_b3.clone());
        node_b.max_stack_bytes = 64;
        node_b.live_stack_bytes = 16;
        node_b.step_grade = Some(32);
        node_b.rx_pages = vec![2];
        node_b.rx_bytes = callee_b_code.len() as u64;
        node_b.rank = 0;
        node_b.callee_assumptions = vec![];

        let make_site = |site_id: u64, expected_ctr: &str| CallSiteAssumption {
            site_id,
            expected_contract_id: expected_ctr.to_string(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: 64,
            allowed_clobbers: vec!["r10".to_string()],
            step_grade: Some(32),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(512),
            expected_repr_id: None,
            caller_live_stack: 16,
            call_overhead: 8,
        };

        let mut node_caller = base.nodes[3].clone();
        node_caller.impl_id = "impl_2_r21_caller".to_string();
        node_caller.contract_id = "ctr_r21_caller".to_string();
        node_caller.abi_id = "abi_r21_caller".to_string();
        node_caller.artifact_blake3 = Some(caller_a_b3);
        node_caller.max_stack_bytes = 128;
        node_caller.live_stack_bytes = 16;
        node_caller.step_grade = None;
        node_caller.rx_pages = vec![3];
        node_caller.rx_bytes = caller_code_a.len() as u64;
        node_caller.rank = 1;
        node_caller.callee_assumptions = vec![make_site(0, &ctr_a_hex)];

        let att_for_node_with_callees =
            |n: &LinkNode,
             code: &[u8],
             callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo>| {
                assert_realizable_linked_image_geometry(code, &callees);
                let rec = make_genuine_linked_pcc_receipt_with_callees(
                    &n.impl_id,
                    code,
                    n.max_stack_bytes as usize,
                    n.step_grade,
                    callees,
                );
                let b = make_bundle_from_receipt_json(
                    n,
                    code,
                    PCC_LINKED_RECEIPT_SCHEMA,
                    serde_json::to_value(&rec).expect("serialize rec"),
                );
                NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
                    &b,
                    &b.receipt_envelope_blake3,
                    &trusted_commitment_for_bundle(&b),
                    true,
                )
                .expect("attestation verifies")
            };

        let att_a = att_for_node_with_callees(&node_a, callee_a_code, vec![]);
        let att_b = att_for_node_with_callees(&node_b, callee_b_code, vec![]);

        let emb_a = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "fn_r21_callee_a",
            ssa_blake3: att_a.ssa_blake3().to_string(),
            code_bytes: callee_a_code,
            target_offset: offs_a[0],
            static_stack_bytes: 64,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(ctr_a_hex.clone()),
        });
        let emb_a_ssa = emb_a.ssa_blake3.clone();
        let emb_a_text = emb_a.text_blake3.clone();
        let emb_b = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 1,
            name: "fn_r21_callee_b",
            ssa_blake3: att_b.ssa_blake3().to_string(),
            code_bytes: callee_b_code,
            target_offset: offs_ab[1],
            static_stack_bytes: 64,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(ctr_b_hex.clone()),
        });

        let att_caller_a =
            att_for_node_with_callees(&node_caller, &caller_code_a, vec![emb_a.clone()]);
        assert_eq!(att_caller_a.embedded_callees().len(), 1);
        assert_eq!(att_caller_a.embedded_callees()[0].code_blake3, callee_a_b3);
        assert_eq!(
            att_caller_a.embedded_callees()[0].contract_blake3.as_deref(),
            Some(ctr_a_hex.as_str())
        );

        // 1. Exact 1:1 match (`caller -> callee_a` with matching code_blake3 + ssa_blake3 + contract_blake3) ADMITS!
        let mut m_1_edge = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![node_a.clone(), node_caller.clone()],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 4,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 16384,
            max_instances: 8,
            root_max_stack_bytes: Some(128),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_1_edge);
        let ok_1 = authorize_now_with_receipts(
            &m_1_edge,
            &policy,
            &[att_a.clone(), att_caller_a.clone()],
            true,
        )
        .expect("1:1 matching embedded callee + contract_blake3 admits");
        assert!(ok_1.admitted);

        // 2. Embedded child revocation: revoking child's `code_blake3`, `fn_name`, `ssa_blake3`,
        //    `text_blake3`, or `contract_blake3` MUST reject the parent with `E_LINKSET_REVOKED_CERT`!
        //    Even when the manifest omits `artifact_blake3` on `node_a`, parent's embedded child
        //    revocation still catches it!
        for revoked_id in [
            callee_a_b3.clone(),
            "fn_r21_callee_a".to_string(),
            emb_a_ssa,
            emb_a_text,
            ctr_a_hex.clone(),
        ] {
            let mut pol = default_policy();
            pol.revoked_impls.push(revoked_id.clone());
            assert_eq!(
                authorize_now_with_receipts(
                    &m_1_edge,
                    &pol,
                    &[att_a.clone(), att_caller_a.clone()],
                    true,
                )
                .unwrap_err()
                .code,
                E_LINKSET_REVOKED_CERT,
                "revoking embedded child identifier `{revoked_id}` must reject parent"
            );
        }

        // 3. Receipt with 1 callee vs 0-edge manifest -> E_LINKSET_UNDECLARED_EMBEDDED_CALLEE!
        let mut node_caller_0 = node_caller.clone();
        node_caller_0.callee_assumptions = vec![];
        let mut m_0_edges = m_1_edge.clone();
        m_0_edges.root_idx = 0;
        m_0_edges.nodes = vec![node_caller_0];
        m_0_edges.edges = vec![];
        rehash(&mut m_0_edges);
        assert_eq!(
            authorize_now_with_receipts(
                &m_0_edges,
                &policy,
                std::slice::from_ref(&att_caller_a),
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // 4. Receipt with 0 callees vs 1-edge manifest -> E_LINKSET_UNVERIFIED_MANIFEST_EDGE!
        let att_caller_0 = att_for_node_with_callees(&node_caller, &caller_code_a, vec![]);
        assert_eq!(
            authorize_now_with_receipts(
                &m_1_edge,
                &policy,
                &[att_a.clone(), att_caller_0],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_MANIFEST_EDGE
        );

        // 5. Receipt with mismatched `contract_blake3` (right code_blake3 + ssa_blake3, wrong contract_blake3)
        //    -> E_LINKSET_UNDECLARED_EMBEDDED_CALLEE!
        let emb_a_wrong_ctr = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "fn_r21_callee_a",
            ssa_blake3: att_a.ssa_blake3().to_string(),
            code_bytes: callee_a_code,
            target_offset: offs_a[0],
            static_stack_bytes: 64,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(ctr_b_hex.clone()),
        });
        let att_caller_wrong_ctr =
            att_for_node_with_callees(&node_caller, &caller_code_a, vec![emb_a_wrong_ctr]);
        assert_eq!(
            authorize_now_with_receipts(
                &m_1_edge,
                &policy,
                &[att_a.clone(), att_caller_wrong_ctr],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // 6. Receipt with 2 callees `{A, B}` vs 1-edge manifest `{A}` -> E_LINKSET_UNDECLARED_EMBEDDED_CALLEE!
        let mut node_caller_ab_shape = node_caller.clone();
        node_caller_ab_shape.artifact_blake3 = Some(caller_ab_b3);
        node_caller_ab_shape.rx_bytes = caller_code_ab.len() as u64;
        let att_caller_ab = att_for_node_with_callees(
            &node_caller_ab_shape,
            &caller_code_ab,
            vec![emb_a.clone(), emb_b],
        );
        let mut m_1_edge_ab_code = m_1_edge.clone();
        m_1_edge_ab_code.nodes = vec![node_a.clone(), node_caller_ab_shape.clone()];
        rehash(&mut m_1_edge_ab_code);
        assert_eq!(
            authorize_now_with_receipts(
                &m_1_edge_ab_code,
                &policy,
                &[att_a.clone(), att_caller_ab.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // 7. Receipt with duplicate embedded entries `{A, A}` vs 1-edge manifest `{A}`
        //    -> E_LINKSET_UNDECLARED_EMBEDDED_CALLEE!
        let mut emb_a_dup = emb_a.clone();
        emb_a_dup.callee_idx = 1;
        emb_a_dup.target_offset = offs_aa[1];
        let mut node_caller_aa_shape = node_caller.clone();
        node_caller_aa_shape.artifact_blake3 = Some(caller_aa_b3);
        node_caller_aa_shape.rx_bytes = caller_code_aa.len() as u64;
        let att_caller_aa = att_for_node_with_callees(
            &node_caller_aa_shape,
            &caller_code_aa,
            vec![emb_a.clone(), emb_a_dup],
        );
        let mut m_1_edge_aa_code = m_1_edge.clone();
        m_1_edge_aa_code.nodes = vec![node_a.clone(), node_caller_aa_shape];
        rehash(&mut m_1_edge_aa_code);
        assert_eq!(
            authorize_now_with_receipts(
                &m_1_edge_aa_code,
                &policy,
                &[att_a.clone(), att_caller_aa],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // 8. Receipt with 1 callee `{A}` vs 2-edge manifest `{A, B}` -> E_LINKSET_UNVERIFIED_MANIFEST_EDGE!
        let mut node_caller_2_edges_a_code = node_caller.clone();
        node_caller_2_edges_a_code.callee_assumptions =
            vec![make_site(0, &ctr_a_hex), make_site(1, &ctr_b_hex)];
        let mut m_2_edges_a_code = m_1_edge.clone();
        m_2_edges_a_code.root_idx = 2;
        m_2_edges_a_code.nodes = vec![node_a.clone(), node_b.clone(), node_caller_2_edges_a_code];
        m_2_edges_a_code.edges = vec![
            LinkEdge {
                caller_idx: 2,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 2,
                site_id: 1,
                callee_idx: 1,
                state_token: None,
                subsumption_blake3: None,
            },
        ];
        rehash(&mut m_2_edges_a_code);
        assert_eq!(
            authorize_now_with_receipts(
                &m_2_edges_a_code,
                &policy,
                &[att_a.clone(), att_b.clone(), att_caller_a.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNVERIFIED_MANIFEST_EDGE
        );

        // 9. Exact 2:2 match `{A, B}` -> ADMITS!
        let mut node_caller_ab = node_caller_ab_shape;
        node_caller_ab.callee_assumptions =
            vec![make_site(0, &ctr_a_hex), make_site(1, &ctr_b_hex)];
        let mut m_2_edges = m_2_edges_a_code;
        m_2_edges.nodes = vec![node_a.clone(), node_b, node_caller_ab];
        rehash(&mut m_2_edges);
        let ok_2 = authorize_now_with_receipts(
            &m_2_edges,
            &policy,
            &[att_a.clone(), att_b, att_caller_ab],
            true,
        )
        .expect("2:2 matching embedded callees admits");
        assert!(ok_2.admitted);

        // 10a. R23 P1 #1: Reusing a 1-site receipt (`att_caller_a`) for a 2-site manifest
        //      `{site0->A, site1->A}` MUST FAIL CLOSED with `E_LINKSET_CALL_SITE_COUNT_MISMATCH`!
        let mut node_caller_two_sites_a = node_caller;
        node_caller_two_sites_a.callee_assumptions =
            vec![make_site(0, &ctr_a_hex), make_site(1, &ctr_a_hex)];
        let mut m_two_sites_a = m_1_edge;
        m_two_sites_a.root_idx = 1;
        m_two_sites_a.nodes = vec![node_a, node_caller_two_sites_a.clone()];
        m_two_sites_a.edges = vec![
            LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 1,
                site_id: 1,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
        ];
        rehash(&mut m_two_sites_a);
        assert_eq!(
            authorize_now_with_receipts(
                &m_two_sites_a,
                &policy,
                &[att_a.clone(), att_caller_a],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_CALL_SITE_COUNT_MISMATCH
        );

        // 10b. Two call sites calling the SAME single verified callee `{site0->A, site1->A}` backed
        //      by 1 callee table entry `{A}` AND a genuine 2-site receipt (`site_0` & `site_1`) -> ADMITS!
        let two_sites_for_a = vec![
            VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: emb_a.name.clone(),
                callee_code_blake3: emb_a.raw_text_blake3.clone(),
                callee_ssa_blake3: emb_a.ssa_blake3.clone(),
                callee_contract_blake3: emb_a.contract_blake3.clone(),
            },
            VerifiedCallSiteInfo {
                site_id: "site_1".to_string(),
                callee_index: 0,
                callee_fn: emb_a.name.clone(),
                callee_code_blake3: emb_a.raw_text_blake3.clone(),
                callee_ssa_blake3: emb_a.ssa_blake3.clone(),
                callee_contract_blake3: emb_a.contract_blake3.clone(),
            },
        ];
        assert_realizable_linked_image_geometry(&caller_code_a, std::slice::from_ref(&emb_a));
        let rec_caller_two_sites_a = make_genuine_linked_pcc_receipt_full(
            &node_caller_two_sites_a.impl_id,
            blake3_domain(
                "noble-test-ssa/v1",
                node_caller_two_sites_a.impl_id.as_bytes(),
            ),
            &caller_code_a,
            node_caller_two_sites_a.max_stack_bytes as usize,
            node_caller_two_sites_a.step_grade,
            vec![emb_a],
            two_sites_for_a,
        );
        let b_caller_two_sites_a = make_bundle_from_receipt_json(
            &node_caller_two_sites_a,
            &caller_code_a,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&rec_caller_two_sites_a).expect("serialize 2-site caller"),
        );
        let att_caller_two_sites_a =
            NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
                &b_caller_two_sites_a,
                &b_caller_two_sites_a.receipt_envelope_blake3,
                &trusted_commitment_for_bundle(&b_caller_two_sites_a),
                true,
            )
            .expect("2-site caller attestation verifies");
        let ok_shared_callee = authorize_now_with_receipts(
            &m_two_sites_a,
            &policy,
            &[att_a, att_caller_two_sites_a],
            true,
        )
        .expect("genuine 2-site receipt targeting the same single verified callee table entry admits");
        assert!(ok_shared_callee.admitted);
    }

    #[test]
    fn r21_p1_1_rx_page_capacitated_maxflow_rejects_astra_hall_counterexample() {
        // Exact Astra R21 P1-1 Hall / max-flow min-cut counterexample with PHYSICALLY REALIZABLE
        // assembled root image (`assert_realizable_linked_image_geometry`, R22 P1 #3 hygiene):
        // - 3 leaf callees of 3,072 B restricted to pages [P0, P1] (combined demand 9,216 B > 2 * 4,096 B = 8,192 B!)
        // - 1 assembled root caller (16 B caller prefix + 3 * 3,072 B = 9,232 B) restricted to [P1, P2, P3, P4]
        // Total demand = 18,448 B <= 5 * 4,096 B = 20,480 B, single connected component {P0..P4},
        // per-page forced minimum = 0 on EVERY page, YET infeasible strictly by Hall's / max-flow min-cut!
        let code_0 = vec![0x90u8; 3072];
        let code_1 = vec![0x91u8; 3072];
        let code_2 = vec![0x92u8; 3072];
        let (code_root, root_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&code_0, &code_1, &code_2]);
        assert_eq!(code_root.len(), 9232);

        let base = make_shared_state_diamond();
        let make_leaf = |id: &str, ctr: &str, code: &[u8], pages: Vec<u64>| {
            let mut n = base.nodes[0].clone();
            n.impl_id = id.to_string();
            n.contract_id = ctr.to_string();
            n.abi_id = format!("abi_{id}");
            n.artifact_blake3 = Some(blake3::hash(code).to_hex().to_string());
            n.max_stack_bytes = 64;
            n.live_stack_bytes = 16;
            n.step_grade = Some(32);
            n.rx_pages = pages;
            n.rx_bytes = code.len() as u64;
            n.arena_bytes = 256;
            n.rank = 0;
            n.callee_assumptions = vec![];
            n
        };

        let n0 = make_leaf("impl_0_rx_3072_a", "ctr_rx_a", &code_0, vec![0, 1]);
        let n1 = make_leaf("impl_1_rx_3072_b", "ctr_rx_b", &code_1, vec![0, 1]);
        let n2 = make_leaf("impl_2_rx_3072_c", "ctr_rx_c", &code_2, vec![0, 1]);

        let mut root = base.nodes[3].clone();
        root.impl_id = "impl_3_rx_9232_root".to_string();
        root.contract_id = "ctr_rx_root".to_string();
        root.abi_id = "abi_rx_root".to_string();
        root.artifact_blake3 = Some(blake3::hash(&code_root).to_hex().to_string());
        root.max_stack_bytes = 128;
        root.live_stack_bytes = 16;
        root.step_grade = None;
        root.rx_pages = vec![1, 2, 3, 4];
        root.rx_bytes = code_root.len() as u64;
        root.arena_bytes = 256;
        root.rank = 1;
        root.callee_assumptions = ["ctr_rx_a", "ctr_rx_b", "ctr_rx_c"]
            .iter()
            .enumerate()
            .map(|(site_id, ctr)| CallSiteAssumption {
                site_id: site_id as u64,
                expected_contract_id: (*ctr).to_string(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: 64,
                allowed_clobbers: vec!["r10".to_string()],
                step_grade: Some(32),
                caps: vec!["Net".to_string()],
                oom_success_region: OomSuccessRegion::Scalar(512),
                expected_repr_id: None,
                caller_live_stack: 16,
                call_overhead: 8,
            })
            .collect();

        let att_leaf = |n: &LinkNode, code: &[u8]| {
            let b = make_verified_bundle_for_node(n, code);
            NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
                &b,
                &b.receipt_envelope_blake3,
                &trusted_commitment_for_bundle(&b),
                true,
            )
            .expect("leaf attestation")
        };
        let a0 = att_leaf(&n0, &code_0);
        let a1 = att_leaf(&n1, &code_1);
        let a2 = att_leaf(&n2, &code_2);

        let root_callees = vec![
            make_linked_callee_info_for_code(
                0,
                &n0.impl_id,
                &code_0,
                root_offs[0],
                64,
                IsaRequirement::BaselineX86_64,
                None,
            ),
            make_linked_callee_info_for_code(
                1,
                &n1.impl_id,
                &code_1,
                root_offs[1],
                64,
                IsaRequirement::BaselineX86_64,
                None,
            ),
            make_linked_callee_info_for_code(
                2,
                &n2.impl_id,
                &code_2,
                root_offs[2],
                64,
                IsaRequirement::BaselineX86_64,
                None,
            ),
        ];
        assert_realizable_linked_image_geometry(&code_root, &root_callees);
        let root_rec = make_genuine_linked_pcc_receipt_with_callees(
            &root.impl_id,
            &code_root,
            128,
            None,
            root_callees,
        );
        let root_bundle = make_bundle_from_receipt_json(
            &root,
            &code_root,
            PCC_LINKED_RECEIPT_SCHEMA,
            serde_json::to_value(&root_rec).expect("serialize root"),
        );
        let a_root = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &root_bundle,
            &root_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&root_bundle),
            true,
        )
        .expect("root attestation");

        let mut m_infeasible = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 3,
            nodes: vec![n0.clone(), n1.clone(), n2.clone(), root.clone()],
            edges: vec![
                LinkEdge {
                    caller_idx: 3,
                    site_id: 0,
                    callee_idx: 0,
                    state_token: None,
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 3,
                    site_id: 1,
                    callee_idx: 1,
                    state_token: None,
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 3,
                    site_id: 2,
                    callee_idx: 2,
                    state_token: None,
                    subsumption_blake3: None,
                },
            ],
            rx_page_budget: 5,
            rx_page_size: Some(4096),
            rx_byte_budget: Some(20480),
            heap_budget: 8192,
            max_instances: 8,
            root_max_stack_bytes: Some(128),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_infeasible);

        let atts = [a0, a1, a2, a_root];
        let policy = default_policy();
        assert_eq!(
            check_locked_with_receipts(&m_infeasible, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_RX_PAGE_OVERCOMMIT
        );
        assert_eq!(
            authorize_now_with_receipts(&m_infeasible, &policy, &atts, true)
                .unwrap_err()
                .code,
            E_LINKSET_RX_PAGE_OVERCOMMIT
        );

        // Giving n2 access to P2 (`[0, 1, 2]`) makes capacitated max-flow == 18,448 B -> ADMITS!
        let mut n2_feasible = n2;
        n2_feasible.rx_pages = vec![0, 1, 2];
        let mut m_feasible = m_infeasible;
        m_feasible.nodes = vec![n0, n1, n2_feasible, root];
        rehash(&mut m_feasible);
        let ok = authorize_now_with_receipts(&m_feasible, &policy, &atts, true)
            .expect("feasible capacitated RX page assignment (max_flow == 18448) must admit");
        assert!(ok.admitted);
        assert_eq!(ok.locked.distinct_rx_pages, 5);
        assert_eq!(ok.locked.total_rx_bytes, 18448);
    }

    #[test]
    fn r21_p2_2_surplus_unmatched_attestation_rejected_fail_closed() {
        let code_main = LEAF_CODE_BYTES;
        let code_main_b3 = blake3::hash(code_main).to_hex().to_string();
        let receipt_main = make_genuine_linked_pcc_receipt_with_callees(
            "impl_main_only",
            code_main,
            64,
            Some(32),
            vec![],
        );
        let witness_main =
            InProcessVerifiedWitness::from_linked_receipt(&receipt_main).expect("witness");
        let derived_main = witness_main
            .derive_node_identity(true)
            .expect("derived identity");
        let binding_main = NodeReceiptBinding {
            impl_id: "impl_main_only".to_string(),
            contract_id: derived_main.contract_id.clone(),
            abi_id: derived_main.abi_id.clone(),
            target_fabric: derived_main.target_fabric,
            expected_artifact_blake3: code_main_b3.clone(),
            impl_cert_blake3: derived_main.impl_cert_blake3.clone(),
            isa_required: derived_main.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: derived_main.clobbers.clone(),
            step_grade: Some(32),
        };
        let att_main = NodeReceiptAttestation::from_in_process_verified(
            witness_main,
            &binding_main,
            true,
        )
        .expect("in-process main attestation");

        let mut base = make_shared_state_diamond();
        let mut node_main = base.nodes[0].clone();
        node_main.impl_id = "impl_main_only".to_string();
        node_main.contract_id = derived_main.contract_id;
        node_main.abi_id = derived_main.abi_id;
        node_main.artifact_blake3 = Some(code_main_b3);
        node_main.isa_required = derived_main.isa_required;
        node_main.clobbers = derived_main.clobbers;
        node_main.max_stack_bytes = 64;
        node_main.live_stack_bytes = 16;
        node_main.step_grade = Some(32);
        node_main.rx_pages = vec![1];
        node_main.rx_bytes = code_main.len() as u64;
        node_main.callee_assumptions = vec![];
        base.root_idx = 0;
        base.nodes = vec![node_main.clone()];
        base.edges = vec![];
        rehash(&mut base);

        let policy = default_policy();
        let ok_clean =
            authorize_now_with_receipts(&base, &policy, std::slice::from_ref(&att_main), true)
                .expect("exact 1:1 in-process attestation admits");
        assert!(ok_clean.admitted);
        assert_eq!(
            ok_clean.admission_authority,
            ADMISSION_AUTHORITY_LIVE_IN_PROCESS
        );

        // Build an unrelated surplus ConsumerTrustedCommitment attestation for `impl_unrelated_surplus`
        // (NOT in `manifest.nodes`) — MUST fail closed with `E_LINKSET_SURPLUS_ATTESTATION` so it
        // can NEVER pollute `admission_authority`!
        let mut surplus_node = node_main.clone();
        surplus_node.impl_id = "impl_unrelated_surplus".to_string();
        let surplus_bundle = make_verified_bundle_for_node(&surplus_node, ROOT_CODE_BYTES);
        let att_surplus = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &surplus_bundle,
            &surplus_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&surplus_bundle),
            true,
        )
        .expect("surplus trusted-commitment attestation");

        assert_eq!(
            check_locked_with_receipts(&base, &[att_main.clone(), att_surplus.clone()], true)
                .unwrap_err()
                .code,
            E_LINKSET_SURPLUS_ATTESTATION
        );
        assert_eq!(
            authorize_now_with_receipts(&base, &policy, &[att_main, att_surplus], true)
                .unwrap_err()
                .code,
            E_LINKSET_SURPLUS_ATTESTATION
        );

        // Also reject surplus offline bundle with `E_LINKSET_SURPLUS_ATTESTATION`!
        let main_bundle = make_verified_bundle_for_node(&node_main, code_main);
        let off_main =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&main_bundle, true)
                .expect("main offline");
        let off_surplus =
            OfflineNodeReceiptConsistency::verify_offline_pcc_receipt_bundle(&surplus_bundle, true)
                .expect("surplus offline");
        assert_eq!(
            check_locked_with_offline_bundles(
                &base,
                &[off_main.clone(), off_surplus.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_SURPLUS_ATTESTATION
        );
        assert_eq!(
            authorize_now_with_offline_bundles(&base, &policy, &[off_main, off_surplus], true)
                .unwrap_err()
                .code,
            E_LINKSET_SURPLUS_ATTESTATION
        );
    }

    #[test]
    fn r22_p0_1_store_world_embedded_callee_requires_ssa_blake3_not_just_code_bytes() {
        // Two authentic StoreWorld child proofs sharing IDENTICAL machine bytes (`48 31 c0 c3`,
        // `xor rax, rax; ret`) but distinct `ssa_blake3` (e.g. different `@pre writable_const`
        // preconditions as in `pcc_store_world.rs:6247-6372`).
        let shared_child_code: &[u8] = &[0x48, 0x31, 0xc0, 0xc3];
        let shared_child_code_b3 = blake3::hash(shared_child_code).to_hex().to_string();
        let shared_child_text_b3 = hash_pcc_text_bytes(shared_child_code);
        let ssa_a = blake3_domain("noble-sw-ssa/v1", b"@pre writable_const 0 16 :: fn child_a");
        let ssa_b = blake3_domain("noble-sw-ssa/v1", b"@pre writable_const 0 32 :: fn child_b");
        assert_ne!(ssa_a, ssa_b);

        let make_sw_receipt =
            |program: &str,
             fn_name: &str,
             ssa_blake3: String,
             code: &[u8],
             stack_bound: usize,
             callees: Vec<crate::pcc_store_world::VerifiedStoreWorldCalleeInfo>| {
                let raw_b3 = blake3::hash(code).to_hex().to_string();
                let caller_len = callees
                    .iter()
                    .map(|c| c.target_offset)
                    .min()
                    .unwrap_or(code.len())
                    .min(code.len());
                let call_sites: Vec<VerifiedCallSiteInfo> = callees
                    .iter()
                    .enumerate()
                    .map(|(site_idx, c)| VerifiedCallSiteInfo {
                        site_id: format!("site_{site_idx}"),
                        callee_index: c.callee_idx,
                        callee_fn: c.name.clone(),
                        callee_code_blake3: c.raw_text_blake3.clone(),
                        callee_ssa_blake3: c.ssa_blake3.clone(),
                        callee_contract_blake3: None,
                    })
                    .collect();
                VerifyStoreWorldPccReceipt {
                    schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                    status: "verified".to_string(),
                    verified: true,
                    trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                    program: program.to_string(),
                    fn_name: fn_name.to_string(),
                    ssa_blake3: Some(ssa_blake3),
                    stmt_blake3: blake3_domain(
                        "noble-test-sw-stmt/v1",
                        format!("{fn_name}:{raw_b3}").as_bytes(),
                    ),
                    semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                    elf_blake3: blake3_domain("noble-test-sw-elf/v1", fn_name.as_bytes()),
                    extraction_mode: Some(
                        crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol,
                    ),
                    caller_len,
                    linked_text_len: code.len(),
                    frame_bytes: stack_bound.saturating_sub(16),
                    static_stack_bound_bytes: stack_bound,
                    linked_text_blake3: hash_pcc_text_bytes(code),
                    raw_linked_text_blake3: raw_b3,
                    verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(code),
                    vaddr_start: 0x20_8000,
                    vaddr_end: 0x20_8000 + code.len() as u64,
                    callees,
                    call_sites,
                    transitive_isa_required: vec![],
                    lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                    lean_ms: 80,
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    inclusive_resource_verified: true,
                    entry_pre_nonvacuous_verified: true,
                    base_olean_pins: BTreeMap::new(),
                    authenticated_base_olean_pins: None,
                    independent_kernel_recheck: Some(
                        crate::pcc_store_world::StoreWorldIndependentKernelReport {
                            nanoda_passed: true,
                            nanoda_ms: 15,
                            nanoda_declarations_checked: 48,
                            nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                            leanexport_ms: 8,
                            exported_bytes: 1024,
                            export_blake3: blake3_domain(
                                "noble-test-sw-exp/v1",
                                fn_name.as_bytes(),
                            ),
                            export_format_version: "3.1.2".to_string(),
                            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                            leanchecker_paranoid_passed: true,
                            leanchecker_paranoid_ms: 90,
                            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                                .to_string(),
                            exported_theorem_roots: vec![],
                        },
                    ),
                    builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
                }
            };

        let in_proc_sw_att =
            |impl_id: &str, receipt: &VerifyStoreWorldPccReceipt, code: &[u8]| {
                let code_b3 = blake3::hash(code).to_hex().to_string();
                let witness = InProcessVerifiedWitness::from_store_world_receipt(receipt)
                    .expect("in-process SW witness");
                let derived = witness
                    .derive_node_identity(true)
                    .expect("SW derived identity");
                let binding = NodeReceiptBinding {
                    impl_id: impl_id.to_string(),
                    contract_id: derived.contract_id.clone(),
                    abi_id: derived.abi_id.clone(),
                    target_fabric: derived.target_fabric,
                    expected_artifact_blake3: code_b3.clone(),
                    impl_cert_blake3: derived.impl_cert_blake3.clone(),
                    isa_required: derived.isa_required.clone(),
                    max_stack_bytes: receipt.static_stack_bound_bytes as u64,
                    clobbers: derived.clobbers.clone(),
                    step_grade: None,
                };
                let att = NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                    .expect("in-process SW attestation");
                let node = LinkNode {
                    impl_id: impl_id.to_string(),
                    spec_id: None,
                    contract_id: derived.contract_id,
                    abi_id: derived.abi_id,
                    artifact_blake3: Some(code_b3),
                    receipt_blake3: None,
                    target_fabric: TargetFabric::X86_64,
                    tier: VerifyTier::T1NativeBytes,
                    isa_required: derived.isa_required,
                    checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                    max_stack_bytes: receipt.static_stack_bound_bytes as u64,
                    live_stack_bytes: 16,
                    clobbers: derived.clobbers,
                    step_grade: None,
                    caps: vec![],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    repr_id: None,
                    repr_descriptor: None,
                    rx_pages: vec![1],
                    rx_bytes: code.len() as u64,
                    arena_bytes: 0,
                    rank: 0,
                    callee_assumptions: vec![],
                };
                (node, att)
            };

        let sw_child_a_rec = make_sw_receipt(
            "ssa:child_a",
            "child_a",
            ssa_a.clone(),
            shared_child_code,
            16,
            vec![],
        );
        let sw_child_b_rec = make_sw_receipt(
            "ssa:child_b",
            "child_b",
            ssa_b.clone(),
            shared_child_code,
            16,
            vec![],
        );
        let (node_child_a, att_child_a) =
            in_proc_sw_att("impl_0_sw_child_a", &sw_child_a_rec, shared_child_code);
        let (node_child_b, att_child_b) =
            in_proc_sw_att("impl_0_sw_child_b", &sw_child_b_rec, shared_child_code);
        assert_eq!(att_child_a.code_blake3(), att_child_b.code_blake3());
        assert_eq!(att_child_a.ssa_blake3(), ssa_a);
        assert_eq!(att_child_b.ssa_blake3(), ssa_b);
        assert_ne!(att_child_a.ssa_blake3(), att_child_b.ssa_blake3());

        // Assemble physically realizable parent image embedding `shared_child_code` at offset 16.
        let (parent_code, parent_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[shared_child_code]);
        assert_eq!(
            &parent_code[parent_offs[0]..parent_offs[0] + shared_child_code.len()],
            shared_child_code
        );
        let sw_parent_rec = make_sw_receipt(
            "ssa:parent_sw",
            "parent_sw",
            blake3_domain("noble-sw-ssa/v1", b"fn parent_sw calling child_a"),
            &parent_code,
            64,
            vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "child_a".to_string(),
                builtin_kind: None,
                ssa_blake3: ssa_a.clone(),
                raw_text_blake3: shared_child_code_b3.clone(),
                text_blake3: shared_child_text_b3.clone(),
                target_offset: parent_offs[0],
                byte_len: shared_child_code.len(),
                arity: 2,
                static_stack_bytes: 16,
                isa_required: vec![],
                body_subranges: vec![crate::pcc_store_world::CodeBodySubrange {
                    start_offset: 0,
                    end_offset: shared_child_code.len() as u64,
                }],
            }],
        );
        let (mut node_parent_a, att_parent) =
            in_proc_sw_att("impl_1_sw_parent", &sw_parent_rec, &parent_code);
        node_parent_a.rx_pages = vec![2];
        node_parent_a.rank = 1;
        let make_sw_site = |site_id: u64, child_node: &LinkNode| CallSiteAssumption {
            site_id,
            expected_contract_id: child_node.contract_id.clone(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: child_node.max_stack_bytes,
            allowed_clobbers: child_node.clobbers.clone(),
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: 16,
            call_overhead: 8,
        };
        node_parent_a.callee_assumptions = vec![make_sw_site(0, &node_child_a)];

        let mut m_admit_a = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![node_child_a.clone(), node_parent_a.clone()],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(64),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_admit_a);

        let policy = default_policy();
        // 1. Parent verified against `(ssa_A, code)` ADMITS `(ssa_A, code)`!
        let ok_a = authorize_now_with_receipts(
            &m_admit_a,
            &policy,
            &[att_child_a.clone(), att_parent.clone()],
            true,
        )
        .expect("parent verified against (ssa_A, code) must admit child_a");
        assert!(ok_a.admitted);
        assert_eq!(ok_a.admission_authority, ADMISSION_AUTHORITY_LIVE_IN_PROCESS);

        // 2. Substituting `child_b` `(ssa_B, code)` (IDENTICAL `code_blake3`, DISTINCT `ssa_blake3`)
        //    MUST fail closed with `E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH`!
        let mut node_parent_b = node_parent_a.clone();
        node_parent_b.callee_assumptions = vec![make_sw_site(0, &node_child_b)];
        let mut m_reject_b = m_admit_a.clone();
        m_reject_b.nodes = vec![node_child_b.clone(), node_parent_b];
        rehash(&mut m_reject_b);

        assert_eq!(
            check_locked_with_receipts(&m_reject_b, &[att_child_b.clone(), att_parent.clone()], true)
                .unwrap_err()
                .code,
            E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH
        );
        assert_eq!(
            authorize_now_with_receipts(&m_reject_b, &policy, &[att_child_b, att_parent.clone()], true)
                .unwrap_err()
                .code,
            E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH
        );

        // 3. Same exploit via ConsumerTrustedCommitment (even if an attacker binds `child_b` to
        //    the exact same `contract_id` string as `child_a`!) MUST still fail closed with
        //    `E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH`!
        let tc_child_b_bundle = make_bundle_from_receipt_json(
            &node_child_a,
            shared_child_code,
            PCC_STORE_WORLD_RECEIPT_SCHEMA,
            serde_json::to_value(&sw_child_b_rec).expect("sw child_b json"),
        );
        let tc_child_b_att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle(
            &tc_child_b_bundle,
            &tc_child_b_bundle.receipt_envelope_blake3,
            &trusted_commitment_for_bundle(&tc_child_b_bundle),
            true,
        )
        .expect("trusted commitment child_b verifies");
        assert_eq!(
            authorize_now_with_receipts(
                &m_admit_a,
                &policy,
                &[tc_child_b_att, att_parent.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_EMBEDDED_CALLEE_SEMANTIC_MISMATCH
        );

        // 4a. R23 P1 #1: Reusing a 1-site parent receipt for a 2-site manifest MUST FAIL CLOSED
        //     with `E_LINKSET_CALL_SITE_COUNT_MISMATCH`!
        let mut node_parent_two_sites = node_parent_a.clone();
        node_parent_two_sites.callee_assumptions =
            vec![make_sw_site(0, &node_child_a), make_sw_site(1, &node_child_a)];
        let mut m_two_sites = m_admit_a;
        m_two_sites.nodes = vec![node_child_a.clone(), node_parent_two_sites];
        m_two_sites.edges = vec![
            LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 1,
                site_id: 1,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
        ];
        rehash(&mut m_two_sites);
        assert_eq!(
            authorize_now_with_receipts(
                &m_two_sites,
                &policy,
                &[att_child_a.clone(), att_parent],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_CALL_SITE_COUNT_MISMATCH
        );

        // 4b. Genuine 2-site parent receipt (`site_0` and `site_1` both calling `child_a` via
        //     `callee_index = 0`) ADMITS cleanly!
        let shared_child_b3 = blake3::hash(shared_child_code).to_hex().to_string();
        let mut sw_parent_two_sites_rec = sw_parent_rec;
        sw_parent_two_sites_rec.call_sites = vec![
            VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "child_a".to_string(),
                callee_code_blake3: shared_child_b3.clone(),
                callee_ssa_blake3: ssa_a.clone(),
                callee_contract_blake3: None,
            },
            VerifiedCallSiteInfo {
                site_id: "site_1".to_string(),
                callee_index: 0,
                callee_fn: "child_a".to_string(),
                callee_code_blake3: shared_child_b3,
                callee_ssa_blake3: ssa_a,
                callee_contract_blake3: None,
            },
        ];
        let (mut node_parent_2s, att_parent_2s) = in_proc_sw_att(
            "impl_1_sw_parent",
            &sw_parent_two_sites_rec,
            &parent_code,
        );
        node_parent_2s.rx_pages = vec![2];
        node_parent_2s.rank = 1;
        node_parent_2s.callee_assumptions =
            vec![make_sw_site(0, &node_child_a), make_sw_site(1, &node_child_a)];
        m_two_sites.nodes = vec![node_child_a, node_parent_2s];
        rehash(&mut m_two_sites);
        let ok_reuse = authorize_now_with_receipts(
            &m_two_sites,
            &policy,
            &[att_child_a, att_parent_2s],
            true,
        )
        .expect("genuine 2-site StoreWorld parent receipt calling same callee must admit");
        assert!(ok_reuse.admitted);
    }

    #[test]
    fn r22_p1_3_in_process_contract_bound_call_matches_canonical_noble_pcc_contract_v1() {
        let contracts = ContractRegistry::builtin_contracts();
        let bcs_contract = contracts
            .resolve_by_name_or_hash("byte_class_scanner")
            .expect("byte_class_scanner contract");
        assert_eq!(
            bcs_contract.contract_blake3,
            noble_ssa::nssa_call_ir::BYTE_CLASS_SCANNER_CONTRACT_BLAKE3
        );
        let fnv_contract = contracts
            .resolve_by_name_or_hash("fnv1a_hash_u8")
            .expect("fnv1a_hash_u8 contract");
        assert_ne!(bcs_contract.contract_blake3, fnv_contract.contract_blake3);

        let policy = default_policy();

        // -------------------------------------------------------------------
        // Path A: All-in-process `VerifyLinkedPccReceipt` caller (`call @contract#<byte_class_scanner>`)
        //         calling in-process `VerifyLinkedPccReceipt` callee (`k1_base_scalar`, stack = 8 B >= 8).
        //         Uses authentic canonical `CalleeRegistry` SSA identity & producer-compatible stack
        //         (ZERO manual overwriting of a zero-stack synthetic receipt, R22 P2 fixture hygiene).
        // -------------------------------------------------------------------
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let k1_reg_rec = reg
            .find_by_name("k1_base_scalar")
            .expect("k1_base_scalar canonical CalleeRegistry entry");
        assert!(
            k1_reg_rec.static_stack_bytes >= 8,
            "k1_base_scalar has realistic producer-compatible stack >= 8 B"
        );
        let k1_code = k1_reg_rec.text_bytes.clone();
        let k1_b3 = k1_reg_rec.raw_text_blake3.clone();
        let k1_ssa = k1_reg_rec.ssa_blake3.clone();
        let k1_stack = k1_reg_rec.static_stack_bytes;

        let k1_receipt = make_genuine_linked_pcc_receipt_full(
            &k1_reg_rec.canonical_name,
            k1_ssa.clone(),
            &k1_code,
            k1_stack,
            None,
            vec![],
            vec![],
        );

        let k1_witness =
            InProcessVerifiedWitness::from_linked_receipt(&k1_receipt).expect("k1 witness");
        let k1_derived = k1_witness
            .derive_node_identity(true)
            .expect("k1 derived identity");
        assert_ne!(
            k1_derived.contract_id, bcs_contract.contract_blake3,
            "in-process receipt contract_id is in noble-linkset-receipt-contract/v1, distinct from noble-pcc-contract/v1"
        );
        let k1_binding = NodeReceiptBinding {
            impl_id: "impl_0_k1_base_scalar".to_string(),
            contract_id: k1_derived.contract_id.clone(),
            abi_id: k1_derived.abi_id.clone(),
            target_fabric: k1_derived.target_fabric,
            expected_artifact_blake3: k1_b3.clone(),
            impl_cert_blake3: k1_derived.impl_cert_blake3.clone(),
            isa_required: k1_derived.isa_required.clone(),
            max_stack_bytes: k1_stack as u64,
            clobbers: k1_derived.clobbers.clone(),
            step_grade: None,
        };
        let k1_att = NodeReceiptAttestation::from_in_process_verified(k1_witness, &k1_binding, true)
            .expect("k1 in-process attestation");
        assert_eq!(
            k1_att.behavioral_contract_blake3(),
            Some(bcs_contract.contract_blake3.as_str())
        );

        let k1_node = LinkNode {
            impl_id: "impl_0_k1_base_scalar".to_string(),
            spec_id: None,
            contract_id: k1_derived.contract_id.clone(),
            abi_id: k1_derived.abi_id,
            artifact_blake3: Some(k1_b3),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: k1_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: k1_stack as u64,
            live_stack_bytes: k1_stack as u64,
            clobbers: k1_derived.clobbers.clone(),
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![1],
            rx_bytes: k1_code.len() as u64,
            arena_bytes: 0,
            rank: 0,
            callee_assumptions: vec![],
        };

        let (caller_code, caller_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&k1_code]);
        let caller_b3 = blake3::hash(&caller_code).to_hex().to_string();
        let make_contract_caller = |contract_hash: &str| {
            let emb = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
                callee_idx: 0,
                name: &k1_reg_rec.canonical_name,
                ssa_blake3: k1_ssa.clone(),
                code_bytes: &k1_code,
                target_offset: caller_offs[0],
                static_stack_bytes: k1_stack,
                isa_required: IsaRequirement::BaselineX86_64,
                contract_blake3: Some(contract_hash.to_string()),
            });
            assert_realizable_linked_image_geometry(&caller_code, std::slice::from_ref(&emb));
            let rec = make_genuine_linked_pcc_receipt_with_callees(
                "impl_1_contract_caller",
                &caller_code,
                64,
                None,
                vec![emb],
            );
            let witness =
                InProcessVerifiedWitness::from_linked_receipt(&rec).expect("caller witness");
            let derived = witness
                .derive_node_identity(true)
                .expect("caller derived identity");
            let binding = NodeReceiptBinding {
                impl_id: "impl_1_contract_caller".to_string(),
                contract_id: derived.contract_id.clone(),
                abi_id: derived.abi_id.clone(),
                target_fabric: derived.target_fabric,
                expected_artifact_blake3: caller_b3.clone(),
                impl_cert_blake3: derived.impl_cert_blake3.clone(),
                isa_required: derived.isa_required.clone(),
                max_stack_bytes: 64,
                clobbers: derived.clobbers.clone(),
                step_grade: None,
            };
            let att = NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                .expect("caller in-process attestation");
            let node = LinkNode {
                impl_id: "impl_1_contract_caller".to_string(),
                spec_id: None,
                contract_id: derived.contract_id,
                abi_id: derived.abi_id,
                artifact_blake3: Some(caller_b3.clone()),
                receipt_blake3: None,
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: derived.isa_required,
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: 64,
                live_stack_bytes: 16,
                clobbers: derived.clobbers,
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: vec![2],
                rx_bytes: caller_code.len() as u64,
                arena_bytes: 0,
                rank: 1,
                callee_assumptions: vec![CallSiteAssumption {
                    site_id: 0,
                    expected_contract_id: k1_derived.contract_id.clone(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: k1_stack as u64,
                    allowed_clobbers: k1_derived.clobbers.clone(),
                    step_grade: None,
                    caps: vec![],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    expected_repr_id: None,
                    caller_live_stack: 16,
                    call_overhead: 8,
                }],
            };
            (node, att)
        };

        // 1. Matching canonical `noble-pcc-contract/v1` digest (`byte_class_scanner`) ADMITS all-in-process!
        let (caller_ok_node, caller_ok_att) = make_contract_caller(&bcs_contract.contract_blake3);
        let mut m_ok = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![k1_node.clone(), caller_ok_node],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(64),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_ok);
        let admitted =
            authorize_now_with_receipts(&m_ok, &policy, &[k1_att.clone(), caller_ok_att], true)
                .expect("all-in-process contract-bound call with matching noble-pcc-contract/v1 admits");
        assert!(admitted.admitted);
        assert_eq!(
            admitted.admission_authority,
            ADMISSION_AUTHORITY_LIVE_IN_PROCESS
        );

        // 2. Mismatched `noble-pcc-contract/v1` digest (`fnv1a_hash_u8` instead of `byte_class_scanner`)
        //    MUST fail closed (`E_LINKSET_UNDECLARED_EMBEDDED_CALLEE`)!
        let (caller_bad_node, caller_bad_att) = make_contract_caller(&fnv_contract.contract_blake3);
        let mut m_bad = m_ok.clone();
        m_bad.nodes = vec![k1_node, caller_bad_node];
        rehash(&mut m_bad);
        assert_eq!(
            authorize_now_with_receipts(&m_bad, &policy, &[k1_att, caller_bad_att], true)
                .unwrap_err()
                .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // -------------------------------------------------------------------
        // Path B: All-in-process `VerifyLinkedPccReceipt` caller (`call @contract#<fnv1a_hash_u8>`)
        //         calling in-process `VerifyLeafPccReceipt` callee (`LeafKernel::Fnv1aHashU8`).
        // -------------------------------------------------------------------
        let fnv_code = hex_to_bytes(FNV1A_TEXT_HEX).expect("canonical 47-byte fnv1a_hash_u8");
        let fnv_b3 = blake3::hash(&fnv_code).to_hex().to_string();
        let fnv_leaf_rec = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &fnv_code);
        let fnv_witness =
            InProcessVerifiedWitness::from_leaf_receipt(&fnv_leaf_rec).expect("fnv leaf witness");
        let fnv_derived = fnv_witness
            .derive_node_identity(true)
            .expect("fnv leaf derived identity");
        let fnv_binding = NodeReceiptBinding {
            impl_id: "impl_0_fnv1a_leaf".to_string(),
            contract_id: fnv_derived.contract_id.clone(),
            abi_id: fnv_derived.abi_id.clone(),
            target_fabric: fnv_derived.target_fabric,
            expected_artifact_blake3: fnv_b3.clone(),
            impl_cert_blake3: fnv_derived.impl_cert_blake3.clone(),
            isa_required: fnv_derived.isa_required.clone(),
            max_stack_bytes: 0,
            clobbers: fnv_derived.clobbers.clone(),
            step_grade: None,
        };
        let fnv_att =
            NodeReceiptAttestation::from_in_process_verified(fnv_witness, &fnv_binding, true)
                .expect("fnv leaf in-process attestation");
        assert_eq!(
            fnv_att.behavioral_contract_blake3(),
            Some(fnv_contract.contract_blake3.as_str())
        );

        let fnv_node = LinkNode {
            impl_id: "impl_0_fnv1a_leaf".to_string(),
            spec_id: None,
            contract_id: fnv_derived.contract_id.clone(),
            abi_id: fnv_derived.abi_id,
            artifact_blake3: Some(fnv_b3),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: fnv_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 0,
            live_stack_bytes: 0,
            clobbers: fnv_derived.clobbers.clone(),
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![1],
            rx_bytes: fnv_code.len() as u64,
            arena_bytes: 0,
            rank: 0,
            callee_assumptions: vec![],
        };

        let (caller_fnv_code, caller_fnv_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[&fnv_code]);
        let caller_fnv_b3 = blake3::hash(&caller_fnv_code).to_hex().to_string();
        let emb_fnv_ok = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "fnv1a_hash_u8",
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::Fnv1aHashU8)
                .expect("canonical fnv1a_hash_u8 ssa"),
            code_bytes: &fnv_code,
            target_offset: caller_fnv_offs[0],
            static_stack_bytes: 0,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(fnv_contract.contract_blake3.clone()),
        });
        assert_realizable_linked_image_geometry(
            &caller_fnv_code,
            std::slice::from_ref(&emb_fnv_ok),
        );
        let caller_fnv_rec = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_fnv_contract_caller",
            &caller_fnv_code,
            64,
            None,
            vec![emb_fnv_ok],
        );
        let caller_fnv_witness =
            InProcessVerifiedWitness::from_linked_receipt(&caller_fnv_rec).expect("caller witness");
        let caller_fnv_derived = caller_fnv_witness
            .derive_node_identity(true)
            .expect("caller derived");
        let caller_fnv_binding = NodeReceiptBinding {
            impl_id: "impl_1_fnv_contract_caller".to_string(),
            contract_id: caller_fnv_derived.contract_id.clone(),
            abi_id: caller_fnv_derived.abi_id.clone(),
            target_fabric: caller_fnv_derived.target_fabric,
            expected_artifact_blake3: caller_fnv_b3.clone(),
            impl_cert_blake3: caller_fnv_derived.impl_cert_blake3.clone(),
            isa_required: caller_fnv_derived.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: caller_fnv_derived.clobbers.clone(),
            step_grade: None,
        };
        let caller_fnv_att = NodeReceiptAttestation::from_in_process_verified(
            caller_fnv_witness,
            &caller_fnv_binding,
            true,
        )
        .expect("caller fnv attestation");
        let caller_fnv_node = LinkNode {
            impl_id: "impl_1_fnv_contract_caller".to_string(),
            spec_id: None,
            contract_id: caller_fnv_derived.contract_id,
            abi_id: caller_fnv_derived.abi_id,
            artifact_blake3: Some(caller_fnv_b3.clone()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: caller_fnv_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 64,
            live_stack_bytes: 16,
            clobbers: caller_fnv_derived.clobbers,
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![2],
            rx_bytes: caller_fnv_code.len() as u64,
            arena_bytes: 0,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: fnv_derived.contract_id,
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: 0,
                allowed_clobbers: fnv_derived.clobbers,
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: 16,
                call_overhead: 8,
            }],
        };

        let mut m_fnv = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![fnv_node.clone(), caller_fnv_node.clone()],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(64),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_fnv);
        let admitted_fnv = authorize_now_with_receipts(
            &m_fnv,
            &policy,
            &[fnv_att.clone(), caller_fnv_att],
            true,
        )
        .expect("all-in-process contract-bound call to canonical VerifyLeafPccReceipt admits");
        assert!(admitted_fnv.admitted);
        assert_eq!(
            admitted_fnv.admission_authority,
            ADMISSION_AUTHORITY_LIVE_IN_PROCESS
        );

        // Negative control on Path B: wrong `noble-pcc-contract/v1` digest (`byte_class_scanner`)
        // against `LeafKernel::Fnv1aHashU8` MUST fail closed (`E_LINKSET_UNDECLARED_EMBEDDED_CALLEE`)!
        let emb_fnv_wrong = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "fnv1a_hash_u8",
            ssa_blake3: canonical_builtin_ssa_for_leaf(LeafKernel::Fnv1aHashU8)
                .expect("canonical fnv1a_hash_u8 ssa"),
            code_bytes: &fnv_code,
            target_offset: caller_fnv_offs[0],
            static_stack_bytes: 0,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(bcs_contract.contract_blake3.clone()),
        });
        let caller_fnv_wrong_rec = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_fnv_contract_caller",
            &caller_fnv_code,
            64,
            None,
            vec![emb_fnv_wrong],
        );
        let caller_fnv_wrong_witness =
            InProcessVerifiedWitness::from_linked_receipt(&caller_fnv_wrong_rec)
                .expect("wrong caller witness");
        let caller_fnv_wrong_derived = caller_fnv_wrong_witness
            .derive_node_identity(true)
            .expect("wrong caller derived");
        let caller_fnv_wrong_binding = NodeReceiptBinding {
            impl_id: "impl_1_fnv_contract_caller".to_string(),
            contract_id: caller_fnv_wrong_derived.contract_id.clone(),
            abi_id: caller_fnv_wrong_derived.abi_id.clone(),
            target_fabric: caller_fnv_wrong_derived.target_fabric,
            expected_artifact_blake3: caller_fnv_b3,
            impl_cert_blake3: caller_fnv_wrong_derived.impl_cert_blake3.clone(),
            isa_required: caller_fnv_wrong_derived.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: caller_fnv_wrong_derived.clobbers.clone(),
            step_grade: None,
        };
        let caller_fnv_wrong_att = NodeReceiptAttestation::from_in_process_verified(
            caller_fnv_wrong_witness,
            &caller_fnv_wrong_binding,
            true,
        )
        .expect("wrong caller attestation");
        let mut caller_fnv_wrong_node = caller_fnv_node;
        caller_fnv_wrong_node.contract_id = caller_fnv_wrong_derived.contract_id;
        caller_fnv_wrong_node.abi_id = caller_fnv_wrong_derived.abi_id;
        let mut m_fnv_wrong = m_fnv;
        m_fnv_wrong.nodes = vec![fnv_node, caller_fnv_wrong_node];
        rehash(&mut m_fnv_wrong);
        assert_eq!(
            authorize_now_with_receipts(
                &m_fnv_wrong,
                &policy,
                &[fnv_att, caller_fnv_wrong_att],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );

        // Negative control on Path C: an in-process callee with `behavioral_contract_blake3 == None`
        // (arbitrary non-contract kernel) MUST NOT match a `contract_blake3` equal to its
        // `noble-linkset-receipt-contract/v1` `contract_id`!
        let user_callee_code = LEAF_CODE_BYTES;
        let user_callee_b3 = blake3::hash(user_callee_code).to_hex().to_string();
        let user_callee_rec = make_genuine_linked_pcc_receipt_with_callees(
            "impl_0_user_non_contract",
            user_callee_code,
            64,
            None,
            vec![],
        );
        let user_callee_witness = InProcessVerifiedWitness::from_linked_receipt(&user_callee_rec)
            .expect("user callee witness");
        let user_callee_derived = user_callee_witness
            .derive_node_identity(true)
            .expect("user callee derived");
        let user_callee_binding = NodeReceiptBinding {
            impl_id: "impl_0_user_non_contract".to_string(),
            contract_id: user_callee_derived.contract_id.clone(),
            abi_id: user_callee_derived.abi_id.clone(),
            target_fabric: user_callee_derived.target_fabric,
            expected_artifact_blake3: user_callee_b3.clone(),
            impl_cert_blake3: user_callee_derived.impl_cert_blake3.clone(),
            isa_required: user_callee_derived.isa_required.clone(),
            max_stack_bytes: 64,
            clobbers: user_callee_derived.clobbers.clone(),
            step_grade: None,
        };
        let user_callee_att = NodeReceiptAttestation::from_in_process_verified(
            user_callee_witness,
            &user_callee_binding,
            true,
        )
        .expect("user callee attestation");
        assert_eq!(user_callee_att.behavioral_contract_blake3(), None);
        let user_callee_node = LinkNode {
            impl_id: "impl_0_user_non_contract".to_string(),
            spec_id: None,
            contract_id: user_callee_derived.contract_id.clone(),
            abi_id: user_callee_derived.abi_id,
            artifact_blake3: Some(user_callee_b3),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: user_callee_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 64,
            live_stack_bytes: 16,
            clobbers: user_callee_derived.clobbers.clone(),
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![1],
            rx_bytes: user_callee_code.len() as u64,
            arena_bytes: 0,
            rank: 0,
            callee_assumptions: vec![],
        };
        let (user_caller_code, user_caller_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[user_callee_code]);
        let user_caller_b3 = blake3::hash(&user_caller_code).to_hex().to_string();
        let emb_user_domain_confused = make_linked_callee_info_from_spec(LinkedCalleeFixtureSpec {
            callee_idx: 0,
            name: "impl_0_user_non_contract",
            ssa_blake3: user_callee_att.ssa_blake3().to_string(),
            code_bytes: user_callee_code,
            target_offset: user_caller_offs[0],
            static_stack_bytes: 64,
            isa_required: IsaRequirement::BaselineX86_64,
            contract_blake3: Some(user_callee_derived.contract_id.clone()),
        });
        let user_caller_rec = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_user_caller",
            &user_caller_code,
            128,
            None,
            vec![emb_user_domain_confused],
        );
        let user_caller_witness = InProcessVerifiedWitness::from_linked_receipt(&user_caller_rec)
            .expect("user caller witness");
        let user_caller_derived = user_caller_witness
            .derive_node_identity(true)
            .expect("user caller derived");
        let user_caller_binding = NodeReceiptBinding {
            impl_id: "impl_1_user_caller".to_string(),
            contract_id: user_caller_derived.contract_id.clone(),
            abi_id: user_caller_derived.abi_id.clone(),
            target_fabric: user_caller_derived.target_fabric,
            expected_artifact_blake3: user_caller_b3.clone(),
            impl_cert_blake3: user_caller_derived.impl_cert_blake3.clone(),
            isa_required: user_caller_derived.isa_required.clone(),
            max_stack_bytes: 128,
            clobbers: user_caller_derived.clobbers.clone(),
            step_grade: None,
        };
        let user_caller_att = NodeReceiptAttestation::from_in_process_verified(
            user_caller_witness,
            &user_caller_binding,
            true,
        )
        .expect("user caller attestation");
        let user_caller_node = LinkNode {
            impl_id: "impl_1_user_caller".to_string(),
            spec_id: None,
            contract_id: user_caller_derived.contract_id,
            abi_id: user_caller_derived.abi_id,
            artifact_blake3: Some(user_caller_b3),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: user_caller_derived.isa_required,
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 128,
            live_stack_bytes: 16,
            clobbers: user_caller_derived.clobbers,
            step_grade: None,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![2],
            rx_bytes: user_caller_code.len() as u64,
            arena_bytes: 0,
            rank: 1,
            callee_assumptions: vec![CallSiteAssumption {
                site_id: 0,
                expected_contract_id: user_callee_derived.contract_id,
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: 64,
                allowed_clobbers: user_callee_derived.clobbers,
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: 16,
                call_overhead: 8,
            }],
        };
        let mut m_user_domain_confused = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 1,
            nodes: vec![user_callee_node, user_caller_node],
            edges: vec![LinkEdge {
                caller_idx: 1,
                site_id: 0,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            }],
            rx_page_budget: 2,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 4,
            root_max_stack_bytes: Some(128),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_user_domain_confused);
        assert_eq!(
            authorize_now_with_receipts(
                &m_user_domain_confused,
                &policy,
                &[user_callee_att, user_caller_att],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_UNDECLARED_EMBEDDED_CALLEE
        );
    }

    #[test]
    fn r23_p1_1_call_site_bijection_rejects_swapped_sites_count_mismatch_and_revoked_site() {
        let code_a = LEAF_CODE_BYTES;
        let code_b = GET_CODE_BYTES;
        let (caller_code, caller_offs) =
            assemble_linked_image_bytes(ROOT_CODE_BYTES, &[code_a, code_b]);

        let rec_a = make_genuine_linked_pcc_receipt_with_callees(
            "impl_0_site_callee_a",
            code_a,
            32,
            Some(16),
            vec![],
        );
        let rec_b = make_genuine_linked_pcc_receipt_with_callees(
            "impl_1_site_callee_b",
            code_b,
            32,
            Some(16),
            vec![],
        );

        let mk_in_proc_node =
            |impl_id: &str, rec: &VerifyLinkedPccReceipt, code: &[u8], page: u64, rank: u64| {
                let code_b3 = blake3::hash(code).to_hex().to_string();
                let witness =
                    InProcessVerifiedWitness::from_linked_receipt(rec).expect("linked witness");
                let derived = witness
                    .derive_node_identity(true)
                    .expect("linked derived identity");
                let binding = NodeReceiptBinding {
                    impl_id: impl_id.to_string(),
                    contract_id: derived.contract_id.clone(),
                    abi_id: derived.abi_id.clone(),
                    target_fabric: derived.target_fabric,
                    expected_artifact_blake3: code_b3.clone(),
                    impl_cert_blake3: derived.impl_cert_blake3.clone(),
                    isa_required: derived.isa_required.clone(),
                    max_stack_bytes: rec.static_stack_bound_bytes as u64,
                    clobbers: derived.clobbers.clone(),
                    step_grade: if rec.callees.is_empty() {
                        rec.static_step_bound
                    } else {
                        None
                    },
                };
                let att = NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                    .expect("in-process attestation");
                let node = LinkNode {
                    impl_id: impl_id.to_string(),
                    spec_id: None,
                    contract_id: derived.contract_id,
                    abi_id: derived.abi_id,
                    artifact_blake3: Some(code_b3),
                    receipt_blake3: None,
                    target_fabric: TargetFabric::X86_64,
                    tier: VerifyTier::T1NativeBytes,
                    isa_required: derived.isa_required,
                    checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                    max_stack_bytes: rec.static_stack_bound_bytes as u64,
                    live_stack_bytes: 16,
                    clobbers: derived.clobbers,
                    step_grade: if rec.callees.is_empty() {
                        rec.static_step_bound
                    } else {
                        None
                    },
                    caps: vec![],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    repr_id: None,
                    repr_descriptor: None,
                    rx_pages: vec![page],
                    rx_bytes: code.len() as u64,
                    arena_bytes: 0,
                    rank,
                    callee_assumptions: vec![],
                };
                (node, att)
            };

        let (node_a, att_a) = mk_in_proc_node("impl_0_site_callee_a", &rec_a, code_a, 1, 0);
        let (node_b, att_b) = mk_in_proc_node("impl_1_site_callee_b", &rec_b, code_b, 2, 0);

        let emb_a = make_linked_callee_info_for_code(
            0,
            "impl_0_site_callee_a",
            code_a,
            caller_offs[0],
            32,
            IsaRequirement::BaselineX86_64,
            None,
        );
        let emb_b = make_linked_callee_info_for_code(
            1,
            "impl_1_site_callee_b",
            code_b,
            caller_offs[1],
            32,
            IsaRequirement::BaselineX86_64,
            None,
        );
        assert_realizable_linked_image_geometry(&caller_code, &[emb_a.clone(), emb_b.clone()]);
        // Receipt proves `site_0 -> A, site_1 -> B`.
        let caller_rec = make_genuine_linked_pcc_receipt_with_callees(
            "impl_2_site_caller",
            &caller_code,
            96,
            None,
            vec![emb_a, emb_b],
        );
        let (mut node_caller, att_caller) =
            mk_in_proc_node("impl_2_site_caller", &caller_rec, &caller_code, 3, 1);
        assert_eq!(att_caller.verified_call_sites().len(), 2);
        assert_eq!(att_caller.verified_call_sites()[0].site_id, "site_0");
        assert_eq!(
            att_caller.verified_call_sites()[0].callee_fn,
            "impl_0_site_callee_a"
        );
        assert_eq!(att_caller.verified_call_sites()[1].site_id, "site_1");
        assert_eq!(
            att_caller.verified_call_sites()[1].callee_fn,
            "impl_1_site_callee_b"
        );

        let mk_site_assumption = |site_id: u64, callee: &LinkNode| CallSiteAssumption {
            site_id,
            expected_contract_id: callee.contract_id.clone(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: callee.max_stack_bytes,
            allowed_clobbers: callee.clobbers.clone(),
            step_grade: callee.step_grade,
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: 16,
            call_overhead: 8,
        };

        let policy = default_policy();

        // 1. Exact matching site order (`site_0 -> A, site_1 -> B`) -> ADMITS!
        node_caller.callee_assumptions = vec![
            mk_site_assumption(0, &node_a),
            mk_site_assumption(1, &node_b),
        ];
        let mut m_ok = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 2,
            nodes: vec![node_a.clone(), node_b.clone(), node_caller.clone()],
            edges: vec![
                LinkEdge {
                    caller_idx: 2,
                    site_id: 0,
                    callee_idx: 0,
                    state_token: None,
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 2,
                    site_id: 1,
                    callee_idx: 1,
                    state_token: None,
                    subsumption_blake3: None,
                },
            ],
            rx_page_budget: 3,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 8,
            root_max_stack_bytes: Some(96),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        rehash(&mut m_ok);
        let ok = authorize_now_with_receipts(
            &m_ok,
            &policy,
            &[att_a.clone(), att_b.clone(), att_caller.clone()],
            true,
        )
        .expect("matching site_0->A, site_1->B must admit");
        assert!(ok.admitted);

        // 2. Swapped call sites (`site_0 -> B, site_1 -> A` vs receipt `site_0 -> A, site_1 -> B`)
        //    MUST FAIL CLOSED with `E_LINKSET_CALL_SITE_MISMATCH`!
        let mut node_caller_swapped = node_caller;
        node_caller_swapped.callee_assumptions = vec![
            mk_site_assumption(0, &node_b),
            mk_site_assumption(1, &node_a),
        ];
        let mut m_swapped = m_ok.clone();
        m_swapped.nodes = vec![node_a, node_b, node_caller_swapped];
        m_swapped.edges = vec![
            LinkEdge {
                caller_idx: 2,
                site_id: 0,
                callee_idx: 1,
                state_token: None,
                subsumption_blake3: None,
            },
            LinkEdge {
                caller_idx: 2,
                site_id: 1,
                callee_idx: 0,
                state_token: None,
                subsumption_blake3: None,
            },
        ];
        rehash(&mut m_swapped);
        assert_eq!(
            authorize_now_with_receipts(
                &m_swapped,
                &policy,
                &[att_a.clone(), att_b.clone(), att_caller.clone()],
                true,
            )
            .unwrap_err()
            .code,
            E_LINKSET_CALL_SITE_MISMATCH
        );

        // 3. Stripping `call_sites` on a receipt with non-empty `callees` MUST fail closed!
        let mut stripped_rec = caller_rec;
        stripped_rec.call_sites.clear();
        let stripped_witness = InProcessVerifiedWitness::from_linked_receipt(&stripped_rec)
            .expect("serialize stripped receipt");
        assert_eq!(
            stripped_witness.derive_node_identity(true).unwrap_err().code,
            E_LINKSET_CALL_SITE_COUNT_MISMATCH
        );

        // 4. Revocation check catches revoked `callee_ssa_blake3` on `verified_call_sites`!
        let mut rev_policy = policy;
        rev_policy.revoked_impls.push(rec_b.ssa_blake3);
        assert_eq!(
            authorize_now_with_receipts(&m_ok, &rev_policy, &[att_a, att_b, att_caller], true)
                .unwrap_err()
                .code,
            E_LINKSET_REVOKED_CERT
        );
    }

    #[test]
    fn r22_p0_1_store_world_receipt_requires_ssa_blake3_for_ssa_and_unknown_programs() {
        let code = LEAF_CODE_BYTES;
        let raw_b3 = blake3::hash(code).to_hex().to_string();
        let mk_sw = |program: &str, ssa_blake3: Option<String>| VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            program: program.to_string(),
            fn_name: "sw_probe".to_string(),
            ssa_blake3,
            stmt_blake3: blake3_domain("noble-test-sw-stmt/v1", program.as_bytes()),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: blake3_domain("noble-test-sw-elf/v1", program.as_bytes()),
            extraction_mode: Some(crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol),
            caller_len: code.len(),
            linked_text_len: code.len(),
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(code),
            raw_linked_text_blake3: raw_b3.clone(),
            verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(code),
            vaddr_start: 0x20_8000,
            vaddr_end: 0x20_8000 + code.len() as u64,
            callees: vec![],
            call_sites: vec![],
            transitive_isa_required: vec![],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 40,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 15,
                    nanoda_declarations_checked: 48,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 8,
                    exported_bytes: 1024,
                    export_blake3: blake3_domain("noble-test-sw-exp/v1", program.as_bytes()),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 90,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: vec![],
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. `ssa:` program with `ssa_blake3: None` MUST fail closed with `E_LINKSET_MISSING_SSA_BLAKE3`.
        let w_ssa_none = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "ssa:custom_tx",
            None,
        ))
        .expect("serialize ssa none receipt");
        assert_eq!(
            w_ssa_none.derive_node_identity(true).unwrap_err().code,
            E_LINKSET_MISSING_SSA_BLAKE3
        );

        // 2. Unrecognized non-builtin program with `ssa_blake3: None` MUST fail closed with `E_LINKSET_MISSING_SSA_BLAKE3`.
        let w_unknown_none = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "unrecognized_sw_prog",
            None,
        ))
        .expect("serialize unknown none receipt");
        assert_eq!(
            w_unknown_none.derive_node_identity(true).unwrap_err().code,
            E_LINKSET_MISSING_SSA_BLAKE3
        );

        // 3. Non-canonical CLI alias (`wire-echo-be`) with `ssa_blake3: None` MUST also fail closed.
        let w_alias_none = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "wire-echo-be",
            None,
        ))
        .expect("serialize alias none receipt");
        assert_eq!(
            w_alias_none.derive_node_identity(true).unwrap_err().code,
            E_LINKSET_MISSING_SSA_BLAKE3
        );

        // 4. Canonical allowlisted built-in `wire_echo_be` with `ssa_blake3: None` succeeds!
        let w_builtin = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "wire_echo_be",
            None,
        ))
        .expect("serialize builtin receipt");
        w_builtin
            .derive_node_identity(true)
            .expect("canonical built-in wire_echo_be allows fallback spec derivation");

        // 5. `ssa:` program WITH explicit non-placeholder 64-hex `ssa_blake3` succeeds!
        let w_ssa_some = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "ssa:custom_tx",
            Some(blake3_domain("noble-test-sw-ssa/v1", b"custom_tx")),
        ))
        .expect("serialize ssa some receipt");
        w_ssa_some
            .derive_node_identity(true)
            .expect("ssa: program with explicit non-placeholder ssa_blake3 succeeds");

        // 6. R22 whitespace-trimmed digest residual: `" " + valid_64_hex` MUST fail closed!
        let padded_ssa = format!(" {}", blake3_domain("noble-test-sw-ssa/v1", b"custom_tx"));
        let w_ssa_padded = InProcessVerifiedWitness::from_store_world_receipt(&mk_sw(
            "ssa:custom_tx",
            Some(padded_ssa),
        ))
        .expect("serialize padded ssa receipt");
        assert_eq!(
            w_ssa_padded.derive_node_identity(true).unwrap_err().code,
            E_LINKSET_UNVERIFIED_RECEIPT
        );
    }

    #[test]
    fn r24_p2_1_rejects_sparse_out_of_order_and_duplicate_call_site_ordinals() {
        let code_a = blake3_domain("noble-r24-p2-1-code/v1", b"callee_a");
        let ssa_a = blake3_domain("noble-r24-p2-1-ssa/v1", b"callee_a");
        let code_b = blake3_domain("noble-r24-p2-1-code/v1", b"callee_b");
        let ssa_b = blake3_domain("noble-r24-p2-1-ssa/v1", b"callee_b");
        let embedded = vec![
            VerifiedEmbeddedCallee {
                fn_name: "callee_a".to_string(),
                code_blake3: code_a.clone(),
                text_blake3: blake3_domain("noble-r24-p2-1-text/v1", b"callee_a"),
                ssa_blake3: ssa_a.clone(),
                contract_blake3: None,
                text_offset: Some(64),
                text_size_bytes: Some(47),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 47,
                }],
            },
            VerifiedEmbeddedCallee {
                fn_name: "callee_b".to_string(),
                code_blake3: code_b.clone(),
                text_blake3: blake3_domain("noble-r24-p2-1-text/v1", b"callee_b"),
                ssa_blake3: ssa_b.clone(),
                contract_blake3: None,
                text_offset: Some(128),
                text_size_bytes: Some(134),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 134,
                }],
            },
        ];

        let mk_site = |site_id: &str, callee_index: usize| {
            let (fn_name, code_h, ssa_h) = if callee_index == 0 {
                ("callee_a", &code_a, &ssa_a)
            } else {
                ("callee_b", &code_b, &ssa_b)
            };
            VerifiedCallSiteInfo {
                site_id: site_id.to_string(),
                callee_index,
                callee_fn: fn_name.to_string(),
                callee_code_blake3: code_h.clone(),
                callee_ssa_blake3: ssa_h.clone(),
                callee_contract_blake3: None,
            }
        };

        // Sequential `site_0`, `site_1` passes cleanly!
        let ok = validate_receipt_call_sites(
            "linked PCC receipt",
            "caller",
            &[mk_site("site_0", 0), mk_site("site_1", 1)],
            &embedded,
            true,
        )
        .expect("exact sequential site_0, site_1 must pass");
        assert_eq!(ok.len(), 2);

        // Sparse (`site_0`, `site_2`), out-of-order (`site_1`, `site_0`), duplicate (`site_0`, `site_0`),
        // and non-canonical (`site_00`, `site_1`) MUST ALL fail closed with `E_LINKSET_INVALID_CALL_SITE_ORDINAL`!
        let bad_cases = [
            ("sparse", vec![mk_site("site_0", 0), mk_site("site_2", 1)]),
            ("out_of_order", vec![mk_site("site_1", 1), mk_site("site_0", 0)]),
            ("duplicate", vec![mk_site("site_0", 0), mk_site("site_0", 1)]),
            ("leading_zero", vec![mk_site("site_00", 0), mk_site("site_1", 1)]),
            ("offset_start", vec![mk_site("site_1", 0), mk_site("site_2", 1)]),
        ];
        for (label, sites) in bad_cases {
            let err = validate_receipt_call_sites(
                "linked PCC receipt",
                "caller",
                &sites,
                &embedded,
                true,
            )
            .expect_err("non-sequential call site ordinal must fail closed");
            assert_eq!(
                err.code, E_LINKSET_INVALID_CALL_SITE_ORDINAL,
                "expected E_LINKSET_INVALID_CALL_SITE_ORDINAL for case `{label}`"
            );
        }
    }

    #[test]
    fn r25_p2_1_rejects_invalid_embedded_child_geometry_slice_hash_and_overlap() {
        let child_a = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let child_b = [0x48u8, 0x31, 0xc0, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let caller_stub = [0x53u8, 0x48, 0x83, 0xec, 0x10, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3];
        let (linked_bytes, offs) =
            assemble_linked_image_bytes(&caller_stub, &[&child_a, &child_b]);
        let off_a = offs[0];
        let off_b = offs[1];

        let raw_a = blake3::hash(&child_a).to_hex().to_string();
        let dom_a = hash_pcc_text_bytes(&child_a);
        let ssa_a = blake3_domain("noble-r25-p2-1-ssa/v1", b"child_a");

        let raw_b = blake3::hash(&child_b).to_hex().to_string();
        let dom_b = hash_pcc_text_bytes(&child_b);
        let ssa_b = blake3_domain("noble-r25-p2-1-ssa/v1", b"child_b");

        let mk_linked_callee = |idx: usize,
                                name: &str,
                                ssa: &str,
                                raw: &str,
                                dom: &str,
                                target_offset: usize,
                                byte_len: usize| {
            crate::pcc_linked::VerifiedLinkedCalleeInfo {
                callee_idx: idx,
                name: name.to_string(),
                depth: 1,
                ssa_blake3: ssa.to_string(),
                raw_text_blake3: raw.to_string(),
                text_blake3: dom.to_string(),
                target_offset,
                byte_len,
                arity: 1,
                static_stack_bytes: 0,
                contract_blake3: None,
                contract_max_stack_bytes: None,
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: IsaRequirement::BaselineX86_64,
                body_subranges: vec![noble_ssa::nssa_call_ir::CodeBodySubrange {
                    start_offset: 0,
                    end_offset: byte_len as u64,
                }],
            }
        };

        let mk_linked_receipt = |callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo>| {
            let call_sites: Vec<VerifiedCallSiteInfo> = callees
                .iter()
                .enumerate()
                .map(|(i, c)| VerifiedCallSiteInfo {
                    site_id: format!("site_{i}"),
                    callee_index: i,
                    callee_fn: c.name.clone(),
                    callee_code_blake3: c.raw_text_blake3.clone(),
                    callee_ssa_blake3: c.ssa_blake3.clone(),
                    callee_contract_blake3: None,
                })
                .collect();
            VerifyLinkedPccReceipt {
                schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                fn_name: "r25_parent".to_string(),
                depth: 2,
                ssa_blake3: blake3_domain("noble-r25-p2-1-ssa/v1", b"parent"),
                stmt_blake3: blake3_domain("noble-r25-p2-1-stmt/v1", b"parent"),
                semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
                caller_len: caller_stub.len(),
                linked_text_len: linked_bytes.len(),
                frame_bytes: 16,
                static_stack_bound_bytes: 24,
                linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
                raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
                vaddr_start: Some(0x20_0000),
                vaddr_end: Some(0x20_0000 + linked_bytes.len() as u64),
                static_step_bound: Some(32),
                callees,
                call_sites,
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 25,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                    nanoda_passed: true,
                    nanoda_ms: 10,
                    nanoda_declarations_checked: 64,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 5,
                    exported_bytes: 2048,
                    export_blake3: blake3_domain("noble-r25-p2-1-exp/v1", b"parent"),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 20,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                }),
                registered_in_store: false,
                registered_lean_module: None,
                store_index_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            }
        };

        // 0. Physically realizable embedded geometry passes cleanly in production!
        let valid_callees = vec![
            mk_linked_callee(0, "child_a", &ssa_a, &raw_a, &dom_a, off_a, child_a.len()),
            mk_linked_callee(1, "child_b", &ssa_b, &raw_b, &dom_b, off_b, child_b.len()),
        ];
        verify_pcc_receipt_value(&serde_json::to_value(mk_linked_receipt(valid_callees)).unwrap(), true)
            .expect("physically realizable linked receipt must pass production geometry check");

        // 1. Out-of-bounds embedded offset -> `E_LINKSET_INVALID_EMBEDDED_GEOMETRY`!
        let oob_callees = vec![mk_linked_callee(
            0,
            "child_a",
            &ssa_a,
            &raw_a,
            &dom_a,
            linked_bytes.len(),
            child_a.len(),
        )];
        let err_oob = verify_pcc_receipt_value(
            &serde_json::to_value(mk_linked_receipt(oob_callees)).unwrap(),
            true,
        )
        .expect_err("out-of-bounds embedded callee must fail closed");
        assert_eq!(err_oob.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY);

        // 2. Mismatched embedded slice hash (pointing child_a metadata at child_b's bytes) ->
        //    `E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH`!
        let bad_hash_callees = vec![mk_linked_callee(
            0,
            "child_a",
            &ssa_a,
            &raw_a,
            &dom_a,
            off_b,
            child_b.len(),
        )];
        let err_hash = verify_pcc_receipt_value(
            &serde_json::to_value(mk_linked_receipt(bad_hash_callees)).unwrap(),
            true,
        )
        .expect_err("mismatched embedded slice hash must fail closed");
        assert_eq!(err_hash.code, E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH);

        // 3. Overlapping embedded callees (two callees aliasing the exact same slice `[off_a..off_a+8)`) ->
        //    `E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES`!
        let overlap_callees = vec![
            mk_linked_callee(0, "child_a", &ssa_a, &raw_a, &dom_a, off_a, child_a.len()),
            mk_linked_callee(1, "child_a_dup", &ssa_a, &raw_a, &dom_a, off_a, child_a.len()),
        ];
        let err_overlap = verify_pcc_receipt_value(
            &serde_json::to_value(mk_linked_receipt(overlap_callees)).unwrap(),
            true,
        )
        .expect_err("overlapping embedded callees must fail closed");
        assert_eq!(err_overlap.code, E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES);

        // 3b. R26 P2 #2: overlapping embedded callees with intentionally mismatched hashes MUST
        //     still fail with `E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES` (proving sort + overlap
        //     rejection executes BEFORE per-child BLAKE3 hashing!).
        let overlap_mismatched_hash_callees = vec![
            mk_linked_callee(0, "child_a", &ssa_a, &raw_b, &dom_b, off_a, child_a.len()),
            mk_linked_callee(
                1,
                "child_a_overlap",
                &ssa_a,
                &raw_b,
                &dom_b,
                off_a + 2,
                child_a.len() - 2,
            ),
        ];
        let err_overlap_before_hash = verify_pcc_receipt_value(
            &serde_json::to_value(mk_linked_receipt(overlap_mismatched_hash_callees)).unwrap(),
            true,
        )
        .expect_err("overlapping embedded callees must reject before hashing");
        assert_eq!(
            err_overlap_before_hash.code,
            E_LINKSET_OVERLAPPING_EMBEDDED_CALLEES
        );

        // 4. StoreWorld receipt also enforces production embedded geometry (`E_LINKSET_INVALID_EMBEDDED_GEOMETRY`
        //    and `E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH`)!
        let mk_sw_receipt = |target_offset: usize, byte_len: usize, raw: &str, dom: &str| {
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                program: "ssa:r25_sw_geom".to_string(),
                fn_name: "r25_sw_geom".to_string(),
                ssa_blake3: Some(blake3_domain("noble-r25-p2-1-ssa/v1", b"sw_parent")),
                stmt_blake3: blake3_domain("noble-r25-p2-1-stmt/v1", b"sw_parent"),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: blake3_domain("noble-r25-p2-1-elf/v1", b"sw_parent"),
                extraction_mode: Some(
                    crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol,
                ),
                caller_len: caller_stub.len(),
                linked_text_len: linked_bytes.len(),
                frame_bytes: 96,
                static_stack_bound_bytes: 104,
                linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
                raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
                vaddr_start: 0x20_8000,
                vaddr_end: 0x20_8000 + linked_bytes.len() as u64,
                callees: vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                    callee_idx: 0,
                    name: "child_a".to_string(),
                    builtin_kind: None,
                    ssa_blake3: ssa_a.clone(),
                    raw_text_blake3: raw.to_string(),
                    text_blake3: dom.to_string(),
                    target_offset,
                    byte_len,
                    arity: 1,
                    static_stack_bytes: 0,
                    isa_required: vec![],
                    body_subranges: vec![crate::pcc_store_world::CodeBodySubrange {
                        start_offset: 0,
                        end_offset: byte_len as u64,
                    }],
                }],
                call_sites: vec![VerifiedCallSiteInfo {
                    site_id: "site_0".to_string(),
                    callee_index: 0,
                    callee_fn: "child_a".to_string(),
                    callee_code_blake3: raw.to_string(),
                    callee_ssa_blake3: ssa_a.clone(),
                    callee_contract_blake3: None,
                }],
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 25,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 10,
                        nanoda_declarations_checked: 64,
                        nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                        leanexport_ms: 5,
                        exported_bytes: 2048,
                        export_blake3: blake3_domain("noble-r25-p2-1-exp/v1", b"sw_parent"),
                        export_format_version: "3.1.2".to_string(),
                        axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 20,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: vec![],
                    },
                ),
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        verify_pcc_receipt_value(
            &serde_json::to_value(mk_sw_receipt(off_a, child_a.len(), &raw_a, &dom_a)).unwrap(),
            true,
        )
        .expect("realizable StoreWorld receipt must pass production geometry check");

        let err_sw_oob = verify_pcc_receipt_value(
            &serde_json::to_value(mk_sw_receipt(9999, child_a.len(), &raw_a, &dom_a)).unwrap(),
            true,
        )
        .expect_err("StoreWorld out-of-bounds embedded callee must fail closed");
        assert_eq!(err_sw_oob.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY);

        let err_sw_hash = verify_pcc_receipt_value(
            &serde_json::to_value(mk_sw_receipt(off_b, child_b.len(), &raw_a, &dom_a)).unwrap(),
            true,
        )
        .expect_err("StoreWorld mismatched embedded slice hash must fail closed");
        assert_eq!(err_sw_hash.code, E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH);
    }

    #[test]
    fn r30_p2_a_rejects_empty_overlapping_and_oob_body_subranges_for_linked_and_store_world() {
        let caller_stub = vec![0x90u8; 32];
        let child_bytes = vec![0x41u8; 48];
        let mut linked_bytes = Vec::new();
        linked_bytes.extend_from_slice(&caller_stub);
        let child_off = linked_bytes.len();
        linked_bytes.extend_from_slice(&child_bytes);

        let raw_child = blake3::hash(&child_bytes).to_hex().to_string();
        let dom_child = hash_pcc_text_bytes(&child_bytes);
        let ssa_child = blake3_domain("noble-r30-p2-a-ssa/v1", b"child");

        let mk_linked = |subranges: Vec<CodeBodySubrange>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            fn_name: "r30_linked_subrange_parent".to_string(),
            depth: 2,
            ssa_blake3: blake3_domain("noble-r30-p2-a-ssa/v1", b"linked_parent"),
            stmt_blake3: blake3_domain("noble-r30-p2-a-stmt/v1", b"linked_parent"),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: caller_stub.len(),
            linked_text_len: linked_bytes.len(),
            frame_bytes: 32,
            static_stack_bound_bytes: 40,
            linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
            raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
            verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
            vaddr_start: Some(0x20_9000),
            vaddr_end: Some(0x20_9000 + linked_bytes.len() as u64),
            static_step_bound: Some(64),
            callees: vec![crate::pcc_linked::VerifiedLinkedCalleeInfo {
                callee_idx: 0,
                name: "child_sub".to_string(),
                depth: 1,
                ssa_blake3: ssa_child.clone(),
                raw_text_blake3: raw_child.clone(),
                text_blake3: dom_child.clone(),
                target_offset: child_off,
                byte_len: child_bytes.len(),
                arity: 1,
                static_stack_bytes: 0,
                contract_blake3: None,
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: IsaRequirement::BaselineX86_64,
                contract_max_stack_bytes: None,
                body_subranges: subranges,
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "child_sub".to_string(),
                callee_code_blake3: raw_child.clone(),
                callee_ssa_blake3: ssa_child.clone(),
                callee_contract_blake3: None,
            }],
            transitive_isa_required: vec![],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 15,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 10,
                nanoda_declarations_checked: 64,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 20,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 5,
                exported_bytes: 2048,
                export_blake3: blake3_domain("noble-r30-p2-a-exp/v1", b"linked_parent"),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let mk_sw = |subranges: Vec<CodeBodySubrange>| VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            program: "ssa:r30_sw_subrange_parent".to_string(),
            fn_name: "r30_sw_subrange_parent".to_string(),
            ssa_blake3: Some(blake3_domain("noble-r30-p2-a-ssa/v1", b"sw_parent")),
            stmt_blake3: blake3_domain("noble-r30-p2-a-stmt/v1", b"sw_parent"),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: blake3_domain("noble-r30-p2-a-elf/v1", b"sw_parent"),
            extraction_mode: Some(crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol),
            caller_len: caller_stub.len(),
            linked_text_len: linked_bytes.len(),
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
            raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
            verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
            vaddr_start: 0x20_a000,
            vaddr_end: 0x20_a000 + linked_bytes.len() as u64,
            callees: vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "child_sub".to_string(),
                builtin_kind: None,
                ssa_blake3: ssa_child.clone(),
                raw_text_blake3: raw_child.clone(),
                text_blake3: dom_child.clone(),
                target_offset: child_off,
                byte_len: child_bytes.len(),
                arity: 1,
                static_stack_bytes: 0,
                isa_required: vec![],
                body_subranges: subranges,
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "child_sub".to_string(),
                callee_code_blake3: raw_child.clone(),
                callee_ssa_blake3: ssa_child.clone(),
                callee_contract_blake3: None,
            }],
            transitive_isa_required: vec![],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 15,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 10,
                    nanoda_declarations_checked: 64,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 5,
                    exported_bytes: 2048,
                    export_blake3: blake3_domain("noble-r30-p2-a-exp/v1", b"sw_parent"),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 20,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: vec![],
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let valid_sub = vec![
            CodeBodySubrange {
                start_offset: 0,
                end_offset: 16,
            },
            CodeBodySubrange {
                start_offset: 24,
                end_offset: 48,
            },
        ];
        let parsed_linked =
            verify_pcc_receipt_value(&serde_json::to_value(mk_linked(valid_sub.clone())).unwrap(), true)
                .expect("valid linked subranges pass");
        assert_eq!(parsed_linked.embedded_callees[0].body_subranges, valid_sub);

        let parsed_sw =
            verify_pcc_receipt_value(&serde_json::to_value(mk_sw(valid_sub.clone())).unwrap(), true)
                .expect("valid StoreWorld subranges pass");
        assert_eq!(parsed_sw.embedded_callees[0].body_subranges, valid_sub);

        let invalid_cases: Vec<(&str, Vec<CodeBodySubrange>)> = vec![
            ("empty body_subranges", Vec::new()),
            (
                "overlapping body_subranges",
                vec![
                    CodeBodySubrange {
                        start_offset: 0,
                        end_offset: 30,
                    },
                    CodeBodySubrange {
                        start_offset: 24,
                        end_offset: 48,
                    },
                ],
            ),
            (
                "out-of-bounds body_subranges",
                vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 49,
                }],
            ),
            (
                "inverted/empty subrange",
                vec![CodeBodySubrange {
                    start_offset: 16,
                    end_offset: 16,
                }],
            ),
        ];

        for (label, bad_subs) in invalid_cases {
            let err_l = verify_pcc_receipt_value(
                &serde_json::to_value(mk_linked(bad_subs.clone())).unwrap(),
                true,
            )
            .expect_err(&format!("linked receipt with {label} must fail closed"));
            assert_eq!(
                err_l.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                "linked {label}"
            );

            let err_sw = verify_pcc_receipt_value(
                &serde_json::to_value(mk_sw(bad_subs.clone())).unwrap(),
                true,
            )
            .expect_err(&format!("StoreWorld receipt with {label} must fail closed"));
            assert_eq!(
                err_sw.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                "StoreWorld {label}"
            );

            let emb = VerifiedEmbeddedCallee {
                fn_name: "child_sub".to_string(),
                code_blake3: raw_child.clone(),
                text_blake3: dom_child.clone(),
                ssa_blake3: ssa_child.clone(),
                contract_blake3: None,
                text_offset: Some(child_off as u64),
                text_size_bytes: Some(child_bytes.len()),
                body_subranges: bad_subs,
            };
            let err_geom = validate_embedded_callee_geometry(
                "direct geometry test",
                "parent",
                caller_stub.len(),
                &linked_bytes,
                &[emb],
            )
            .expect_err(&format!(
                "validate_embedded_callee_geometry with {label} must fail closed"
            ));
            assert_eq!(
                err_geom.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                "direct geometry {label}"
            );
        }
    }

    #[test]
    fn r31_p2_linkset_geometry_enforces_caller_len_bounds_and_disjointness() {
        let caller_stub = vec![0x90u8; 32];
        let child_bytes = vec![0x42u8; 48];
        let mut linked_bytes = Vec::new();
        linked_bytes.extend_from_slice(&caller_stub);
        let child_off = linked_bytes.len();
        linked_bytes.extend_from_slice(&child_bytes);

        let raw_child = blake3::hash(&child_bytes).to_hex().to_string();
        let dom_child = hash_pcc_text_bytes(&child_bytes);
        let ssa_child = blake3_domain("noble-r31-p2-ssa/v1", b"child");
        let valid_sub = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: child_bytes.len() as u64,
        }];

        let mk_linked = |caller_len: usize, with_child: bool| {
            let (callees, call_sites) = if with_child {
                (
                    vec![crate::pcc_linked::VerifiedLinkedCalleeInfo {
                        callee_idx: 0,
                        name: "child_fn".to_string(),
                        depth: 1,
                        ssa_blake3: ssa_child.clone(),
                        raw_text_blake3: raw_child.clone(),
                        text_blake3: dom_child.clone(),
                        target_offset: child_off,
                        byte_len: child_bytes.len(),
                        arity: 1,
                        static_stack_bytes: 0,
                        contract_blake3: None,
                        selected_impl_ssa_blake3: None,
                        selected_impl_text_blake3: None,
                        isa_required: IsaRequirement::BaselineX86_64,
                        contract_max_stack_bytes: None,
                        body_subranges: valid_sub.clone(),
                    }],
                    vec![VerifiedCallSiteInfo {
                        site_id: "site_0".to_string(),
                        callee_index: 0,
                        callee_fn: "child_fn".to_string(),
                        callee_code_blake3: raw_child.clone(),
                        callee_ssa_blake3: ssa_child.clone(),
                        callee_contract_blake3: None,
                    }],
                )
            } else {
                (Vec::new(), Vec::new())
            };
            VerifyLinkedPccReceipt {
                schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                fn_name: "r31_linked_caller_len".to_string(),
                depth: if with_child { 2 } else { 1 },
                ssa_blake3: blake3_domain("noble-r31-p2-ssa/v1", b"linked_parent"),
                stmt_blake3: blake3_domain("noble-r31-p2-stmt/v1", b"linked_parent"),
                semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
                caller_len,
                linked_text_len: linked_bytes.len(),
                frame_bytes: 32,
                static_stack_bound_bytes: 40,
                linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
                raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
                vaddr_start: Some(0x20_b000),
                vaddr_end: Some(0x20_b000 + linked_bytes.len() as u64),
                static_step_bound: Some(64),
                callees,
                call_sites,
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 15,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                    nanoda_passed: true,
                    nanoda_ms: 10,
                    nanoda_declarations_checked: 64,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 20,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    leanexport_ms: 5,
                    exported_bytes: 2048,
                    export_blake3: blake3_domain("noble-r31-p2-exp/v1", b"linked_parent"),
                    export_format_version: "3.1.2".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                }),
                registered_in_store: false,
                registered_lean_module: None,
                store_index_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            }
        };

        let mk_sw = |caller_len: usize, with_child: bool| {
            let (callees, call_sites) = if with_child {
                (
                    vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                        callee_idx: 0,
                        name: "child_fn".to_string(),
                        builtin_kind: None,
                        ssa_blake3: ssa_child.clone(),
                        raw_text_blake3: raw_child.clone(),
                        text_blake3: dom_child.clone(),
                        target_offset: child_off,
                        byte_len: child_bytes.len(),
                        arity: 1,
                        static_stack_bytes: 0,
                        isa_required: vec![],
                        body_subranges: valid_sub.clone(),
                    }],
                    vec![VerifiedCallSiteInfo {
                        site_id: "site_0".to_string(),
                        callee_index: 0,
                        callee_fn: "child_fn".to_string(),
                        callee_code_blake3: raw_child.clone(),
                        callee_ssa_blake3: ssa_child.clone(),
                        callee_contract_blake3: None,
                    }],
                )
            } else {
                (Vec::new(), Vec::new())
            };
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                program: "ssa:r31_sw_caller_len".to_string(),
                fn_name: "r31_sw_caller_len".to_string(),
                ssa_blake3: Some(blake3_domain("noble-r31-p2-ssa/v1", b"sw_parent")),
                stmt_blake3: blake3_domain("noble-r31-p2-stmt/v1", b"sw_parent"),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: blake3_domain("noble-r31-p2-elf/v1", b"sw_parent"),
                extraction_mode: Some(
                    crate::pcc_store_world::StoreWorldExtractionMode::DynamicSymbol,
                ),
                caller_len,
                linked_text_len: linked_bytes.len(),
                frame_bytes: 96,
                static_stack_bound_bytes: 104,
                linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
                raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&linked_bytes),
                vaddr_start: 0x20_c000,
                vaddr_end: 0x20_c000 + linked_bytes.len() as u64,
                callees,
                call_sites,
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 15,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 10,
                        nanoda_declarations_checked: 64,
                        nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                        leanexport_ms: 5,
                        exported_bytes: 2048,
                        export_blake3: blake3_domain("noble-r31-p2-exp/v1", b"sw_parent"),
                        export_format_version: "3.1.2".to_string(),
                        axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 20,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: vec![],
                    },
                ),
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        // Positive sanity checks:
        verify_pcc_receipt_value(&serde_json::to_value(mk_linked(caller_stub.len(), true)).unwrap(), true)
            .expect("valid composite linked caller_len passes");
        verify_pcc_receipt_value(&serde_json::to_value(mk_linked(linked_bytes.len(), false)).unwrap(), true)
            .expect("valid 0-callee linked caller_len == linked_text_len passes");
        verify_pcc_receipt_value(&serde_json::to_value(mk_sw(caller_stub.len(), true)).unwrap(), true)
            .expect("valid composite StoreWorld caller_len passes");
        verify_pcc_receipt_value(&serde_json::to_value(mk_sw(linked_bytes.len(), false)).unwrap(), true)
            .expect("valid 0-callee StoreWorld caller_len == linked_text_len passes");

        // Negative controls (all MUST fail closed with E_LINKSET_INVALID_EMBEDDED_GEOMETRY):
        let bad_cases = [
            ("child overlaps caller prefix [0, caller_len)", child_off + 1, true),
            ("caller_len == 0 with child", 0, true),
            ("caller_len == 0 without child", 0, false),
            ("caller_len > parent_code_len with child", linked_bytes.len() + 1, true),
            ("caller_len > parent_code_len without child", linked_bytes.len() + 1, false),
            ("0 callees with caller_len < parent_code_len", caller_stub.len(), false),
        ];

        for (label, bad_caller_len, with_child) in bad_cases {
            let err_l = verify_pcc_receipt_value(
                &serde_json::to_value(mk_linked(bad_caller_len, with_child)).unwrap(),
                true,
            )
            .expect_err(&format!("linked receipt with {label} must fail closed"));
            assert_eq!(
                err_l.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                "linked {label}"
            );

            let err_sw = verify_pcc_receipt_value(
                &serde_json::to_value(mk_sw(bad_caller_len, with_child)).unwrap(),
                true,
            )
            .expect_err(&format!("StoreWorld receipt with {label} must fail closed"));
            assert_eq!(
                err_sw.code, E_LINKSET_INVALID_EMBEDDED_GEOMETRY,
                "StoreWorld {label}"
            );
        }
    }

    // -----------------------------------------------------------------------
    // CertifiedRootGraph Release-Graph Invariant & Kill-Criteria Tests
    // -----------------------------------------------------------------------

    fn build_graph_test_pvh_elf(rx_code_at_0: &[u8], rx_code_at_1000: &[u8], gen: u64) -> LoaderImage<StaticPvh> {
        use noble_pcc_core::elf64_loader::{
            ELF_MAGIC, ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64,
            ET_EXEC, EV_CURRENT, PAGE_SIZE, PF_R, PF_W, PF_X,
        };
        const PT_LOAD: u32 = 1;
        const BASE_VADDR: u64 = 0x0020_0000;
        let rx_pages = 3u64;
        let rx_size = rx_pages * PAGE_SIZE;
        let rx_file_off = PAGE_SIZE;
        let rw_file_off = rx_file_off + rx_size;
        let rw_vaddr = BASE_VADDR + (rx_pages + 1) * PAGE_SIZE;
        let mut elf = vec![0u8; (rw_file_off + PAGE_SIZE) as usize];

        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        elf[24..32].copy_from_slice(&BASE_VADDR.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());

        let ph0 = ELF64_EHDR_SIZE;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&rx_file_off.to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&BASE_VADDR.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&BASE_VADDR.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&rx_size.to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&rx_size.to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&rw_file_off.to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&PAGE_SIZE.to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&PAGE_SIZE.to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let rx_start = rx_file_off as usize;
        elf[rx_start..rx_start + rx_size as usize].fill(0xCC);
        elf[rx_start..rx_start + rx_code_at_0.len()].copy_from_slice(rx_code_at_0);
        let root_off = rx_start + PAGE_SIZE as usize;
        elf[root_off..root_off + rx_code_at_1000.len()].copy_from_slice(rx_code_at_1000);

        LoaderImage::<StaticPvh>::from_bytes(elf, gen).expect("valid test StaticPvh")
    }

    fn emit_test_call_rel32(out: &mut Vec<u8>, insn_vaddr: u64, target_vaddr: u64) {
        let rel = (target_vaddr as i64) - ((insn_vaddr + 5) as i64);
        let disp = i32::try_from(rel).expect("call rel32 fits i32");
        out.push(0xE8);
        out.extend_from_slice(&disp.to_le_bytes());
    }

    struct ThreeNodeRootGraphFixture {
        image: LoaderImage<StaticPvh>,
        manifest: LinksetManifest,
        policy: RootGraphReleasePolicy,
        receipts: Vec<NodeReceiptAttestation>,
        bindings: Vec<RootGraphNodeBinding>,
        bridge_len: u64,
        cap_contract_id: String,
        gpu_contract_id: String,
        cap_vaddr: u64,
        gpu_vaddr: u64,
    }

    fn build_three_node_root_graph_fixture(
        tamper_elf_site1_target_to_cap: bool,
        gpu_override_assumed_contract: Option<&str>,
        gpu_edge_subsumption: Option<&str>,
    ) -> ThreeNodeRootGraphFixture {
        const BASE_VADDR: u64 = 0x0020_0000;
        const ROOT_VADDR: u64 = 0x0020_1000;

        let cap_bytes: Vec<u8> = vec![0x48, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret (4 B)
        let gpu_bytes: Vec<u8> = vec![0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 1; ret (6 B)

        // Root caller prefix: `call cap` (5 B) + `call gpu` (5 B) + `ret` (1 B) = 11 B
        let caller_len = 11usize;
        let cap_off = caller_len;
        let gpu_off = cap_off + cap_bytes.len();
        let cap_vaddr = ROOT_VADDR + cap_off as u64;
        let gpu_vaddr = ROOT_VADDR + gpu_off as u64;

        let mut linked_root = Vec::new();
        emit_test_call_rel32(&mut linked_root, ROOT_VADDR, cap_vaddr);
        let site1_target = if tamper_elf_site1_target_to_cap {
            cap_vaddr
        } else {
            gpu_vaddr
        };
        emit_test_call_rel32(&mut linked_root, ROOT_VADDR + 5, site1_target);
        linked_root.push(0xC3);
        assert_eq!(linked_root.len(), caller_len);
        linked_root.extend_from_slice(&cap_bytes);
        linked_root.extend_from_slice(&gpu_bytes);

        let mut bridge = Vec::new();
        bridge.push(0xFA); // cli
        emit_test_call_rel32(&mut bridge, BASE_VADDR + 1, ROOT_VADDR);
        bridge.push(0xF4); // hlt
        let bridge_len = bridge.len() as u64;

        let image = build_graph_test_pvh_elf(&bridge, &linked_root, 1);

        let mk_sw_receipt = |fn_name: &str,
                             ssa_seed: &[u8],
                             code: &[u8],
                             c_len: usize,
                             vaddr_start: u64,
                             stack_bound: u64,
                             callees: Vec<crate::pcc_store_world::VerifiedStoreWorldCalleeInfo>,
                             call_sites: Vec<VerifiedCallSiteInfo>| {
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                program: format!("ssa:{fn_name}"),
                fn_name: fn_name.to_string(),
                ssa_blake3: Some(blake3_domain("noble-graph-test-ssa/v1", ssa_seed)),
                stmt_blake3: blake3_domain("noble-graph-test-stmt/v1", ssa_seed),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: blake3::Hash::from_bytes(image.image_blake3()).to_hex().to_string(),
                extraction_mode: Some(
                    crate::pcc_store_world::StoreWorldExtractionMode::StaticPvhVaddr,
                ),
                caller_len: c_len,
                linked_text_len: code.len(),
                frame_bytes: stack_bound.saturating_sub(8) as usize,
                static_stack_bound_bytes: stack_bound as usize,
                linked_text_blake3: hash_pcc_text_bytes(code),
                raw_linked_text_blake3: blake3::hash(code).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(code),
                vaddr_start,
                vaddr_end: vaddr_start + code.len() as u64,
                callees,
                call_sites,
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 12,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 8,
                        nanoda_declarations_checked: 64,
                        nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                        leanexport_ms: 4,
                        exported_bytes: 2048,
                        export_blake3: blake3_domain("noble-graph-test-exp/v1", ssa_seed),
                        export_format_version: "3.1.2".to_string(),
                        axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 16,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: vec![],
                    },
                ),
                builtin_manifest_blake3: None,
                base_cert_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            }
        };

        let cap_rec = mk_sw_receipt(
            "os_cap_authority",
            b"os_cap_authority",
            &cap_bytes,
            cap_bytes.len(),
            cap_vaddr,
            32,
            vec![],
            vec![],
        );
        let gpu_rec = mk_sw_receipt(
            "os_gpu_compositor",
            b"os_gpu_compositor",
            &gpu_bytes,
            gpu_bytes.len(),
            gpu_vaddr,
            40,
            vec![],
            vec![],
        );
        let root_rec = mk_sw_receipt(
            "os_step",
            b"os_step",
            &linked_root,
            caller_len,
            ROOT_VADDR,
            128,
            vec![
                crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                    callee_idx: 0,
                    name: "os_cap_authority".to_string(),
                    builtin_kind: None,
                    ssa_blake3: cap_rec.ssa_blake3.clone().unwrap(),
                    raw_text_blake3: cap_rec.raw_linked_text_blake3.clone(),
                    text_blake3: cap_rec.linked_text_blake3.clone(),
                    target_offset: cap_off,
                    byte_len: cap_bytes.len(),
                    arity: 2,
                    static_stack_bytes: 32,
                    isa_required: vec![],
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: cap_bytes.len() as u64,
                    }],
                },
                crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                    callee_idx: 1,
                    name: "os_gpu_compositor".to_string(),
                    builtin_kind: None,
                    ssa_blake3: gpu_rec.ssa_blake3.clone().unwrap(),
                    raw_text_blake3: gpu_rec.raw_linked_text_blake3.clone(),
                    text_blake3: gpu_rec.linked_text_blake3.clone(),
                    target_offset: gpu_off,
                    byte_len: gpu_bytes.len(),
                    arity: 2,
                    static_stack_bytes: 40,
                    isa_required: vec![],
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: gpu_bytes.len() as u64,
                    }],
                },
            ],
            vec![
                VerifiedCallSiteInfo {
                    site_id: "site_0".to_string(),
                    callee_index: 0,
                    callee_fn: "os_cap_authority".to_string(),
                    callee_code_blake3: cap_rec.raw_linked_text_blake3.clone(),
                    callee_ssa_blake3: cap_rec.ssa_blake3.clone().unwrap(),
                    callee_contract_blake3: None,
                },
                VerifiedCallSiteInfo {
                    site_id: "site_1".to_string(),
                    callee_index: 1,
                    callee_fn: "os_gpu_compositor".to_string(),
                    callee_code_blake3: gpu_rec.raw_linked_text_blake3.clone(),
                    callee_ssa_blake3: gpu_rec.ssa_blake3.clone().unwrap(),
                    callee_contract_blake3: None,
                },
            ],
        );

        let attest = |impl_id: &str, rec: &VerifyStoreWorldPccReceipt| -> NodeReceiptAttestation {
            let witness =
                InProcessVerifiedWitness::from_store_world_receipt(rec).expect("sw witness");
            let derived = witness.derive_node_identity(true).expect("derive identity");
            let binding = NodeReceiptBinding {
                impl_id: impl_id.to_string(),
                contract_id: derived.contract_id,
                abi_id: derived.abi_id,
                target_fabric: derived.target_fabric,
                expected_artifact_blake3: rec.raw_linked_text_blake3.clone(),
                impl_cert_blake3: derived.impl_cert_blake3,
                isa_required: derived.isa_required,
                max_stack_bytes: rec.static_stack_bound_bytes as u64,
                clobbers: derived.clobbers,
                step_grade: None,
            };
            NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                .expect("in-process attestation")
        };

        let cap_att = attest("impl_cap_authority", &cap_rec);
        let gpu_att = attest("impl_gpu_compositor", &gpu_rec);
        let root_att = attest("impl_os_step", &root_rec);

        let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
        let assumed_gpu_contract = gpu_override_assumed_contract
            .unwrap_or(gpu_att.contract_id())
            .to_string();

        // Strictly sorted by impl_id:
        //   0: impl_cap_authority
        //   1: impl_gpu_compositor
        //   2: impl_os_step (root)
        let cap_node = LinkNode {
            impl_id: "impl_cap_authority".to_string(),
            spec_id: None,
            contract_id: cap_att.contract_id().to_string(),
            abi_id: cap_att.abi_id().to_string(),
            artifact_blake3: Some(cap_att.artifact_blake3().to_string()),
            receipt_blake3: Some(cap_att.receipt_blake3().to_string()),
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec![],
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 32,
            live_stack_bytes: 32,
            clobbers: clobbers.clone(),
            step_grade: None,
            caps: vec!["cap_table".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![],
            rx_bytes: cap_bytes.len() as u64,
            arena_bytes: 4096,
            rank: 0,
            callee_assumptions: vec![],
        };
        let gpu_node = LinkNode {
            impl_id: "impl_gpu_compositor".to_string(),
            spec_id: None,
            contract_id: gpu_att.contract_id().to_string(),
            abi_id: gpu_att.abi_id().to_string(),
            artifact_blake3: Some(gpu_att.artifact_blake3().to_string()),
            receipt_blake3: Some(gpu_att.receipt_blake3().to_string()),
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec![],
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 40,
            live_stack_bytes: 40,
            clobbers: clobbers.clone(),
            step_grade: None,
            caps: vec!["gpu_fb".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![],
            rx_bytes: gpu_bytes.len() as u64,
            arena_bytes: 4096,
            rank: 0,
            callee_assumptions: vec![],
        };
        let root_node = LinkNode {
            impl_id: "impl_os_step".to_string(),
            spec_id: None,
            contract_id: root_att.contract_id().to_string(),
            abi_id: root_att.abi_id().to_string(),
            artifact_blake3: Some(root_att.artifact_blake3().to_string()),
            receipt_blake3: Some(root_att.receipt_blake3().to_string()),
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec![],
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 128,
            live_stack_bytes: 32,
            clobbers: clobbers.clone(),
            step_grade: None,
            caps: vec!["cap_table".to_string(), "gpu_fb".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![],
            rx_bytes: linked_root.len() as u64,
            arena_bytes: 4096,
            rank: 1,
            callee_assumptions: vec![
                CallSiteAssumption {
                    site_id: 0,
                    expected_contract_id: cap_att.contract_id().to_string(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: 32,
                    allowed_clobbers: clobbers.clone(),
                    step_grade: None,
                    caps: vec!["cap_table".to_string()],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    expected_repr_id: None,
                    caller_live_stack: 32,
                    call_overhead: 8,
                },
                CallSiteAssumption {
                    site_id: 1,
                    expected_contract_id: assumed_gpu_contract.clone(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: 40,
                    allowed_clobbers: clobbers,
                    step_grade: None,
                    caps: vec!["gpu_fb".to_string()],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    expected_repr_id: None,
                    caller_live_stack: 32,
                    call_overhead: 8,
                },
            ],
        };

        let mut manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 2,
            nodes: vec![cap_node, gpu_node, root_node],
            edges: vec![
                LinkEdge {
                    caller_idx: 2,
                    site_id: 0,
                    callee_idx: 0,
                    state_token: None,
                    subsumption_blake3: None,
                },
                LinkEdge {
                    caller_idx: 2,
                    site_id: 1,
                    callee_idx: 1,
                    state_token: None,
                    subsumption_blake3: gpu_edge_subsumption.map(|s| s.to_string()),
                },
            ],
            rx_page_budget: 16,
            rx_page_size: Some(DEFAULT_RX_PAGE_SIZE),
            rx_byte_budget: Some(65_536),
            heap_budget: 65_536,
            max_instances: 16,
            root_max_stack_bytes: Some(256),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

        let cap_rx = image
            .rx_range(cap_vaddr, cap_bytes.len() as u64)
            .expect("cap rx");
        let gpu_rx = image
            .rx_range(gpu_vaddr, gpu_bytes.len() as u64)
            .expect("gpu rx");
        let root_rx = image
            .rx_range(ROOT_VADDR, linked_root.len() as u64)
            .expect("root rx");

        let bindings = vec![
            RootGraphNodeBinding {
                impl_id: "impl_cap_authority".to_string(),
                sw_import_entry: None,
                rx_range: cap_rx,
                entry_vaddr: cap_vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: vec![],
            },
            RootGraphNodeBinding {
                impl_id: "impl_gpu_compositor".to_string(),
                sw_import_entry: None,
                rx_range: gpu_rx,
                entry_vaddr: gpu_vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: vec![],
            },
            RootGraphNodeBinding {
                impl_id: "impl_os_step".to_string(),
                sw_import_entry: None,
                rx_range: root_rx,
                entry_vaddr: ROOT_VADDR,
                caller_code_len: Some(caller_len as u64),
                parsed_call_sw_sites: vec![
                    ParsedCallSwSite {
                        site_id: 0,
                        callee_impl_id: "impl_cap_authority".to_string(),
                        selector: ParsedCallSelector::RawArtifactBlake3(
                            cap_att.artifact_blake3().to_string(),
                        ),
                    },
                    ParsedCallSwSite {
                        site_id: 1,
                        callee_impl_id: "impl_gpu_compositor".to_string(),
                        selector: ParsedCallSelector::RawArtifactBlake3(
                            gpu_att.artifact_blake3().to_string(),
                        ),
                    },
                ],
            },
        ];

        let mut approved_subsumptions = BTreeMap::new();
        if let Some(sub_h) = gpu_edge_subsumption {
            approved_subsumptions.insert(
                sub_h.to_string(),
                (gpu_att.contract_id().to_string(), assumed_gpu_contract.clone()),
            );
        }

        let policy = RootGraphReleasePolicy {
            declared_root_impl_ids: vec!["impl_os_step".to_string()],
            required_services: vec![
                RequiredServiceEdge {
                    service_name: "cap_authority".to_string(),
                    required_event_id: "EV_CAP_CHECK".to_string(),
                    root_event_site_id: 0,
                    service_impl_id: "impl_cap_authority".to_string(),
                    expected_contract_id: cap_att.contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "gpu_compositor".to_string(),
                    required_event_id: "EV_GPU_DRAW".to_string(),
                    root_event_site_id: 1,
                    service_impl_id: "impl_gpu_compositor".to_string(),
                    expected_contract_id: assumed_gpu_contract,
                },
            ],
            admit_policy: AdmitPolicy {
                allowed_tiers: vec![VerifyTier::T1NativeBytes],
                banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
                revoked_impls: vec![],
                isa_profile: vec![],
            },
            approved_subsumptions,
            require_independent_kernel: true,
        };

        let cap_contract_id = cap_att.contract_id().to_string();
        let gpu_contract_id = gpu_att.contract_id().to_string();

        ThreeNodeRootGraphFixture {
            image,
            manifest,
            policy,
            receipts: vec![cap_att, gpu_att, root_att],
            bindings,
            bridge_len,
            cap_contract_id,
            gpu_contract_id,
            cap_vaddr,
            gpu_vaddr,
        }
    }

    #[test]
    fn positive_certified_root_graph_3node_and_bridge_integration_passes() {
        let fx = build_three_node_root_graph_fixture(false, None, None);
        let graph = CertifiedRootGraph::validate(
            &fx.image,
            &fx.manifest,
            &fx.policy,
            &fx.receipts,
            &fx.bindings,
        )
        .expect("connected 3-node root graph must pass");

        assert_eq!(graph.node_count(), 3);
        assert_eq!(graph.edge_count(), 2);
        assert_eq!(graph.verified_three_way_sites(), 2);
        assert_eq!(graph.required_services_verified(), 2);
        assert_eq!(graph.root_impl_id(), "impl_os_step");
        assert_eq!(graph.root_entry_vaddr(), 0x0020_1000);
        assert!(graph.admit_receipt().admitted);
        assert!(
            !graph.is_import_catalog_verified(),
            "legacy CertifiedRootGraph::validate MUST mark is_import_catalog_verified() == false"
        );

        // End-to-end integration with final-ELF hardware bridge auditor:
        let entry = crate::bridge_audit::BridgeEntrySpec {
            pvh_boot_entry_vaddr: 0x0020_0000,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: crate::bridge_audit::VaddrRange::new(0x0020_0000, fx.bridge_len),
            allow_int3_trap_padding: true,
        };
        let witness =
            crate::bridge_audit::audit_bridge_against_certified_graph(&fx.image, &graph, &entry)
                .expect("bridge audit against CertifiedRootGraph must pass");
        assert_eq!(witness.bridge_to_nonroot_subsystem_edges(), 0);
        assert_eq!(witness.bridge_to_root_edges(), 1);
        // Union of embedded child ranges inside root_rx_range is NOT double-counted!
        assert_eq!(witness.proven_body_bytes(), graph.root_rx_range().len());
        assert_eq!(
            witness.unverified_rx_bytes(),
            3 * 4096 - graph.root_rx_range().len()
        );
    }

    /// Mandatory Kill Test #4:
    /// Dormant/uncalled service node sitting in linkset -> FAILS CLOSED with
    /// `E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE`!
    #[test]
    fn kill4_dormant_uncalled_service_node_fails_closed() {
        let mut fx = build_three_node_root_graph_fixture(false, None, None);

        // Remove the outgoing edge from root to `impl_gpu_compositor` so `impl_gpu_compositor`
        // sits dormant/uncalled inside `manifest.nodes`!
        fx.manifest.edges.retain(|e| e.site_id != 1);
        fx.manifest.nodes[2]
            .callee_assumptions
            .retain(|s| s.site_id != 1);
        fx.manifest.linkset_blake3 = Some(compute_linkset_blake3(&fx.manifest));

        let err = CertifiedRootGraph::validate(
            &fx.image,
            &fx.manifest,
            &fx.policy,
            &fx.receipts,
            &fx.bindings,
        )
        .expect_err("dormant/uncalled service node must fail closed");
        assert_eq!(err.code, E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE);

        // Also test wrong event edge: root calls gpu on site 1, but policy requires EV_GPU_DRAW
        // to be dispatched through site 0 (which actually reaches cap_authority, NOT gpu)!
        let mut fx2 = build_three_node_root_graph_fixture(false, None, None);
        fx2.policy.required_services[1].root_event_site_id = 0;
        let err_wrong_event = CertifiedRootGraph::validate(
            &fx2.image,
            &fx2.manifest,
            &fx2.policy,
            &fx2.receipts,
            &fx2.bindings,
        )
        .expect_err("service unreachable through its required event edge must fail closed");
        assert_eq!(err_wrong_event.code, E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE);
    }

    /// Mandatory Kill Test #5:
    /// Three-way site mismatch (decoded ELF `call rel32` target != locked linkset edge) ->
    /// FAILS CLOSED with `E_GRAPH_THREE_WAY_SITE_MISMATCH`!
    #[test]
    fn kill5_three_way_site_mismatch_decoded_elf_vs_locked_edge_fails_closed() {
        // ELF site 1 emits `call rel32` to `cap_vaddr` instead of `gpu_vaddr`, while locked
        // linkset edge site 1 declares callee `impl_gpu_compositor` at `gpu_vaddr`!
        let fx = build_three_node_root_graph_fixture(true, None, None);
        assert_ne!(fx.cap_vaddr, fx.gpu_vaddr);

        let err = CertifiedRootGraph::validate(
            &fx.image,
            &fx.manifest,
            &fx.policy,
            &fx.receipts,
            &fx.bindings,
        )
        .expect_err("decoded ELF call target != locked linkset edge must fail closed");
        assert_eq!(err.code, E_GRAPH_THREE_WAY_SITE_MISMATCH);

        // Also test parsed `call_sw` site callee disagreeing with locked edge!
        let mut fx_parsed = build_three_node_root_graph_fixture(false, None, None);
        fx_parsed.bindings[2].parsed_call_sw_sites[1].callee_impl_id =
            "impl_cap_authority".to_string();
        let err_parsed = CertifiedRootGraph::validate(
            &fx_parsed.image,
            &fx_parsed.manifest,
            &fx_parsed.policy,
            &fx_parsed.receipts,
            &fx_parsed.bindings,
        )
        .expect_err("parsed call_sw mismatch must fail closed");
        assert_eq!(err_parsed.code, E_GRAPH_THREE_WAY_SITE_MISMATCH);
    }

    #[test]
    fn certified_root_graph_roots_orphans_cycles_subsumption_revocation_and_detached_rx() {
        // 1. Missing root & multiple roots -> E_GRAPH_MISSING_OR_MULTIPLE_ROOTS
        let mut fx_roots = build_three_node_root_graph_fixture(false, None, None);
        fx_roots.policy.declared_root_impl_ids = vec![];
        let err_zero = CertifiedRootGraph::validate(
            &fx_roots.image,
            &fx_roots.manifest,
            &fx_roots.policy,
            &fx_roots.receipts,
            &fx_roots.bindings,
        )
        .expect_err("zero declared roots must fail closed");
        assert_eq!(err_zero.code, E_GRAPH_MISSING_OR_MULTIPLE_ROOTS);

        fx_roots.policy.declared_root_impl_ids = vec![
            "impl_os_step".to_string(),
            "impl_gpu_compositor".to_string(),
        ];
        let err_multi = CertifiedRootGraph::validate(
            &fx_roots.image,
            &fx_roots.manifest,
            &fx_roots.policy,
            &fx_roots.receipts,
            &fx_roots.bindings,
        )
        .expect_err("multiple declared roots must fail closed");
        assert_eq!(err_multi.code, E_GRAPH_MISSING_OR_MULTIPLE_ROOTS);

        // 2. Disconnected orphan node -> E_GRAPH_DISCONNECTED_NODE
        let mut fx_orphan = build_three_node_root_graph_fixture(false, None, None);
        let mut orphan_node = fx_orphan.manifest.nodes[0].clone();
        orphan_node.impl_id = "impl_zz_orphan".to_string();
        fx_orphan.manifest.nodes.push(orphan_node);
        fx_orphan.manifest.linkset_blake3 = Some(compute_linkset_blake3(&fx_orphan.manifest));
        let err_orphan = CertifiedRootGraph::validate(
            &fx_orphan.image,
            &fx_orphan.manifest,
            &fx_orphan.policy,
            &fx_orphan.receipts,
            &fx_orphan.bindings,
        )
        .expect_err("disconnected orphan node must fail closed");
        assert_eq!(err_orphan.code, E_GRAPH_DISCONNECTED_NODE);

        // 3. Cycle -> E_GRAPH_CYCLE_DETECTED
        let mut fx_cycle = build_three_node_root_graph_fixture(false, None, None);
        fx_cycle.manifest.edges.push(LinkEdge {
            caller_idx: 0,
            site_id: 0,
            callee_idx: 2, // back-edge to root!
            state_token: None,
            subsumption_blake3: None,
        });
        let err_cycle = CertifiedRootGraph::validate(
            &fx_cycle.image,
            &fx_cycle.manifest,
            &fx_cycle.policy,
            &fx_cycle.receipts,
            &fx_cycle.bindings,
        )
        .expect_err("cycle in graph must fail closed");
        assert_eq!(err_cycle.code, E_GRAPH_CYCLE_DETECTED);

        // 4. Approved directional subsumption (c_new <= c_old) passes, unapproved fails closed,
        //    and revoked subsumption or revoked child fails closed with E_LINKSET_REVOKED_CERT!
        let older_gpu_contract = blake3_domain("noble-graph-test-old-contract/v1", b"gpu_v0");
        let sub_proof = blake3_domain("noble-graph-test-subsumption/v1", b"gpu_v1_refines_v0");
        let fx_sub = build_three_node_root_graph_fixture(
            false,
            Some(&older_gpu_contract),
            Some(&sub_proof),
        );
        assert_ne!(fx_sub.gpu_contract_id, older_gpu_contract);
        assert_ne!(fx_sub.cap_contract_id, older_gpu_contract);
        CertifiedRootGraph::validate(
            &fx_sub.image,
            &fx_sub.manifest,
            &fx_sub.policy,
            &fx_sub.receipts,
            &fx_sub.bindings,
        )
        .expect("approved directional subsumption must pass");

        let mut fx_unapproved = build_three_node_root_graph_fixture(
            false,
            Some(&older_gpu_contract),
            Some(&sub_proof),
        );
        fx_unapproved.policy.approved_subsumptions.clear();
        let err_unapproved = CertifiedRootGraph::validate(
            &fx_unapproved.image,
            &fx_unapproved.manifest,
            &fx_unapproved.policy,
            &fx_unapproved.receipts,
            &fx_unapproved.bindings,
        )
        .expect_err("unapproved directional subsumption must fail closed");
        assert_eq!(
            err_unapproved.code,
            E_GRAPH_SUBSUMPTION_OR_REVOCATION_FAILED
        );

        let mut fx_revoked_sub = build_three_node_root_graph_fixture(
            false,
            Some(&older_gpu_contract),
            Some(&sub_proof),
        );
        fx_revoked_sub
            .policy
            .admit_policy
            .revoked_impls
            .push(sub_proof.clone());
        let err_rev_sub = CertifiedRootGraph::validate(
            &fx_revoked_sub.image,
            &fx_revoked_sub.manifest,
            &fx_revoked_sub.policy,
            &fx_revoked_sub.receipts,
            &fx_revoked_sub.bindings,
        )
        .expect_err("revoked subsumption proof must fail closed");
        assert_eq!(err_rev_sub.code, E_LINKSET_REVOKED_CERT);

        let mut fx_revoked_child = build_three_node_root_graph_fixture(false, None, None);
        fx_revoked_child
            .policy
            .admit_policy
            .revoked_impls
            .push("impl_gpu_compositor".to_string());
        let err_rev_child = CertifiedRootGraph::validate(
            &fx_revoked_child.image,
            &fx_revoked_child.manifest,
            &fx_revoked_child.policy,
            &fx_revoked_child.receipts,
            &fx_revoked_child.bindings,
        )
        .expect_err("revoked child service must fail closed");
        assert_eq!(err_rev_child.code, E_LINKSET_REVOKED_CERT);

        // 5. Detached RxRange from another LoaderImage -> E_GRAPH_IMAGE_BINDING_MISMATCH
        let mut fx_det = build_three_node_root_graph_fixture(false, None, None);
        let other_img = build_graph_test_pvh_elf(&[0xFA, 0xF4], &[0x48, 0x31, 0xC0, 0xC3], 99);
        let detached_rx = other_img.rx_range(0x0020_1000, 4).expect("other rx");
        fx_det.bindings[0].rx_range = detached_rx;
        fx_det.bindings[0].entry_vaddr = detached_rx.vaddr();
        let err_det = CertifiedRootGraph::validate(
            &fx_det.image,
            &fx_det.manifest,
            &fx_det.policy,
            &fx_det.receipts,
            &fx_det.bindings,
        )
        .expect_err("detached RxRange from another LoaderImage must fail closed");
        assert_eq!(err_det.code, E_GRAPH_IMAGE_BINDING_MISMATCH);
    }

    #[test]
    fn step2_certified_root_graph_portable_sw_import_id_non_padding_union_boot_init_and_negatives()
    {
        use noble_ssa::nssa_store_world_ir::{
            parse_store_world_ssa, parse_store_world_ssa_with_exact_imports,
        };
        use noble_ssa::os_roles::{
            MailboxWordInvariant, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
            PermitKind, PermitProductionSpec, ProtectedRegionSpec, SuccessPredicate,
        };

        const BASE_VADDR: u64 = 0x0020_0000;
        const ROOT_VADDR: u64 = 0x0020_1000;

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let cap_spec = ProtectedRegionSpec {
            region_id: "cap_arena".to_string(),
            authority_id: "cap_arena_authority".to_string(),
            byte_len: 2048,
            writable: true,
        };
        let nvme_spec = ProtectedRegionSpec {
            region_id: "nvme_state".to_string(),
            authority_id: "nvme_queue_authority".to_string(),
            byte_len: 4096,
            writable: true,
        };

        let cap_prog = parse_store_world_ssa(
            r#"
@pre writable_const 0 2048
@pre writable_const 1 128
fn os_cap_arena_exec(buf.u8 %a, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %w = buf.load.u64 %a, %c0
  ret %c0
}
"#,
            &reg,
        )
        .expect("parse cap");
        let boot_prog = parse_store_world_ssa(
            r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_boot_init_exec(buf.u8 %s, buf.u8 %io, %q: i64, %m: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %s, 0, %q
  ret %c0
}
"#,
            &reg,
        )
        .expect("parse boot_init");
        let nvme_prog = parse_store_world_ssa(
            r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_exec(buf.u8 %s, buf.u8 %io, %sub: i64, %permit: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %s, 8
  buf.store.u64 %io, 112, %cur
  ret %c0
}
"#,
            &reg,
        )
        .expect("parse nvme");

        // Derive portable SwImportIds through `pcc_store_world_regalloc::SwImportRoleBinding`!
        let cap_binding = crate::pcc_store_world_regalloc::SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(cap_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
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
                owned_regions: vec![cap_spec],
                allows_mmio_volatile: false,
                exported_permits: vec![PermitKind::CapabilityGrant],
                consumed_permits: Vec::new(),
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };
        let (cap_id, cap_contract, cap_effects) =
            crate::pcc_store_world_regalloc::derive_sw_import_id_with_role_binding(
                &cap_prog,
                &cap_binding,
            )
            .expect("derive cap");

        let boot_binding = crate::pcc_store_world_regalloc::SwImportRoleBinding {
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
        let (boot_id, boot_contract, boot_effects) =
            crate::pcc_store_world_regalloc::derive_sw_import_id_with_role_binding(
                &boot_prog,
                &boot_binding,
            )
            .expect("derive boot");

        let nvme_binding = crate::pcc_store_world_regalloc::SwImportRoleBinding {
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
                required_authority_import_id: Some(cap_id),
                bound_request_arg_indices: vec![1],
            }),
            owned_effects: OwnedEffectSet {
                owned_regions: vec![nvme_spec],
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: vec![PermitKind::CapabilityGrant],
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };
        let (nvme_id, nvme_contract, nvme_effects) =
            crate::pcc_store_world_regalloc::derive_sw_import_id_with_role_binding(
                &nvme_prog,
                &nvme_binding,
            )
            .expect("derive nvme");

        let mut catalog = ExactImportCatalog::new();
        catalog
            .register("os_cap_arena_exec", &cap_prog, cap_contract, cap_effects)
            .expect("reg cap");
        catalog
            .register(
                "os_nvme_boot_init_exec",
                &boot_prog,
                boot_contract,
                boot_effects,
            )
            .expect("reg boot");
        catalog
            .register(
                "os_nvme_queue_exec",
                &nvme_prog,
                nvme_contract,
                nvme_effects,
            )
            .expect("reg nvme");

        // Parse real v2 root SSA calling all 3 children via portable `SwImportId`s!
        let root_ssa_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn os_step_root_nvme_auth_exec(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  %b_rc = call_sw @os_nvme_boot_init_exec#{boot_id}(%p_nvme, %io, 16, 2048)
  %p_rc = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
  %n_rc = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %p_rc)
  ret %n_rc
}}
"#
        );
        let root_prog = parse_store_world_ssa_with_exact_imports(&root_ssa_src, &reg, &catalog)
            .expect("parse v2 root");

        let mut imp_to_impl = BTreeMap::new();
        imp_to_impl.insert(boot_id, "impl_nvme_boot_init".to_string());
        imp_to_impl.insert(cap_id, "impl_cap_arena".to_string());
        imp_to_impl.insert(nvme_id, "impl_nvme_queue".to_string());
        let parsed_root_sites = ParsedCallSwSite::extract_from_store_world_ast_v2(
            &root_prog,
            &catalog,
            &imp_to_impl,
            &BTreeMap::new(),
        )
        .expect("extract v2 sites");
        assert_eq!(parsed_root_sites.len(), 3);

        // Build linked root binary WITH explicit 16-byte aligned inter-function `0xCC` padding!
        let boot_bytes: Vec<u8> = vec![0x31, 0xC0, 0xC3]; // 3 B
        let cap_bytes: Vec<u8> = vec![0x48, 0x31, 0xC0, 0xC3]; // 4 B
        let nvme_bytes: Vec<u8> = vec![0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3]; // 6 B

        // Caller prefix: 3 direct calls (15 B) + ret (1 B) = 16 B, followed by 16 B of 0xCC padding!
        let caller_len = 16usize;
        let pad1 = 16usize;
        let boot_off = caller_len + pad1; // 32
        let pad2 = 13usize; // align 35 -> 48
        let cap_off = boot_off + boot_bytes.len() + pad2; // 48
        let pad3 = 12usize; // align 52 -> 64
        let nvme_off = cap_off + cap_bytes.len() + pad3; // 64
        let total_pad = (pad1 + pad2 + pad3) as u64; // 41 B of pure 0xCC padding!

        let boot_vaddr = ROOT_VADDR + boot_off as u64;
        let cap_vaddr = ROOT_VADDR + cap_off as u64;
        let nvme_vaddr = ROOT_VADDR + nvme_off as u64;

        let build_fixture = |pad_byte: u8| {
            let mut linked_root = Vec::new();
            emit_test_call_rel32(&mut linked_root, ROOT_VADDR, boot_vaddr);
            emit_test_call_rel32(&mut linked_root, ROOT_VADDR + 5, cap_vaddr);
            emit_test_call_rel32(&mut linked_root, ROOT_VADDR + 10, nvme_vaddr);
            linked_root.push(0xC3);
            assert_eq!(linked_root.len(), caller_len);
            linked_root.extend(std::iter::repeat_n(pad_byte, pad1));
            linked_root.extend_from_slice(&boot_bytes);
            linked_root.extend(std::iter::repeat_n(0xCCu8, pad2));
            linked_root.extend_from_slice(&cap_bytes);
            linked_root.extend(std::iter::repeat_n(0xCCu8, pad3));
            linked_root.extend_from_slice(&nvme_bytes);

            let mut bridge = Vec::new();
            bridge.push(0xFA);
            emit_test_call_rel32(&mut bridge, BASE_VADDR + 1, ROOT_VADDR);
            bridge.push(0xF4);
            let bridge_len = bridge.len() as u64;

            let image = build_graph_test_pvh_elf(&bridge, &linked_root, 7);

            let mk_rec = |fn_name: &str,
                          ssa_b3: &str,
                          code: &[u8],
                          c_len: usize,
                          vaddr_start: u64,
                          stack_bound: u64,
                          callees: Vec<crate::pcc_store_world::VerifiedStoreWorldCalleeInfo>,
                          call_sites: Vec<VerifiedCallSiteInfo>| {
                VerifyStoreWorldPccReceipt {
                    schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                    status: "verified".to_string(),
                    verified: true,
                    trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
                    program: format!("ssa:{fn_name}"),
                    fn_name: fn_name.to_string(),
                    ssa_blake3: Some(ssa_b3.to_string()),
                    stmt_blake3: blake3_domain("noble-s2-graph-stmt/v1", fn_name.as_bytes()),
                    semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                    elf_blake3: blake3::Hash::from_bytes(image.image_blake3())
                        .to_hex()
                        .to_string(),
                    extraction_mode: Some(
                        crate::pcc_store_world::StoreWorldExtractionMode::StaticPvhVaddr,
                    ),
                    caller_len: c_len,
                    linked_text_len: code.len(),
                    frame_bytes: stack_bound.saturating_sub(8) as usize,
                    static_stack_bound_bytes: stack_bound as usize,
                    linked_text_blake3: hash_pcc_text_bytes(code),
                    raw_linked_text_blake3: blake3::hash(code).to_hex().to_string(),
                    verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(code),
                    vaddr_start,
                    vaddr_end: vaddr_start + code.len() as u64,
                    callees,
                    call_sites,
                    transitive_isa_required: vec![],
                    lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                    lean_ms: 10,
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    inclusive_resource_verified: true,
                    entry_pre_nonvacuous_verified: true,
                    base_olean_pins: BTreeMap::new(),
                    authenticated_base_olean_pins: None,
                    independent_kernel_recheck: Some(
                        crate::pcc_store_world::StoreWorldIndependentKernelReport {
                            nanoda_passed: true,
                            nanoda_ms: 6,
                            nanoda_declarations_checked: 64,
                            nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                            leanexport_ms: 4,
                            exported_bytes: 2048,
                            export_blake3: blake3_domain("noble-s2-graph-exp/v1", fn_name.as_bytes()),
                            export_format_version: "3.1.2".to_string(),
                            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                            leanchecker_paranoid_passed: true,
                            leanchecker_paranoid_ms: 12,
                            leanchecker_paranoid_sha256:
                                PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                            exported_theorem_roots: vec![],
                        },
                    ),
                    builtin_manifest_blake3: None,
                    base_cert_blake3: None,
                    release_receipt_blake3: None,
                    release_receipt: None,
                }
            };

            let boot_rec = mk_rec(
                "os_nvme_boot_init_exec",
                boot_prog.ssa_blake3(),
                &boot_bytes,
                boot_bytes.len(),
                boot_vaddr,
                32,
                vec![],
                vec![],
            );
            let cap_rec = mk_rec(
                "os_cap_arena_exec",
                cap_prog.ssa_blake3(),
                &cap_bytes,
                cap_bytes.len(),
                cap_vaddr,
                32,
                vec![],
                vec![],
            );
            let nvme_rec = mk_rec(
                "os_nvme_queue_exec",
                nvme_prog.ssa_blake3(),
                &nvme_bytes,
                nvme_bytes.len(),
                nvme_vaddr,
                40,
                vec![],
                vec![],
            );
            let root_rec = mk_rec(
                "os_step_root_nvme_auth_exec",
                root_prog.ssa_blake3(),
                &linked_root,
                caller_len,
                ROOT_VADDR,
                128,
                vec![
                    crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                        callee_idx: 0,
                        name: "os_nvme_boot_init_exec".to_string(),
                        builtin_kind: None,
                        ssa_blake3: boot_prog.ssa_blake3().to_string(),
                        raw_text_blake3: boot_rec.raw_linked_text_blake3.clone(),
                        text_blake3: boot_rec.linked_text_blake3.clone(),
                        target_offset: boot_off,
                        byte_len: boot_bytes.len(),
                        arity: 4,
                        static_stack_bytes: 32,
                        isa_required: vec![],
                        body_subranges: vec![CodeBodySubrange {
                            start_offset: 0,
                            end_offset: boot_bytes.len() as u64,
                        }],
                    },
                    crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                        callee_idx: 1,
                        name: "os_cap_arena_exec".to_string(),
                        builtin_kind: None,
                        ssa_blake3: cap_prog.ssa_blake3().to_string(),
                        raw_text_blake3: cap_rec.raw_linked_text_blake3.clone(),
                        text_blake3: cap_rec.linked_text_blake3.clone(),
                        target_offset: cap_off,
                        byte_len: cap_bytes.len(),
                        arity: 4,
                        static_stack_bytes: 32,
                        isa_required: vec![],
                        body_subranges: vec![CodeBodySubrange {
                            start_offset: 0,
                            end_offset: cap_bytes.len() as u64,
                        }],
                    },
                    crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                        callee_idx: 2,
                        name: "os_nvme_queue_exec".to_string(),
                        builtin_kind: None,
                        ssa_blake3: nvme_prog.ssa_blake3().to_string(),
                        raw_text_blake3: nvme_rec.raw_linked_text_blake3.clone(),
                        text_blake3: nvme_rec.linked_text_blake3.clone(),
                        target_offset: nvme_off,
                        byte_len: nvme_bytes.len(),
                        arity: 4,
                        static_stack_bytes: 40,
                        isa_required: vec![],
                        body_subranges: vec![CodeBodySubrange {
                            start_offset: 0,
                            end_offset: nvme_bytes.len() as u64,
                        }],
                    },
                ],
                vec![
                    VerifiedCallSiteInfo {
                        site_id: "site_0".to_string(),
                        callee_index: 0,
                        callee_fn: "os_nvme_boot_init_exec".to_string(),
                        callee_code_blake3: boot_rec.raw_linked_text_blake3.clone(),
                        callee_ssa_blake3: boot_prog.ssa_blake3().to_string(),
                        callee_contract_blake3: None,
                    },
                    VerifiedCallSiteInfo {
                        site_id: "site_1".to_string(),
                        callee_index: 1,
                        callee_fn: "os_cap_arena_exec".to_string(),
                        callee_code_blake3: cap_rec.raw_linked_text_blake3.clone(),
                        callee_ssa_blake3: cap_prog.ssa_blake3().to_string(),
                        callee_contract_blake3: None,
                    },
                    VerifiedCallSiteInfo {
                        site_id: "site_2".to_string(),
                        callee_index: 2,
                        callee_fn: "os_nvme_queue_exec".to_string(),
                        callee_code_blake3: nvme_rec.raw_linked_text_blake3.clone(),
                        callee_ssa_blake3: nvme_prog.ssa_blake3().to_string(),
                        callee_contract_blake3: None,
                    },
                ],
            );

            let attest = |impl_id: &str, rec: &VerifyStoreWorldPccReceipt| -> NodeReceiptAttestation {
                let witness =
                    InProcessVerifiedWitness::from_store_world_receipt(rec).expect("sw witness");
                let derived = witness.derive_node_identity(true).expect("derive identity");
                let binding = NodeReceiptBinding {
                    impl_id: impl_id.to_string(),
                    contract_id: derived.contract_id,
                    abi_id: derived.abi_id,
                    target_fabric: derived.target_fabric,
                    expected_artifact_blake3: rec.raw_linked_text_blake3.clone(),
                    impl_cert_blake3: derived.impl_cert_blake3,
                    isa_required: derived.isa_required,
                    max_stack_bytes: rec.static_stack_bound_bytes as u64,
                    clobbers: derived.clobbers,
                    step_grade: None,
                };
                NodeReceiptAttestation::from_in_process_verified(witness, &binding, true)
                    .expect("in-process attestation")
            };

            let boot_att = attest("impl_nvme_boot_init", &boot_rec);
            let cap_att = attest("impl_cap_arena", &cap_rec);
            let nvme_att = attest("impl_nvme_queue", &nvme_rec);
            let root_att = attest("impl_os_step_root", &root_rec);

            let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
            let mk_leaf_node =
                |impl_id: &str, att: &NodeReceiptAttestation, stack: u64, rx_len: usize| LinkNode {
                    impl_id: impl_id.to_string(),
                    spec_id: None,
                    contract_id: att.contract_id().to_string(),
                    abi_id: att.abi_id().to_string(),
                    artifact_blake3: Some(att.artifact_blake3().to_string()),
                    receipt_blake3: Some(att.receipt_blake3().to_string()),
                    target_fabric: TargetFabric::X86_64,
                    tier: VerifyTier::T1NativeBytes,
                    isa_required: vec![],
                    checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                    max_stack_bytes: stack,
                    live_stack_bytes: stack,
                    clobbers: clobbers.clone(),
                    step_grade: None,
                    caps: vec![],
                    oom_success_region: OomSuccessRegion::Scalar(0),
                    repr_id: None,
                    repr_descriptor: None,
                    rx_pages: vec![],
                    rx_bytes: rx_len as u64,
                    arena_bytes: 4096,
                    rank: 0,
                    callee_assumptions: vec![],
                };
            let cap_node = mk_leaf_node("impl_cap_arena", &cap_att, 32, cap_bytes.len());
            let boot_node = mk_leaf_node("impl_nvme_boot_init", &boot_att, 32, boot_bytes.len());
            let nvme_node = mk_leaf_node("impl_nvme_queue", &nvme_att, 40, nvme_bytes.len());
            let root_node = LinkNode {
                impl_id: "impl_os_step_root".to_string(),
                spec_id: None,
                contract_id: root_att.contract_id().to_string(),
                abi_id: root_att.abi_id().to_string(),
                artifact_blake3: Some(root_att.artifact_blake3().to_string()),
                receipt_blake3: Some(root_att.receipt_blake3().to_string()),
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: vec![],
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: 128,
                live_stack_bytes: 32,
                clobbers: clobbers.clone(),
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::Scalar(0),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: vec![],
                rx_bytes: linked_root.len() as u64,
                arena_bytes: 4096,
                rank: 1,
                callee_assumptions: vec![
                    CallSiteAssumption {
                        site_id: 0,
                        expected_contract_id: boot_att.contract_id().to_string(),
                        expected_spec_id: None,
                        assumed_abi_id: None,
                        target_fabric: TargetFabric::X86_64,
                        max_stack_bytes: 32,
                        allowed_clobbers: clobbers.clone(),
                        step_grade: None,
                        caps: vec![],
                        oom_success_region: OomSuccessRegion::Scalar(0),
                        expected_repr_id: None,
                        caller_live_stack: 32,
                        call_overhead: 8,
                    },
                    CallSiteAssumption {
                        site_id: 1,
                        expected_contract_id: cap_att.contract_id().to_string(),
                        expected_spec_id: None,
                        assumed_abi_id: None,
                        target_fabric: TargetFabric::X86_64,
                        max_stack_bytes: 32,
                        allowed_clobbers: clobbers.clone(),
                        step_grade: None,
                        caps: vec![],
                        oom_success_region: OomSuccessRegion::Scalar(0),
                        expected_repr_id: None,
                        caller_live_stack: 32,
                        call_overhead: 8,
                    },
                    CallSiteAssumption {
                        site_id: 2,
                        expected_contract_id: nvme_att.contract_id().to_string(),
                        expected_spec_id: None,
                        assumed_abi_id: None,
                        target_fabric: TargetFabric::X86_64,
                        max_stack_bytes: 40,
                        allowed_clobbers: clobbers,
                        step_grade: None,
                        caps: vec![],
                        oom_success_region: OomSuccessRegion::Scalar(0),
                        expected_repr_id: None,
                        caller_live_stack: 32,
                        call_overhead: 8,
                    },
                ],
            };
            // Sorted node order by impl_id:
            // 0: impl_cap_arena, 1: impl_nvme_boot_init, 2: impl_nvme_queue, 3: impl_os_step_root
            let mut manifest = LinksetManifest {
                schema: LINKSET_SCHEMA.to_string(),
                root_idx: 3,
                nodes: vec![cap_node, boot_node, nvme_node, root_node],
                edges: vec![
                    LinkEdge {
                        caller_idx: 3,
                        site_id: 0,
                        callee_idx: 1,
                        state_token: None,
                        subsumption_blake3: None,
                    },
                    LinkEdge {
                        caller_idx: 3,
                        site_id: 1,
                        callee_idx: 0,
                        state_token: None,
                        subsumption_blake3: None,
                    },
                    LinkEdge {
                        caller_idx: 3,
                        site_id: 2,
                        callee_idx: 2,
                        state_token: None,
                        subsumption_blake3: None,
                    },
                ],
                rx_page_budget: 16,
                rx_page_size: Some(DEFAULT_RX_PAGE_SIZE),
                rx_byte_budget: Some(65_536),
                heap_budget: 65_536,
                max_instances: 16,
                root_max_stack_bytes: Some(256),
                state_token_aliases: vec![],
                linkset_blake3: None,
            };
            manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

            let bindings = vec![
                RootGraphNodeBinding {
                    impl_id: "impl_cap_arena".to_string(),
                    sw_import_entry: Some(catalog.resolve_exact(&cap_id).unwrap().clone()),
                    rx_range: image.rx_range(cap_vaddr, cap_bytes.len() as u64).unwrap(),
                    entry_vaddr: cap_vaddr,
                    caller_code_len: None,
                    parsed_call_sw_sites: vec![],
                },
                RootGraphNodeBinding {
                    impl_id: "impl_nvme_boot_init".to_string(),
                    sw_import_entry: Some(catalog.resolve_exact(&boot_id).unwrap().clone()),
                    rx_range: image.rx_range(boot_vaddr, boot_bytes.len() as u64).unwrap(),
                    entry_vaddr: boot_vaddr,
                    caller_code_len: None,
                    parsed_call_sw_sites: vec![],
                },
                RootGraphNodeBinding {
                    impl_id: "impl_nvme_queue".to_string(),
                    sw_import_entry: Some(catalog.resolve_exact(&nvme_id).unwrap().clone()),
                    rx_range: image.rx_range(nvme_vaddr, nvme_bytes.len() as u64).unwrap(),
                    entry_vaddr: nvme_vaddr,
                    caller_code_len: None,
                    parsed_call_sw_sites: vec![],
                },
                RootGraphNodeBinding {
                    impl_id: "impl_os_step_root".to_string(),
                    sw_import_entry: None,
                    rx_range: image
                        .rx_range(ROOT_VADDR, linked_root.len() as u64)
                        .unwrap(),
                    entry_vaddr: ROOT_VADDR,
                    caller_code_len: Some(caller_len as u64),
                    parsed_call_sw_sites: parsed_root_sites.clone(),
                },
            ];

            let policy = RootGraphReleasePolicy {
                declared_root_impl_ids: vec!["impl_os_step_root".to_string()],
                required_services: vec![
                    RequiredServiceEdge {
                        service_name: "nvme_boot_init".to_string(),
                        required_event_id: "EV_BOOT_INIT".to_string(),
                        root_event_site_id: 0,
                        service_impl_id: "impl_nvme_boot_init".to_string(),
                        expected_contract_id: boot_att.contract_id().to_string(),
                    },
                    RequiredServiceEdge {
                        service_name: "cap_arena".to_string(),
                        required_event_id: "EV_CAP_CHECK".to_string(),
                        root_event_site_id: 1,
                        service_impl_id: "impl_cap_arena".to_string(),
                        expected_contract_id: cap_att.contract_id().to_string(),
                    },
                    RequiredServiceEdge {
                        service_name: "nvme_queue".to_string(),
                        required_event_id: "EV_NVME_OP".to_string(),
                        root_event_site_id: 2,
                        service_impl_id: "impl_nvme_queue".to_string(),
                        expected_contract_id: nvme_att.contract_id().to_string(),
                    },
                ],
                admit_policy: AdmitPolicy {
                    allowed_tiers: vec![VerifyTier::T1NativeBytes],
                    banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
                    revoked_impls: vec![],
                    isa_profile: vec![],
                },
                approved_subsumptions: BTreeMap::new(),
                require_independent_kernel: true,
            };

            (
                image,
                manifest,
                policy,
                vec![cap_att, boot_att, nvme_att, root_att],
                bindings,
                bridge_len,
                linked_root.len() as u64,
            )
        };

        // 1. POSITIVE: portable SwImportId resolution + boot-init leaf closure + exact non-padding
        //    body union (`caller ∪ children`, strictly excluding 41 B of `0xCC` padding!).
        let (image, manifest, policy, receipts, bindings, bridge_len, linked_len) =
            build_fixture(0xCC);
        let graph = CertifiedRootGraph::validate_with_import_catalog(
            &image,
            &manifest,
            &policy,
            &receipts,
            &bindings,
            &catalog,
        )
        .expect("portable SwImportId 4-node graph with boot-init leaf MUST pass");

        let expected_body_union =
            (caller_len + boot_bytes.len() + cap_bytes.len() + nvme_bytes.len()) as u64;
        assert_eq!(graph.node_count(), 4);
        assert!(
            graph.is_import_catalog_verified(),
            "CertifiedRootGraph::validate_with_import_catalog MUST mark is_import_catalog_verified() == true"
        );
        assert_eq!(graph.verified_three_way_sites(), 3);
        assert_eq!(graph.root_linked_range().len(), linked_len);
        assert_eq!(graph.root_caller_body_range().len(), caller_len as u64);
        assert_eq!(graph.proven_body_ranges().len(), 4);
        assert_eq!(graph.proven_body_union_bytes(), expected_body_union);
        assert_eq!(graph.root_padding_bytes(), total_pad);
        assert_eq!(
            graph.root_linked_range().len(),
            graph.proven_body_union_bytes() + graph.root_padding_bytes()
        );

        // Verify bridge audit against CertifiedRootGraph NEVER credits the 41 B of `0xCC` padding!
        let entry = crate::bridge_audit::BridgeEntrySpec {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: crate::bridge_audit::VaddrRange::new(BASE_VADDR, bridge_len),
            allow_int3_trap_padding: true,
        };
        let witness =
            crate::bridge_audit::audit_bridge_against_certified_graph(&image, &graph, &entry)
                .expect("bridge audit against portable SwImportId graph must pass");
        assert_eq!(
            witness.proven_body_bytes(),
            expected_body_union,
            "proven_body_bytes MUST exclude inter-function 0xCC padding!"
        );
        assert_eq!(
            witness.unverified_rx_bytes(),
            3 * 4096 - expected_body_union,
            "unverified_rx_bytes MUST NOT credit 0xCC alignment padding!"
        );

        // 2. NEGATIVE: smuggled non-0xCC byte (`0x90`) inside inter-function padding -> FAILS CLOSED!
        let (img_bad_pad, m_bp, p_bp, r_bp, b_bp, _, _) = build_fixture(0x90);
        let err_bad_pad = CertifiedRootGraph::validate_with_import_catalog(
            &img_bad_pad,
            &m_bp,
            &p_bp,
            &r_bp,
            &b_bp,
            &catalog,
        )
        .expect_err("non-0xCC byte inside inter-function padding MUST fail closed");
        assert_eq!(err_bad_pad.code, E_GRAPH_IMAGE_BINDING_MISMATCH);

        // 3. NEGATIVE: forged/swapped child SwImportEntry (pairing cap_id's entry with boot_init's
        //    attested receipt) -> FAILS CLOSED with E_GRAPH_THREE_WAY_SITE_MISMATCH!
        let mut bad_bindings = bindings.clone();
        bad_bindings[1].sw_import_entry = Some(catalog.resolve_exact(&cap_id).unwrap().clone());
        let err_forged_sw = CertifiedRootGraph::validate_with_import_catalog(
            &image,
            &manifest,
            &policy,
            &receipts,
            &bad_bindings,
            &catalog,
        )
        .expect_err("swapped SwImportEntry digest MUST fail closed");
        assert_eq!(err_forged_sw.code, E_GRAPH_THREE_WAY_SITE_MISMATCH);

        // 4. NEGATIVE: forged child ELF bytes (1-byte tamper `mov eax, 0` -> `mov eax, 1` inside
        //    placed `nvme_queue` ELF bytes while presenting the original attested receipt) ->
        //    FAILS CLOSED with E_GRAPH_IMAGE_BINDING_MISMATCH!
        let mut tampered_linked = Vec::new();
        emit_test_call_rel32(&mut tampered_linked, ROOT_VADDR, boot_vaddr);
        emit_test_call_rel32(&mut tampered_linked, ROOT_VADDR + 5, cap_vaddr);
        emit_test_call_rel32(&mut tampered_linked, ROOT_VADDR + 10, nvme_vaddr);
        tampered_linked.push(0xC3);
        tampered_linked.extend(std::iter::repeat_n(0xCCu8, pad1));
        tampered_linked.extend_from_slice(&boot_bytes);
        tampered_linked.extend(std::iter::repeat_n(0xCCu8, pad2));
        tampered_linked.extend_from_slice(&cap_bytes);
        tampered_linked.extend(std::iter::repeat_n(0xCCu8, pad3));
        let mut forged_nvme_bytes = nvme_bytes.clone();
        forged_nvme_bytes[1] = 0x01; // mov eax, 1 instead of mov eax, 0!
        tampered_linked.extend_from_slice(&forged_nvme_bytes);

        let mut bridge_t = Vec::new();
        bridge_t.push(0xFA);
        emit_test_call_rel32(&mut bridge_t, BASE_VADDR + 1, ROOT_VADDR);
        bridge_t.push(0xF4);
        let tampered_image = build_graph_test_pvh_elf(&bridge_t, &tampered_linked, 8);
        let tampered_bindings = vec![
            RootGraphNodeBinding {
                impl_id: "impl_cap_arena".to_string(),
                sw_import_entry: Some(catalog.resolve_exact(&cap_id).unwrap().clone()),
                rx_range: tampered_image
                    .rx_range(cap_vaddr, cap_bytes.len() as u64)
                    .unwrap(),
                entry_vaddr: cap_vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: vec![],
            },
            RootGraphNodeBinding {
                impl_id: "impl_nvme_boot_init".to_string(),
                sw_import_entry: Some(catalog.resolve_exact(&boot_id).unwrap().clone()),
                rx_range: tampered_image
                    .rx_range(boot_vaddr, boot_bytes.len() as u64)
                    .unwrap(),
                entry_vaddr: boot_vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: vec![],
            },
            RootGraphNodeBinding {
                impl_id: "impl_nvme_queue".to_string(),
                sw_import_entry: Some(catalog.resolve_exact(&nvme_id).unwrap().clone()),
                rx_range: tampered_image
                    .rx_range(nvme_vaddr, forged_nvme_bytes.len() as u64)
                    .unwrap(),
                entry_vaddr: nvme_vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: vec![],
            },
            RootGraphNodeBinding {
                impl_id: "impl_os_step_root".to_string(),
                sw_import_entry: None,
                rx_range: tampered_image
                    .rx_range(ROOT_VADDR, tampered_linked.len() as u64)
                    .unwrap(),
                entry_vaddr: ROOT_VADDR,
                caller_code_len: Some(caller_len as u64),
                parsed_call_sw_sites: parsed_root_sites,
            },
        ];
        let err_forged_rx = CertifiedRootGraph::validate_with_import_catalog(
            &tampered_image,
            &manifest,
            &policy,
            &receipts,
            &tampered_bindings,
            &catalog,
        )
        .expect_err("forged child ELF bytes MUST fail closed");
        assert_eq!(err_forged_rx.code, E_GRAPH_IMAGE_BINDING_MISMATCH);
    }

    #[test]
    fn s1_linkset_v2_release_receipt_leaf_linked_store_world_acceptance_and_negative_controls() {
        use crate::pcc_report::{
            build_v2_release_receipt_json_for_test, recompute_v2_release_receipt_blake3_for_test,
        };

        let make_leaf_node = |impl_id: &str, code: &[u8], stack: u64, step: Option<u64>, rank: u64| {
            let code_b3 = blake3::hash(code).to_hex().to_string();
            LinkNode {
                impl_id: impl_id.to_string(),
                spec_id: None,
                contract_id: blake3_domain("noble-s1-contract/v1", impl_id.as_bytes()),
                abi_id: blake3_domain("noble-s1-abi/v1", impl_id.as_bytes()),
                artifact_blake3: Some(code_b3),
                receipt_blake3: None,
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: vec![],
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: stack,
                live_stack_bytes: stack,
                clobbers: vec![],
                step_grade: step,
                caps: vec![],
                oom_success_region: OomSuccessRegion::default(),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: vec![rank],
                rx_bytes: code.len() as u64,
                arena_bytes: 0,
                rank,
                callee_assumptions: vec![],
            }
        };

        let verify_strict_bundle =
            |node: &LinkNode, code: &[u8], receipt_val: serde_json::Value| {
                let schema = receipt_val["schema"]
                    .as_str()
                    .expect("receipt schema")
                    .to_string();
                let bundle = make_bundle_from_receipt_json(node, code, &schema, receipt_val);
                let expected_env = bundle.receipt_envelope_blake3.clone();
                let commitment = trusted_commitment_for_bundle(&bundle);
                let bundle_json = serde_json::to_string(&bundle).expect("serialize bundle");
                NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json(
                    &bundle_json,
                    &expected_env,
                    &commitment,
                    true,
                )
            };

        // -----------------------------------------------------------------
        // 1. Leaf v2 triple-kernel receipt + exhaustive negative controls
        // -----------------------------------------------------------------
        let fnv_code = hex_to_bytes(FNV1A_TEXT_HEX).expect("fnv1a bytes");
        let leaf_node = make_leaf_node("impl_s1_v2_leaf", &fnv_code, 0, None, 0);
        let base_leaf = make_canonical_leaf_receipt(LeafKernel::Fnv1aHashU8, &fnv_code);
        let leaf_exp = base_leaf
            .independent_kernel_recheck
            .as_ref()
            .unwrap()
            .export_blake3
            .clone();
        let leaf_subject = Subject::Leaf {
            fn_name: base_leaf.fn_name.clone(),
            ssa_blake3: decode_hex_32(&base_leaf.ssa_blake3, "ssa").unwrap(),
            elf_text_blake3: *blake3::hash(&fnv_code).as_bytes(),
            stmt_blake3: decode_hex_32(&base_leaf.stmt_blake3, "stmt").unwrap(),
        };
        let (leaf_v2_json, leaf_v2_b3) = build_v2_release_receipt_json_for_test(
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &leaf_subject,
            &leaf_exp,
            &base_leaf.axioms,
        );

        let mut leaf_v2_val = serde_json::to_value(&base_leaf).unwrap();
        leaf_v2_val["trust_model"] = json!(RELEASE_TRUST_MODEL);
        leaf_v2_val["release_receipt_blake3"] = json!(leaf_v2_b3.clone());
        leaf_v2_val["release_receipt"] = leaf_v2_json;

        let leaf_v2_att = verify_strict_bundle(&leaf_node, &fnv_code, leaf_v2_val.clone())
            .expect("valid v2 leaf receipt MUST pass linkset strict verification");
        assert_eq!(leaf_v2_att.trust_model(), RELEASE_TRUST_MODEL);

        // Legacy v1 dual-kernel leaf receipt still passes!
        let leaf_v1_att = verify_strict_bundle(
            &leaf_node,
            &fnv_code,
            serde_json::to_value(&base_leaf).unwrap(),
        )
        .expect("legacy v1 dual-kernel leaf receipt MUST still pass");
        assert_eq!(leaf_v1_att.trust_model(), PCC_TRUST_MODEL_DUAL_KERNEL);

        // Negative controls on Leaf v2 receipt:
        // (a) Forged v1-only claiming RELEASE_TRUST_MODEL without release_receipt
        let mut forged_v1 = serde_json::to_value(&base_leaf).unwrap();
        forged_v1["trust_model"] = json!(RELEASE_TRUST_MODEL);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, forged_v1)
            .expect_err("v1-only leaf claiming RELEASE_TRUST_MODEL without release_receipt MUST fail");
        assert_eq!(err.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // (b) Dangling release_receipt_blake3 with missing or null release_receipt
        for null_mode in [false, true] {
            let mut dangling = serde_json::to_value(&base_leaf).unwrap();
            dangling["release_receipt_blake3"] = json!(leaf_v2_b3.clone());
            if null_mode {
                dangling["release_receipt"] = serde_json::Value::Null;
            }
            let err = verify_strict_bundle(&leaf_node, &fnv_code, dangling)
                .expect_err("dangling release_receipt_blake3 MUST fail");
            assert_eq!(err.code, E_LINKSET_UNVERIFIED_RECEIPT);
            assert!(err.message.contains("E_PCC_RELEASE_RECEIPT_MISSING"));
        }

        // (c) Mismatched / missing outer release_receipt_blake3
        for bad_outer in [None, Some("aa".repeat(32))] {
            let mut mutated = leaf_v2_val.clone();
            match bad_outer {
                Some(h) => mutated["release_receipt_blake3"] = json!(h),
                None => {
                    mutated.as_object_mut().unwrap().remove("release_receipt_blake3");
                }
            }
            let err = verify_strict_bundle(&leaf_node, &fnv_code, mutated)
                .expect_err("mismatched/missing outer release_receipt_blake3 MUST fail");
            assert!(err.message.contains("E_PCC_RELEASE_RECEIPT_DIGEST_MISMATCH"));
        }

        // (d) Tampered field inside release_receipt without recomputing digest
        let mut tampered = leaf_v2_val.clone();
        tampered["release_receipt"]["con_ron_declarations_checked"] = json!(777);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, tampered)
            .expect_err("tampered release_receipt MUST fail digest check");
        assert!(err.message.contains("E_RELEASE_RECEIPT_TAMPERED"));

        // (e) Unpinned con_ron_sha256 with recomputed digest + matching outer hash
        let mut bad_conron = leaf_v2_val.clone();
        bad_conron["release_receipt"]["con_ron_sha256"] = json!("55".repeat(32));
        let b3 = recompute_v2_release_receipt_blake3_for_test(&mut bad_conron["release_receipt"]);
        bad_conron["release_receipt_blake3"] = json!(b3);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, bad_conron)
            .expect_err("unpinned con_ron_sha256 MUST fail");
        assert!(err.message.contains("E_RELEASE_RECEIPT_TOOLCHAIN_PIN"));

        // (f) con_ron_declarations_checked == 0 with recomputed digest
        let mut zero_conron = leaf_v2_val.clone();
        zero_conron["release_receipt"]["con_ron_declarations_checked"] = json!(0);
        let b3 = recompute_v2_release_receipt_blake3_for_test(&mut zero_conron["release_receipt"]);
        zero_conron["release_receipt_blake3"] = json!(b3);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, zero_conron)
            .expect_err("con_ron_declarations_checked == 0 MUST fail");
        assert!(err.message.contains("E_RELEASE_RECEIPT_CON_RON_DECLS"));

        // (g) Wrong claim_id / artifact_blake3 / subject_kind / source_closure_blake3 / export_blake3 / axioms
        for (field, bad_val, expected_substr) in [
            ("claim_id", json!("66".repeat(32)), "E_RELEASE_RECEIPT_CLAIM_MISMATCH"),
            ("artifact_blake3", json!("77".repeat(32)), "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH"),
            ("subject_kind", json!("linked"), "E_RELEASE_RECEIPT_SUBJECT_KIND"),
            (
                "source_closure_blake3",
                json!(ApprovedSourceClosure::Linked.pinned_source_closure_blake3()),
                "E_RELEASE_RECEIPT_SOURCE_CLOSURE_MISMATCH",
            ),
            ("export_blake3", json!("88".repeat(32)), "E_PCC_RELEASE_RECEIPT_EXPORT_MISMATCH"),
            ("axioms", json!(["propext"]), "E_PCC_RELEASE_RECEIPT_AXIOM_MISMATCH"),
        ] {
            let mut mutated = leaf_v2_val.clone();
            mutated["release_receipt"][field] = bad_val;
            let b3 = recompute_v2_release_receipt_blake3_for_test(&mut mutated["release_receipt"]);
            mutated["release_receipt_blake3"] = json!(b3);
            let err = verify_strict_bundle(&leaf_node, &fnv_code, mutated)
                .expect_err(&format!("mutated release_receipt.{field} MUST fail in linkset"));
            assert!(
                err.message.contains(expected_substr),
                "expected `{expected_substr}` in `{}` for field `{field}`",
                err.message
            );
        }

        // (h) Mismatched top-level receipt.axioms
        let mut bad_top_ax = leaf_v2_val.clone();
        bad_top_ax["axioms"] = json!(["propext"]);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, bad_top_ax)
            .expect_err("mismatched outer receipt.axioms MUST fail");
        assert!(err.message.contains("E_PCC_RELEASE_RECEIPT_AXIOM_MISMATCH"));

        // (i) Valid v2 release_receipt with legacy dual trust_model
        let mut bad_tm = leaf_v2_val.clone();
        bad_tm["trust_model"] = json!(PCC_TRUST_MODEL_DUAL_KERNEL);
        let err = verify_strict_bundle(&leaf_node, &fnv_code, bad_tm)
            .expect_err("v2 release_receipt with dual trust_model MUST fail");
        assert!(err.message.contains("E_RELEASE_RECEIPT_TRUST_MODEL"));

        // (j) Valid v2 release_receipt with independent_kernel_recheck = None
        let mut no_ind = leaf_v2_val.clone();
        no_ind["independent_kernel_recheck"] = serde_json::Value::Null;
        let err = verify_strict_bundle(&leaf_node, &fnv_code, no_ind)
            .expect_err("v2 release_receipt without independent_kernel_recheck MUST fail");
        assert_eq!(err.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // (k) Smuggled extra field inside release_receipt (`deny_unknown_fields`)
        let mut smuggled = leaf_v2_val.clone();
        smuggled["release_receipt"]["extra_field"] = json!("evil");
        let err = verify_strict_bundle(&leaf_node, &fnv_code, smuggled)
            .expect_err("unknown extra field inside release_receipt MUST fail");
        assert!(err.message.contains("E_PCC_INVALID_RELEASE_RECEIPT"));

        // -----------------------------------------------------------------
        // 2. Linked v2 triple-kernel receipt + forged v1-only rejection
        // -----------------------------------------------------------------
        let linked_code = [0x48u8, 0x89, 0xF8, 0xC3];
        let linked_node = make_leaf_node("impl_s1_v2_linked", &linked_code, 32, Some(12), 1);
        let base_linked = make_genuine_linked_pcc_receipt_with_callees(
            "s1_linked_fn",
            &linked_code,
            32,
            Some(12),
            vec![],
        );
        let linked_exp = base_linked
            .independent_kernel_recheck
            .as_ref()
            .unwrap()
            .export_blake3
            .clone();
        let linked_subject = Subject::Linked {
            fn_name: base_linked.fn_name.clone(),
            ssa_blake3: decode_hex_32(&base_linked.ssa_blake3, "ssa").unwrap(),
            elf_text_blake3: *blake3::hash(&linked_code).as_bytes(),
            stmt_blake3: decode_hex_32(&base_linked.stmt_blake3, "stmt").unwrap(),
            callee_count: 0,
        };
        let (linked_v2_json, linked_v2_b3) = build_v2_release_receipt_json_for_test(
            ApprovedSourceClosure::Linked,
            &linked_subject,
            &linked_exp,
            &base_linked.axioms,
        );
        let mut forged_linked = serde_json::to_value(&base_linked).unwrap();
        forged_linked["trust_model"] = json!(RELEASE_TRUST_MODEL);
        verify_strict_bundle(&linked_node, &linked_code, forged_linked)
            .expect_err("forged v1-only linked receipt claiming RELEASE_TRUST_MODEL MUST fail");

        let mut linked_v2_val = serde_json::to_value(&base_linked).unwrap();
        linked_v2_val["trust_model"] = json!(RELEASE_TRUST_MODEL);
        linked_v2_val["release_receipt_blake3"] = json!(linked_v2_b3);
        linked_v2_val["release_receipt"] = linked_v2_json;
        let linked_v2_att = verify_strict_bundle(&linked_node, &linked_code, linked_v2_val)
            .expect("valid v2 linked receipt MUST pass linkset strict verification");
        assert_eq!(linked_v2_att.trust_model(), RELEASE_TRUST_MODEL);

        // -----------------------------------------------------------------
        // 3. StoreWorld v2 triple-kernel receipts (both built-in and `ssa:*`)
        // -----------------------------------------------------------------
        let sw_code = [0x53u8, 0x48, 0x83, 0xec, 0x60, 0x48, 0x83, 0xc4, 0x60, 0x5b, 0xc3, 0x90];
        let sw_axioms = vec!["propext".to_string(), "Quot.sound".to_string()];
        let sw_exp = blake3_domain("noble-test-sw-v2-exp/v1", &sw_code);

        for (tag, program, fn_name, ssa_opt) in [
            ("impl_s1_v2_sw_builtin", "wire_echo_be", "wire_echo_be", None),
            (
                "impl_s1_v2_sw_ssa",
                "ssa:custom_sw",
                "custom_sw",
                Some(blake3_domain("noble-test-sw-ssa/v1", b"custom_sw")),
            ),
        ] {
            let sw_node = make_leaf_node(tag, &sw_code, 104, None, 2);
            let sw_stmt = blake3_domain("noble-test-sw-stmt/v1", tag.as_bytes());
            let sw_receipt = VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: RELEASE_TRUST_MODEL.to_string(),
                program: program.to_string(),
                fn_name: fn_name.to_string(),
                ssa_blake3: ssa_opt.clone(),
                stmt_blake3: sw_stmt.clone(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: blake3_domain("noble-test-sw-elf/v1", tag.as_bytes()),
                extraction_mode: Some(
                    crate::pcc_store_world::StoreWorldExtractionMode::StaticPvhVaddr,
                ),
                caller_len: sw_code.len(),
                linked_text_len: sw_code.len(),
                frame_bytes: 96,
                static_stack_bound_bytes: 104,
                linked_text_blake3: hash_pcc_text_bytes(&sw_code),
                raw_linked_text_blake3: blake3::hash(&sw_code).to_hex().to_string(),
                verified_linked_text_hex: noble_ssa::pcc_ssa::bytes_to_hex(&sw_code),
                vaddr_start: 0x20_1000,
                vaddr_end: 0x20_1000 + sw_code.len() as u64,
                callees: vec![],
                call_sites: vec![],
                transitive_isa_required: vec![],
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 55,
                axioms: sw_axioms.clone(),
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 40,
                        nanoda_declarations_checked: 120,
                        nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                        leanexport_ms: 10,
                        exported_bytes: 8192,
                        export_blake3: sw_exp.clone(),
                        export_format_version: "3.1.2".to_string(),
                        axioms: sw_axioms.clone(),
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 120,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: vec![],
                    },
                ),
                builtin_manifest_blake3: None,
                base_cert_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            };

            // Forged v1-only StoreWorld claiming RELEASE_TRUST_MODEL without release_receipt -> MUST fail!
            verify_strict_bundle(
                &sw_node,
                &sw_code,
                serde_json::to_value(&sw_receipt).unwrap(),
            )
            .expect_err("forged v1-only StoreWorld receipt claiming RELEASE_TRUST_MODEL MUST fail");

            let ssa_b3 = match ssa_opt.as_deref() {
                Some(h) => decode_hex_32(h, "ssa").unwrap(),
                None => [0u8; 32],
            };
            let sw_subject = Subject::StoreWorld {
                fn_name: fn_name.to_string(),
                ssa_blake3: ssa_b3,
                elf_text_blake3: *blake3::hash(&sw_code).as_bytes(),
                stmt_blake3: decode_hex_32(&sw_stmt, "stmt").unwrap(),
            };
            let (sw_v2_json, sw_v2_b3) = build_v2_release_receipt_json_for_test(
                ApprovedSourceClosure::StoreWorld,
                &sw_subject,
                &sw_exp,
                &sw_axioms,
            );
            let mut sw_v2_val = serde_json::to_value(&sw_receipt).unwrap();
            sw_v2_val["release_receipt_blake3"] = json!(sw_v2_b3);
            sw_v2_val["release_receipt"] = sw_v2_json;
            let sw_v2_att = verify_strict_bundle(&sw_node, &sw_code, sw_v2_val)
                .expect("valid v2 StoreWorld receipt MUST pass linkset strict verification");
            assert_eq!(sw_v2_att.trust_model(), RELEASE_TRUST_MODEL);

            let mut single_manifest = LinksetManifest {
                schema: LINKSET_SCHEMA.to_string(),
                root_idx: 0,
                nodes: vec![sw_node],
                edges: vec![],
                rx_page_budget: 4,
                rx_page_size: Some(4096),
                rx_byte_budget: Some(16384),
                heap_budget: 0,
                max_instances: 1,
                root_max_stack_bytes: Some(1024),
                state_token_aliases: vec![],
                linkset_blake3: None,
            };
            single_manifest.linkset_blake3 = Some(compute_linkset_blake3(&single_manifest));
            let admitted = admit_linkset_with_receipts(
                &single_manifest,
                &default_policy(),
                &[sw_v2_att],
                true,
            )
            .expect("admit_linkset_with_receipts MUST admit valid v2 StoreWorld receipt");
            assert!(admitted.admitted);
        }

        // -----------------------------------------------------------------
        // 4. VerifyMemPccReceipt remains strictly dual-only (rejects RELEASE_TRUST_MODEL)
        // -----------------------------------------------------------------
        let mem_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let mem_node = make_leaf_node("impl_s1_mem_dual_only", &mem_code, 0, Some(8), 3);
        let mut mem_rec = make_mem_pcc_receipt(
            "mem_dual_only",
            &mem_code,
            ProofMode::Bounded,
            ProofScope::LoopFree,
            8,
            false,
            false,
        );
        mem_rec.trust_model = RELEASE_TRUST_MODEL.to_string();
        verify_strict_bundle(
            &mem_node,
            &mem_code,
            serde_json::to_value(&mem_rec).unwrap(),
        )
        .expect_err("VerifyMemPccReceipt MUST stay strictly dual-only and reject RELEASE_TRUST_MODEL");

        // -----------------------------------------------------------------
        // 5. Full linkset admission succeeds for both v2 triple-kernel and legacy v1 nodes!
        // -----------------------------------------------------------------
        let mut v2_leaf_manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 0,
            nodes: vec![leaf_node.clone()],
            edges: vec![],
            rx_page_budget: 4,
            rx_page_size: Some(4096),
            rx_byte_budget: Some(16384),
            heap_budget: 0,
            max_instances: 1,
            root_max_stack_bytes: Some(1024),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        v2_leaf_manifest.linkset_blake3 = Some(compute_linkset_blake3(&v2_leaf_manifest));
        let admitted_v2 = admit_linkset_with_receipts(
            &v2_leaf_manifest,
            &default_policy(),
            &[leaf_v2_att],
            true,
        )
        .expect("v2 leaf receipt MUST admit cleanly");
        assert!(admitted_v2.admitted);
        let admitted_v1 = admit_linkset_with_receipts(
            &v2_leaf_manifest,
            &default_policy(),
            &[leaf_v1_att],
            true,
        )
        .expect("legacy v1 leaf receipt MUST still admit cleanly");
        assert!(admitted_v1.admitted);

        let mut v2_linked_manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 0,
            nodes: vec![linked_node],
            edges: vec![],
            rx_page_budget: 4,
            rx_page_size: Some(4096),
            rx_byte_budget: Some(16384),
            heap_budget: 0,
            max_instances: 1,
            root_max_stack_bytes: Some(1024),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        v2_linked_manifest.linkset_blake3 = Some(compute_linkset_blake3(&v2_linked_manifest));
        let admitted_linked = admit_linkset_with_receipts(
            &v2_linked_manifest,
            &default_policy(),
            &[linked_v2_att],
            true,
        )
        .expect("v2 linked receipt MUST admit cleanly");
        assert!(admitted_linked.admitted);
    }

    #[test]
    fn from_live_release_evidence_binds_certified_max_stack_bytes_and_rejects_mismatch_or_none() {
        let artifact = vec![0x31u8, 0xC0, 0xC3]; // xor eax, eax; ret
        let elf_b3 = *blake3::hash(&artifact).as_bytes();
        let sw_closure = decode_hex_32(
            ApprovedSourceClosure::StoreWorld.pinned_source_closure_blake3(),
            "sw_closure",
        )
        .expect("pinned StoreWorld closure hex");
        let subject = Subject::StoreWorld {
            fn_name: "os_nvme_boot_init_exec".to_string(),
            ssa_blake3: [0x11u8; 32],
            elf_text_blake3: elf_b3,
            stmt_blake3: [0x22u8; 32],
        };

        // 1. POSITIVE: matching certified_max_stack_bytes (136 B) succeeds and records 136 B.
        let ev_ok = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subject.clone(),
            vec!["sw_store_world_pcc_sound".to_string()],
            sw_closure,
            Some(136),
        );
        let rec_ok = ReleaseReceipt::from_evidence(&ev_ok);
        let att_ok = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_nvme_boot_init",
                evidence: &ev_ok,
                receipt: &rec_ok,
                artifact_bytes: &artifact,
                caller_len: artifact.len(),
                proved_stack_bound: 136,
                embedded_callees: Vec::new(),
                call_sites: Vec::new(),
            },
        )
        .expect("matching ReleaseEvidence certified_max_stack_bytes MUST succeed");
        assert_eq!(att_ok.proved_stack_bound(), Some(136));

        // 2. NEGATIVE A: mismatched caller proved_stack_bound (64 != 136) FAILS CLOSED!
        let err_mismatch = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_nvme_boot_init",
                evidence: &ev_ok,
                receipt: &rec_ok,
                artifact_bytes: &artifact,
                caller_len: artifact.len(),
                proved_stack_bound: 64,
                embedded_callees: Vec::new(),
                call_sites: Vec::new(),
            },
        )
        .expect_err("mismatched proved_stack_bound MUST fail closed");
        assert_eq!(err_mismatch.code, E_LINKSET_BINDING_MISMATCH);
        assert!(
            err_mismatch.message.contains("certified_max_stack_bytes"),
            "error should explain certified_max_stack_bytes mismatch: {}",
            err_mismatch.message
        );

        // 3. NEGATIVE B: ReleaseEvidence lacking certified_max_stack_bytes (`None`) FAILS CLOSED!
        let ev_none = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subject,
            vec!["sw_store_world_pcc_sound".to_string()],
            sw_closure,
            None,
        );
        let rec_none = ReleaseReceipt::from_evidence(&ev_none);
        let err_none = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_nvme_boot_init",
                evidence: &ev_none,
                receipt: &rec_none,
                artifact_bytes: &artifact,
                caller_len: artifact.len(),
                proved_stack_bound: 136,
                embedded_callees: Vec::new(),
                call_sites: Vec::new(),
            },
        )
        .expect_err("ReleaseEvidence without certified_max_stack_bytes MUST fail closed");
        assert_eq!(err_none.code, E_LINKSET_BINDING_MISMATCH);
    }

    #[test]
    fn from_live_release_evidence_composed_nvme_auth_parametric_dynamic_stack_and_negative_controls(
    ) {
        use crate::pcc_elf::bytes_to_hex;
        use crate::release::check::COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM;

        let mut artifact = vec![0x90u8; 10_368 + 64];
        artifact[10_368 + 63] = 0xC3;
        let elf_b3 = *blake3::hash(&artifact).as_bytes();
        let child3_bytes = &artifact[10_368..];
        let child3_b3 = *blake3::hash(child3_bytes).as_bytes();
        let child3_ssa = *blake3::hash(b"s3-linkset-test-child3-ssa").as_bytes();
        let root_ssa = *blake3::hash(b"s3-linkset-test-root-ssa").as_bytes();
        let stmt_b3 = *blake3::hash(b"s3-linkset-test-stmt").as_bytes();
        let import_id = *blake3::hash(b"s3-linkset-test-import-id").as_bytes();
        let bad_child3_code = *blake3::hash(b"s3-linkset-test-bad-child3-code").as_bytes();
        let param_closure = decode_hex_32(
            ApprovedSourceClosure::ComposedNvmeAuthParametric.pinned_source_closure_blake3(),
            "param_closure",
        )
        .expect("pinned ComposedNvmeAuthParametric closure hex");

        let mk_embedded_callees = |child3_offset: u64, child3_code: [u8; 32]| {
            let c0 = &artifact[2976..2976 + 569];
            let c1 = &artifact[3552..3552 + 2727];
            let c2 = &artifact[6288..6288 + 4072];
            vec![
                VerifiedEmbeddedCallee {
                    fn_name: "os_nvme_boot_init_exec".to_string(),
                    code_blake3: blake3::hash(c0).to_hex().to_string(),
                    text_blake3: hash_pcc_text_bytes(c0),
                    ssa_blake3: blake3::hash(b"s3-linkset-test-c0-ssa").to_hex().to_string(),
                    contract_blake3: None,
                    text_offset: Some(2976),
                    text_size_bytes: Some(569),
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: 569,
                    }],
                },
                VerifiedEmbeddedCallee {
                    fn_name: "os_cap_arena_exec".to_string(),
                    code_blake3: blake3::hash(c1).to_hex().to_string(),
                    text_blake3: hash_pcc_text_bytes(c1),
                    ssa_blake3: blake3::hash(b"s3-linkset-test-c1-ssa").to_hex().to_string(),
                    contract_blake3: None,
                    text_offset: Some(3552),
                    text_size_bytes: Some(2727),
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: 2727,
                    }],
                },
                VerifiedEmbeddedCallee {
                    fn_name: "os_gpu_compositor_auth_exec".to_string(),
                    code_blake3: blake3::hash(c2).to_hex().to_string(),
                    text_blake3: hash_pcc_text_bytes(c2),
                    ssa_blake3: blake3::hash(b"s3-linkset-test-c2-ssa").to_hex().to_string(),
                    contract_blake3: None,
                    text_offset: Some(6288),
                    text_size_bytes: Some(4072),
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: 4072,
                    }],
                },
                VerifiedEmbeddedCallee {
                    fn_name: "os_nvme_queue_alt_exec".to_string(),
                    code_blake3: bytes_to_hex(&child3_code),
                    text_blake3: hash_pcc_text_bytes(child3_bytes),
                    ssa_blake3: bytes_to_hex(&child3_ssa),
                    contract_blake3: None,
                    text_offset: Some(child3_offset),
                    text_size_bytes: Some(child3_bytes.len()),
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: child3_bytes.len() as u64,
                    }],
                },
            ]
        };

        let mk_call_sites = |callees: &[VerifiedEmbeddedCallee]| -> Vec<VerifiedCallSiteInfo> {
            callees
                .iter()
                .enumerate()
                .map(|(i, c)| VerifiedCallSiteInfo {
                    site_id: format!("site_{i}"),
                    callee_index: i,
                    callee_fn: c.fn_name.clone(),
                    callee_code_blake3: c.code_blake3.clone(),
                    callee_ssa_blake3: c.ssa_blake3.clone(),
                    callee_contract_blake3: None,
                })
                .collect()
        };

        // 1. POSITIVE: dynamic stacks across the full valid envelope (e.g., 856 -> 1112, 1200 -> 1360, 1376 -> 1536)
        for (cand_stack, expected_root_peak) in [(856u64, 1_112u64), (1_200, 1_360), (1_376, 1_536)]
        {
            let subj = Subject::ComposedNvmeAuthParametric {
                fn_name: "os_step_root_nvme_auth_exec".to_string(),
                ssa_blake3: root_ssa,
                elf_text_blake3: elf_b3,
                stmt_blake3: stmt_b3,
                cand_nvme_ssa_blake3: child3_ssa,
                cand_nvme_import_id: import_id,
                cand_nvme_bytes_blake3: child3_b3,
                cand_nvme_stack_bytes: cand_stack,
                root_peak_stack_bytes: expected_root_peak,
                connected_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
                callee_count: 4,
            };
            let ev = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
                subj,
                vec![COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string()],
                param_closure,
                Some(expected_root_peak),
            );
            let rec = ReleaseReceipt::from_evidence(&ev);
            let callees = mk_embedded_callees(10_368, child3_b3);
            let sites = mk_call_sites(&callees);
            let att = NodeReceiptAttestation::from_live_release_evidence(
                LiveReleaseEvidenceAttestationInput {
                    impl_id: "impl_os_step_root_nvme_auth",
                    evidence: &ev,
                    receipt: &rec,
                    artifact_bytes: &artifact,
                    caller_len: 2_966,
                    proved_stack_bound: expected_root_peak,
                    embedded_callees: callees,
                    call_sites: sites,
                },
            )
            .expect("valid dynamic-stack ComposedNvmeAuthParametric evidence MUST succeed");
            assert_eq!(att.proved_stack_bound(), Some(expected_root_peak));
        }

        // 2. NEGATIVE A: Child 3 stack > 1,376 B (e.g., 1,384 -> root 1,544 > 1,536) MUST fail closed!
        let subj_over = Subject::ComposedNvmeAuthParametric {
            fn_name: "os_step_root_nvme_auth_exec".to_string(),
            ssa_blake3: root_ssa,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            cand_nvme_ssa_blake3: child3_ssa,
            cand_nvme_import_id: import_id,
            cand_nvme_bytes_blake3: child3_b3,
            cand_nvme_stack_bytes: 1_384,
            root_peak_stack_bytes: 1_544,
            connected_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
            callee_count: 4,
        };
        let ev_over = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subj_over,
            vec![COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string()],
            param_closure,
            Some(1_544),
        );
        let rec_over = ReleaseReceipt::from_evidence(&ev_over);
        let callees_over = mk_embedded_callees(10_368, child3_b3);
        let sites_over = mk_call_sites(&callees_over);
        let err_over = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_os_step_root_nvme_auth",
                evidence: &ev_over,
                receipt: &rec_over,
                artifact_bytes: &artifact,
                caller_len: 2_966,
                proved_stack_bound: 1_544,
                embedded_callees: callees_over,
                call_sites: sites_over,
            },
        )
        .expect_err("Child 3 stack > 1,376 B MUST fail closed");
        assert_eq!(err_over.code, E_LINKSET_BINDING_MISMATCH);

        // 3. NEGATIVE B: wrong Child 3 offset (10,384 != 10,368), even when artifact bytes at
        //    [10,384..10,384+64) hash to `child3_b3`, MUST fail closed at `E_LINKSET_BINDING_MISMATCH`!
        let mut shifted_artifact = vec![0x90u8; 10_384 + 64];
        shifted_artifact[10_384..10_384 + 64].copy_from_slice(child3_bytes);
        let shifted_elf_b3 = *blake3::hash(&shifted_artifact).as_bytes();
        let subj_shifted = Subject::ComposedNvmeAuthParametric {
            fn_name: "os_step_root_nvme_auth_exec".to_string(),
            ssa_blake3: root_ssa,
            elf_text_blake3: shifted_elf_b3,
            stmt_blake3: stmt_b3,
            cand_nvme_ssa_blake3: child3_ssa,
            cand_nvme_import_id: import_id,
            cand_nvme_bytes_blake3: child3_b3,
            cand_nvme_stack_bytes: 1_200,
            root_peak_stack_bytes: 1_360,
            connected_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
            callee_count: 4,
        };
        let ev_shifted = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subj_shifted,
            vec![COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string()],
            param_closure,
            Some(1_360),
        );
        let rec_shifted = ReleaseReceipt::from_evidence(&ev_shifted);
        let callees_off = mk_embedded_callees(10_384, child3_b3);
        let sites_off = mk_call_sites(&callees_off);
        let err_off = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_os_step_root_nvme_auth",
                evidence: &ev_shifted,
                receipt: &rec_shifted,
                artifact_bytes: &shifted_artifact,
                caller_len: 2_966,
                proved_stack_bound: 1_360,
                embedded_callees: callees_off,
                call_sites: sites_off,
            },
        )
        .expect_err("wrong Child 3 offset MUST fail closed");
        assert_eq!(err_off.code, E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH);
        assert!(
            err_off.message.contains("off=Some(10384)"),
            "expected Child 3 offset mismatch error, got: {}",
            err_off.message
        );

        // 4. NEGATIVE C: wrong Child 3 code hash MUST fail closed!
        let subj_ok = Subject::ComposedNvmeAuthParametric {
            fn_name: "os_step_root_nvme_auth_exec".to_string(),
            ssa_blake3: root_ssa,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            cand_nvme_ssa_blake3: child3_ssa,
            cand_nvme_import_id: import_id,
            cand_nvme_bytes_blake3: child3_b3,
            cand_nvme_stack_bytes: 1_200,
            root_peak_stack_bytes: 1_360,
            connected_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
            callee_count: 4,
        };
        let ev_ok = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subj_ok,
            vec![COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string()],
            param_closure,
            Some(1_360),
        );
        let rec_ok = ReleaseReceipt::from_evidence(&ev_ok);
        let callees_hash = mk_embedded_callees(10_368, bad_child3_code);
        let sites_hash = mk_call_sites(&callees_hash);
        let err_hash = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: "impl_os_step_root_nvme_auth",
                evidence: &ev_ok,
                receipt: &rec_ok,
                artifact_bytes: &artifact,
                caller_len: 2_966,
                proved_stack_bound: 1_360,
                embedded_callees: callees_hash,
                call_sites: sites_hash,
            },
        )
        .expect_err("mismatched Child 3 code hash MUST fail closed");
        assert_eq!(err_hash.code, E_LINKSET_EMBEDDED_SLICE_HASH_MISMATCH);
    }
}
