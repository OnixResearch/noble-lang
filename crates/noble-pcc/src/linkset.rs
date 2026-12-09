#![forbid(unsafe_code)]
//! NSSA-2D / Step 2: TRUSTED Canonical Linkset & Certified Root-Graph Admission Authority
//! (`crates/noble-pcc/src/linkset.rs`).
//!
//! Legacy offline JSON receipt-bundle ingestion (`OfflineNodeReceiptConsistency`,
//! `PccReceiptBundle`, `verify_pcc_receipt_value`, legacy leaf/linked/mem/scalar-ELF receipt
//! verification) lives in `crates/noble-pcc-legacy/src/linkset_offline.rs`.
//!
//! In `noble-pcc`, `NodeReceiptAttestation` can ONLY be minted from live `ReleaseEvidence`
//! (`from_live_release_evidence`) — zero offline JSON receipt parsing inside the core TCB!

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};

use noble_ssa::identity::{canonical_json_bytes, compute_repr_id as compute_repr_id_result};
pub use noble_ssa::identity::{ReprDescriptor, DOMAIN_REPR as REPR_HASH_DOMAIN};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_store_world_ir::{
    validate_code_body_subranges, CodeBodySubrange, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::os_roles::{ExactImportCatalog, SwImportEntry, SwImportId};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::bridge_audit::decode_direct_call_rel32_sites;
use crate::loader_image::{LoaderImage, RxRange, StaticPvh};
use crate::pcc_linked::VerifiedCallSiteInfo;
use crate::pcc_report::validate_non_placeholder_digest;
use crate::refinement_store::ProofScope;
#[cfg(test)]
use crate::release::check::decode_hex_32;
use crate::release::check::{
    ReleaseEvidence, Subject, COMPOSED_NVME_AUTH_E2E_THEOREM,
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

/// Verified embedded callee metadata retained from `VerifyLinkedPccReceipt` (`pcc_linked.rs`)
/// and `VerifyStoreWorldPccReceipt` (`pcc_store_world.rs`) for bidirectional manifest-vs-receipt
/// dependency graph closure and embedded-child revocation (R21 P0-1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedEmbeddedCallee {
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
    pub body_subranges: Vec<CodeBodySubrange>,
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
#[doc(hidden)]
pub struct VerifiedReceiptCore {
    pub impl_id: String,
    pub derived_impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub target_fabric: TargetFabric,
    pub artifact_blake3: String,
    pub code_blake3: String,
    pub verified_artifact_bytes: u64,
    pub ssa_blake3: String,
    #[serde(skip)]
    pub canonical_callee_ssa_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub behavioral_contract_blake3: Option<String>,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub impl_cert_blake3: String,
    pub receipt_envelope_blake3: String,
    pub receipt_schema: String,
    pub receipt_blake3: String,
    pub checker_id: String,
    pub tier: VerifyTier,
    pub verified: bool,
    pub independent_kernel_recheck: bool,
    #[serde(skip)]
    pub v2_release_receipt_validated: bool,
    pub trust_model: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proved_stack_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proved_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proved_caller_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bounded_step_bound: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    pub receipt_proved_isa_required: BTreeSet<String>,
    pub proved_isa_required: BTreeSet<String>,
    pub clobbers: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub embedded_callees: Vec<VerifiedEmbeddedCallee>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub verified_call_sites: Vec<VerifiedCallSiteInfo>,
    #[serde(skip)]
    pub origin: ReceiptVerificationOrigin,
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

    pub fn authority(&self) -> AttestationAuthority {
        self.authority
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
            Subject::Leaf { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
            | Subject::Linked { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
            | Subject::StoreWorldConnectedNvme { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
            | Subject::GpuConnectedE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
            | Subject::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
            | Subject::StoreWorldRegallocLinked { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
            | Subject::TransitionSpec { spec_name: _, spec_blake3: _, stmt_blake3: _ }
            | Subject::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, target_theorem_ast_blake3: _ }
            | Subject::StoreWorldSuperopt { fn_name: _, kernel: _, elf_text_blake3: _, stmt_blake3: _ } => {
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

    #[cfg(test)]
    pub(crate) fn for_store_world_receipt_unit_test(
        impl_id: &str,
        rec: &crate::pcc_store_world::VerifyStoreWorldPccReceipt,
    ) -> Self {
        let code_bytes = noble_ssa::nssa_call_ir::hex_to_bytes(&rec.verified_linked_text_hex)
            .expect("valid test hex bytes");
        let ssa_b3_str = rec
            .ssa_blake3
            .as_deref()
            .expect("test VerifyStoreWorldPccReceipt must have ssa_blake3");
        let ssa_b3 = decode_hex_32(ssa_b3_str, "ssa_blake3").expect("valid test ssa_blake3");
        let elf_b3 = *blake3::hash(&code_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&rec.stmt_blake3, "stmt_blake3")
            .unwrap_or_else(|_| *blake3::hash(rec.stmt_blake3.as_bytes()).as_bytes());
        let closure_b3 = decode_hex_32(
            ApprovedSourceClosure::StoreWorld.pinned_source_closure_blake3(),
            "source_closure_blake3",
        )
        .expect("pinned StoreWorld closure hex");
        let subject = Subject::StoreWorld {
            fn_name: rec.fn_name.clone(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
        };
        let ev = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            subject,
            vec!["sw_store_world_pcc_sound".to_string()],
            closure_b3,
            Some(rec.static_stack_bound_bytes as u64),
        );
        let rc = ReleaseReceipt::from_evidence(&ev);
        let embedded_callees: Vec<VerifiedEmbeddedCallee> = rec
            .callees
            .iter()
            .map(|c| VerifiedEmbeddedCallee {
                fn_name: c.name.clone(),
                code_blake3: c.raw_text_blake3.clone(),
                text_blake3: c.text_blake3.clone(),
                ssa_blake3: c.ssa_blake3.clone(),
                contract_blake3: None,
                text_offset: Some(u64::try_from(c.target_offset).expect("target_offset fits in u64")),
                text_size_bytes: Some(c.byte_len),
                body_subranges: c.body_subranges.clone(),
            })
            .collect();
        Self::from_live_release_evidence(LiveReleaseEvidenceAttestationInput {
            impl_id,
            evidence: &ev,
            receipt: &rc,
            artifact_bytes: &code_bytes,
            caller_len: rec.caller_len,
            proved_stack_bound: rec.static_stack_bound_bytes as u64,
            embedded_callees,
            call_sites: rec.call_sites.clone(),
        })
        .expect("for_store_world_receipt_unit_test must mint valid NodeReceiptAttestation")
    }
}

pub fn verify_tier_to_identity_tier(tier: VerifyTier) -> noble_ssa::identity::VerificationTier {
    match tier {
        VerifyTier::T1NativeBytes => noble_ssa::identity::VerificationTier::T1NativeBytes,
        VerifyTier::T1RtlHardware => noble_ssa::identity::VerificationTier::T1RtlHardware,
        VerifyTier::T2PortableBytecode => noble_ssa::identity::VerificationTier::T2PortableBytecode,
        VerifyTier::T3AccelIr => noble_ssa::identity::VerificationTier::T3AccelIr,
    }
}

pub fn canonical_abi_clobbers_for_fabric(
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

pub struct VerifierIdentityInputs<'a> {
    pub ssa_blake3: &'a str,
    pub stmt_blake3: &'a str,
    pub semantics_blake3: &'a str,
    pub artifact_blake3: &'a str,
    pub target_fabric: TargetFabric,
    pub proved_stack_bound: Option<u64>,
    pub proved_step_bound: Option<u64>,
    pub proved_isa_required: &'a BTreeSet<String>,
    pub checker_id: &'a str,
    pub tier: VerifyTier,
}

pub fn derive_in_process_node_identity_from_inputs(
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

/// Canonical domain-separated `noble-linkset-receipt-envelope/v1` commitment binding a linkset
/// node's metadata AND canonical Layer-4 `impl_cert_blake3` (`noble-impl-cert/v1`) to a concrete
/// verified PCC receipt (`receipt_schema`, `receipt_blake3`, `code_blake3`).
///
/// Uses dedicated domain tag `PCC_RECEIPT_ENVELOPE_DOMAIN` (`"noble-linkset-receipt-envelope/v1"`),
/// strictly disjoint from canonical Layer-4 `noble_ssa::identity::DOMAIN_IMPL_CERT`
/// (`"noble-impl-cert/v1"`).
pub fn derive_in_process_node_identity(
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
    let peak_stack = compute_dag_peak_stack(
        manifest,
        &edge_by_site,
        |idx| manifest.nodes[idx].live_stack_bytes,
        "",
    )?;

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


fn compute_dag_peak_stack(
    manifest: &LinksetManifest,
    edge_by_site: &BTreeMap<(usize, u64), &LinkEdge>,
    base_stack: impl Fn(usize) -> u64,
    label_prefix: &str,
) -> Result<Vec<u64>, LinksetError> {
    let mut order: Vec<usize> = (0..manifest.nodes.len()).collect();
    order.sort_by_key(|&i| manifest.nodes[i].rank);
    let mut peak_stack = vec![0u64; manifest.nodes.len()];
    for u_idx in order {
        let node = &manifest.nodes[u_idx];
        let mut peak = base_stack(u_idx);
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
                            "{label_prefix}stack arithmetic overflow at `{}`[site {}]",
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
                    "node `{}` {label_prefix}peak stack {peak} exceeds max_stack_bytes {}",
                    node.impl_id, node.max_stack_bytes
                ),
            ));
        }
        peak_stack[u_idx] = peak;
    }
    Ok(peak_stack)
}

pub fn validate_non_placeholder_digest_linkset(val: &str, field_name: &str) -> Result<(), LinksetError> {
    validate_non_placeholder_digest(val, field_name)
        .map_err(|e| LinksetError::new(E_LINKSET_UNVERIFIED_RECEIPT, e.message))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptVerificationOrigin {
    InProcess,
    ExternalOfflineOrCommitment,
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
pub fn validate_receipt_call_sites(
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
pub fn validate_embedded_callee_geometry(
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
    let verified_peak_stack = compute_dag_peak_stack(
        manifest,
        &edge_by_site,
        |idx| manifest.nodes[idx].live_stack_bytes.max(proved_stack_by_idx[idx]),
        "verified ",
    )?;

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


#[doc(hidden)]
pub fn check_locked_with_verified_cores_for_legacy(
    manifest: &LinksetManifest,
    cores: &[&VerifiedReceiptCore],
    require_independent_kernel: bool,
) -> Result<LockedCheckReceipt, LinksetError> {
    check_locked_with_verified_cores_inner(manifest, cores, require_independent_kernel, None)
}

#[doc(hidden)]
pub fn check_policy_nodes_for_legacy(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
) -> Result<(), LinksetError> {
    check_policy_nodes(manifest, policy)
}

#[doc(hidden)]
pub fn check_policy_verified_cores_for_legacy(
    cores: &[&VerifiedReceiptCore],
    policy: &AdmitPolicy,
) -> Result<(), LinksetError> {
    check_policy_verified_cores(cores, policy)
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

enum SwCallSiteWalkMode<'a> {
    V2 {
        import_catalog: &'a ExactImportCatalog,
        import_id_to_impl_id: &'a BTreeMap<SwImportId, String>,
        builtin_name_to_impl_id: &'a BTreeMap<String, String>,
    },
    V1 {
        callee_name_to_impl_id: &'a BTreeMap<String, String>,
    },
}

fn walk_sw_stmt_call_sites_unified(
    stmt: &StoreWorldStmt,
    prog: &StoreWorldSsaProgram,
    mode: &SwCallSiteWalkMode<'_>,
    next_site_id: &mut u64,
    out: &mut Vec<ParsedCallSwSite>,
) -> Result<(), LinksetError> {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp { op: _, dst: _, lhs: _, rhs: _ }
        | StoreWorldStmt::Load { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::Store { rc: _, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::StoreBE { rc: _, width: _, base: _, idx: _, val: _ } => Ok(()),
        StoreWorldStmt::Call { dst: _, callee_idx, callee_hash, args: _ } => {
            let (entry, name_map) = match mode {
                SwCallSiteWalkMode::V2 { builtin_name_to_impl_id, .. } => (
                    prog.callees()
                        .iter()
                        .find(|c| c.callee_idx == *callee_idx)
                        .ok_or_else(|| {
                            LinksetError::new(
                                E_GRAPH_THREE_WAY_SITE_MISMATCH,
                                format!("StoreWorld AST Call references unknown callee_idx {callee_idx}"),
                            )
                        })?,
                    *builtin_name_to_impl_id,
                ),
                SwCallSiteWalkMode::V1 { callee_name_to_impl_id } => (
                    prog.callees().get(*callee_idx).ok_or_else(|| {
                        LinksetError::new(
                            E_GRAPH_THREE_WAY_SITE_MISMATCH,
                            format!("StoreWorld AST Call references out-of-range callee_idx {callee_idx}"),
                        )
                    })?,
                    *callee_name_to_impl_id,
                ),
            };
            let impl_id = name_map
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
        StoreWorldStmt::CallSW { dst: _, callee_idx, callee_hash, args: _ } => {
            let (impl_id, selector) = match mode {
                SwCallSiteWalkMode::V2 {
                    import_catalog,
                    import_id_to_impl_id,
                    builtin_name_to_impl_id: _,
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
                    let cat_entry = import_catalog.resolve_selector(callee_hash.as_str()).map_err(|e| {
                        LinksetError::new(
                            E_GRAPH_THREE_WAY_SITE_MISMATCH,
                            format!("failed resolving portable SwImportId `{callee_hash}`: {e}"),
                        )
                    })?;
                    let import_id = cat_entry.import_id();
                    let impl_id = import_id_to_impl_id.get(&import_id).cloned().ok_or_else(|| {
                        LinksetError::new(
                            E_GRAPH_THREE_WAY_SITE_MISMATCH,
                            format!(
                                "portable SwImportId `{import_id}` (`{}`) has no mapped impl_id in graph binding table",
                                cat_entry.diagnostic_label()
                            ),
                        )
                    })?;
                    (impl_id, ParsedCallSelector::PortableSwImport(import_id))
                }
                SwCallSiteWalkMode::V1 { callee_name_to_impl_id } => {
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
                    (
                        impl_id,
                        ParsedCallSelector::RawArtifactBlake3(callee_hash.as_str().to_string()),
                    )
                }
            };
            let site_id = *next_site_id;
            *next_site_id = next_site_id.checked_add(1).ok_or_else(|| {
                LinksetError::new(E_GRAPH_THREE_WAY_SITE_MISMATCH, "site_id overflow")
            })?;
            out.push(ParsedCallSwSite {
                site_id,
                callee_impl_id: impl_id,
                selector,
            });
            Ok(())
        }
        StoreWorldStmt::IfNz { cond: _, then_body, else_body } => {
            walk_sw_stmt_call_sites_unified(then_body, prog, mode, next_site_id, out)?;
            walk_sw_stmt_call_sites_unified(else_body, prog, mode, next_site_id, out)
        }
        StoreWorldStmt::ForLoop { count_slot: _, iter_slot: _, body } => {
            walk_sw_stmt_call_sites_unified(body, prog, mode, next_site_id, out)
        }
        StoreWorldStmt::Pair(a, b) => {
            walk_sw_stmt_call_sites_unified(a, prog, mode, next_site_id, out)?;
            walk_sw_stmt_call_sites_unified(b, prog, mode, next_site_id, out)
        }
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
    walk_sw_stmt_call_sites_unified(
        stmt,
        prog,
        &SwCallSiteWalkMode::V2 {
            import_catalog,
            import_id_to_impl_id,
            builtin_name_to_impl_id,
        },
        next_site_id,
        out,
    )
}

fn walk_sw_stmt_call_sites(
    stmt: &StoreWorldStmt,
    prog: &StoreWorldSsaProgram,
    callee_name_to_impl_id: &BTreeMap<String, String>,
    next_site_id: &mut u64,
    out: &mut Vec<ParsedCallSwSite>,
) -> Result<(), LinksetError> {
    walk_sw_stmt_call_sites_unified(
        stmt,
        prog,
        &SwCallSiteWalkMode::V1 {
            callee_name_to_impl_id,
        },
        next_site_id,
        out,
    )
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
    use crate::pcc_elf::{
        PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
        PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
    };
    use crate::pcc_report::REQUIRED_NANODA_STACK_BYTES;
    use crate::pcc_store_world::{
        VerifyStoreWorldPccReceipt, PCC_STORE_WORLD_RECEIPT_SCHEMA,
        PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
    };
    use noble_ssa::nssa_call_ir::CalleeRegistry;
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

        let attest = |impl_id: &str, rec: &crate::pcc_store_world::VerifyStoreWorldPccReceipt| -> NodeReceiptAttestation {
            NodeReceiptAttestation::for_store_world_receipt_unit_test(impl_id, rec)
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

            let attest = |impl_id: &str, rec: &crate::pcc_store_world::VerifyStoreWorldPccReceipt| -> NodeReceiptAttestation {
                NodeReceiptAttestation::for_store_world_receipt_unit_test(impl_id, rec)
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
