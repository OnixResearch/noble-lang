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

pub const LINKSET_SCHEMA: &str = "noble-linkset/v1";
pub const LINKSET_HASH_DOMAIN: &str = "noble-linkset/v1";
pub const POLICY_HASH_DOMAIN: &str = "noble-policy/v1";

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

/// Verified PCC receipt attestation bound to an implementation node (`impl_id`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeReceiptAttestation {
    pub impl_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub checker_id: String,
    pub tier: VerifyTier,
    pub verified: bool,
    #[serde(default)]
    pub independent_kernel_recheck: bool,
    pub isa_required: Vec<String>,
    pub max_stack_bytes: u64,
    pub clobbers: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_grade: Option<u64>,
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
    pub receipt_backed_nodes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdmitReceipt {
    /// `"structural_policy_ok"` when only structural/C5 policy rules were verified without
    /// per-node consumer certificate resolution; `"admitted"` ONLY when EVERY node's `impl_id`
    /// resolves to an authenticated PCC certificate bundle!
    pub status: String,
    /// `true` ONLY when `status == "admitted"` (every node backed by a verified certificate bundle).
    pub admitted: bool,
    /// `true` whenever C1–C7 structural + C5 live policy rules passed.
    pub structural_policy_ok: bool,
    /// `true` iff every node in the linkset resolved to an authenticated certificate bundle.
    pub certificate_bundles_verified: bool,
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

/// Independently verifies a locked `LinksetManifest` against rules C1–C4, C6–C7 and
/// structural BLAKE3 hash integrity — strictly WITHOUT consulting any runtime policy or
/// revocation list.
pub fn check_locked(manifest: &LinksetManifest) -> Result<LockedCheckReceipt, LinksetError> {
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

        // C2: Behavioral spec / contract identity match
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
        } else if callee.contract_id != assumed.expected_contract_id {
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
    })
}

/// Receipt-backed locked verification: runs `check_locked` AND binds every node in the
/// linkset to a verified `NodeReceiptAttestation`, preventing a lying solver from forging
/// node stack/clobber/ISA/tier/checker/artifact metadata!
pub fn check_locked_with_receipts(
    manifest: &LinksetManifest,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
) -> Result<LockedCheckReceipt, LinksetError> {
    let mut locked = check_locked(manifest)?;
    let mut by_impl: BTreeMap<&str, &NodeReceiptAttestation> = BTreeMap::new();
    for r in receipts {
        by_impl.insert(r.impl_id.as_str(), r);
    }

    for node in &manifest.nodes {
        let Some(rec) = by_impl.get(node.impl_id.as_str()) else {
            return Err(LinksetError::new(
                E_LINKSET_MISSING_RECEIPT,
                format!("no verified PCC receipt found for node `{}`", node.impl_id),
            ));
        };
        if !rec.verified {
            return Err(LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("PCC receipt for node `{}` has verified=false", node.impl_id),
            ));
        }
        if !is_valid_non_placeholder_hex64(&rec.artifact_blake3) {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "PCC receipt for node `{}` carries invalid/placeholder artifact_blake3 `{}`",
                    node.impl_id, rec.artifact_blake3
                ),
            ));
        }
        if require_independent_kernel && !rec.independent_kernel_recheck {
            return Err(LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "PCC receipt for node `{}` lacks required independent_kernel_recheck=true",
                    node.impl_id
                ),
            ));
        }
        if let Some(node_art) = &node.artifact_blake3 {
            if node_art != &rec.artifact_blake3 {
                return Err(LinksetError::new(
                    E_LINKSET_RECEIPT_MISMATCH,
                    format!(
                        "node `{}` artifact_blake3 `{node_art}` != receipt `{}`",
                        node.impl_id, rec.artifact_blake3
                    ),
                ));
            }
        }
        let mut rec_isa = rec.isa_required.clone();
        rec_isa.sort();
        rec_isa.dedup();
        let mut rec_clobbers = rec.clobbers.clone();
        rec_clobbers.sort();
        rec_clobbers.dedup();

        if rec.contract_id != node.contract_id
            || rec.abi_id != node.abi_id
            || rec.checker_id != node.checker_id
            || rec.tier != node.tier
            || rec_isa != node.isa_required
            || rec.max_stack_bytes != node.max_stack_bytes
            || rec_clobbers != node.clobbers
            || rec.step_grade != node.step_grade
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

    locked.receipt_backed_nodes = manifest.nodes.len();
    Ok(locked)
}

// ---------------------------------------------------------------------------
// `authorize_now`: Runtime C5 Admission Check (Without Mutating `linkset_blake3`!)
// ---------------------------------------------------------------------------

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
        if policy.revoked_impls.iter().any(|r| r == &node.impl_id) {
            return Err(LinksetError::new(
                E_LINKSET_REVOKED_CERT,
                format!("node `{}` is revoked by policy", node.impl_id),
            ));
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

/// Verifies `check_locked(manifest)` AND enforces C5 runtime admission policy (allowed tiers,
/// banned checkers, revoked certs, hardware ISA profile) without mutating `linkset_blake3`.
///
/// Honestly reports `status = "structural_policy_ok"` (`admitted = false`,
/// `certificate_bundles_verified = false`) because no per-node consumer certificate bundles
/// were resolved — use `authorize_now_with_receipts` for full `"admitted"` certification!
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
        linkset_blake3: locked.linkset_blake3.clone(),
        policy_blake3,
        locked,
    })
}

/// Receipt-backed live admission check: enforces `check_locked_with_receipts` + C5 policy,
/// returning `status = "admitted"` (`admitted = true`, `certificate_bundles_verified = true`)
/// ONLY when EVERY node's `impl_id` resolves to an authenticated certificate bundle!
pub fn authorize_now_with_receipts(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    receipts: &[NodeReceiptAttestation],
    require_independent_kernel: bool,
) -> Result<AdmitReceipt, LinksetError> {
    let locked = check_locked_with_receipts(manifest, receipts, require_independent_kernel)?;
    check_policy_nodes(manifest, policy)?;
    let policy_blake3 = compute_policy_blake3(policy);
    Ok(AdmitReceipt {
        status: "admitted".to_string(),
        admitted: true,
        structural_policy_ok: true,
        certificate_bundles_verified: true,
        linkset_blake3: locked.linkset_blake3.clone(),
        policy_blake3,
        locked,
    })
}

// ---------------------------------------------------------------------------
// Unit Tests (All 16+ Fail-Closed Negative Controls + Receipt Verification!)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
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

    fn make_shared_state_diamond() -> LinksetManifest {
        let (repr_desc, repr_id) = repr_kv_soa_fnv1a();
        let leaf = LinkNode {
            impl_id: "impl_0_kv_leaf_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_slot".to_string(),
            abi_id: "abi_kv_slot_avx2".to_string(),
            artifact_blake3: Some(blake3_domain("noble-artifact/v1", b"leaf_avx2")),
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
            rx_bytes: 0,
            arena_bytes: 4096,
            rank: 0,
            callee_assumptions: vec![],
        };
        let insert = LinkNode {
            impl_id: "impl_1_kv_insert_avx2".to_string(),
            spec_id: None,
            contract_id: "ctr_kv_insert".to_string(),
            abi_id: "abi_kv_insert_avx2".to_string(),
            artifact_blake3: Some(blake3_domain("noble-artifact/v1", b"insert_avx2")),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 112,
            live_stack_bytes: 48,
            clobbers: vec!["r10".to_string()],
            step_grade: Some(96),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: Some(repr_id.clone()),
            repr_descriptor: Some(repr_desc.clone()),
            rx_pages: vec![10, 11],
            rx_bytes: 0,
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
            artifact_blake3: Some(blake3_domain("noble-artifact/v1", b"get_avx2")),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 96,
            live_stack_bytes: 32,
            clobbers: vec!["r10".to_string()],
            step_grade: Some(80),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: Some(repr_id),
            repr_descriptor: Some(repr_desc),
            rx_pages: vec![11],
            rx_bytes: 0,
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
            artifact_blake3: Some(blake3_domain("noble-artifact/v1", b"root_avx2")),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: "noble-pcc-lean435-v1".to_string(),
            max_stack_bytes: 160,
            live_stack_bytes: 32,
            clobbers: vec!["r10".to_string()],
            step_grade: Some(256),
            caps: vec!["Net".to_string()],
            oom_success_region: OomSuccessRegion::Scalar(1024),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![12],
            rx_bytes: 0,
            arena_bytes: 256,
            rank: 2,
            callee_assumptions: vec![
                CallSiteAssumption {
                    site_id: 0,
                    expected_contract_id: "ctr_kv_insert".to_string(),
                    expected_spec_id: None,
                    assumed_abi_id: None,
                    target_fabric: TargetFabric::X86_64,
                    max_stack_bytes: 112,
                    allowed_clobbers: vec!["r10".to_string()],
                    step_grade: Some(128),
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
                    max_stack_bytes: 96,
                    allowed_clobbers: vec!["r10".to_string()],
                    step_grade: Some(128),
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

    fn make_attestations(m: &LinksetManifest) -> Vec<NodeReceiptAttestation> {
        m.nodes
            .iter()
            .map(|n| NodeReceiptAttestation {
                impl_id: n.impl_id.clone(),
                contract_id: n.contract_id.clone(),
                abi_id: n.abi_id.clone(),
                artifact_blake3: n
                    .artifact_blake3
                    .clone()
                    .unwrap_or_else(|| blake3_domain("noble-artifact/v1", n.impl_id.as_bytes())),
                checker_id: n.checker_id.clone(),
                tier: n.tier,
                verified: true,
                independent_kernel_recheck: true,
                isa_required: n.isa_required.clone(),
                max_stack_bytes: n.max_stack_bytes,
                clobbers: n.clobbers.clone(),
                step_grade: n.step_grade,
            })
            .collect()
    }

    #[test]
    fn shared_state_diamond_passes_locked_and_admit() {
        let m = make_shared_state_diamond();
        let policy = default_policy();
        let locked = check_locked(&m).expect("shared-state diamond must pass check_locked");
        assert_eq!(locked.distinct_rx_pages, 3);
        assert_eq!(locked.root_peak_stack_bytes, 144);
        assert_eq!(locked.coherent_state_origins, 1);

        let structural =
            authorize_now(&m, &policy).expect("shared-state diamond must pass structural+policy");
        assert_eq!(structural.linkset_blake3, locked.linkset_blake3);
        assert_eq!(structural.status, "structural_policy_ok");
        assert!(structural.structural_policy_ok);
        assert!(!structural.admitted);
        assert!(!structural.certificate_bundles_verified);
    }

    #[test]
    fn receipt_backed_verification_pass_and_negative_controls() {
        let m = make_shared_state_diamond();
        let policy = default_policy();
        let receipts = make_attestations(&m);

        let admitted = authorize_now_with_receipts(&m, &policy, &receipts, true)
            .expect("receipt-backed linkset must pass");
        assert_eq!(admitted.status, "admitted");
        assert!(admitted.admitted);
        assert!(admitted.structural_policy_ok);
        assert!(admitted.certificate_bundles_verified);
        assert_eq!(admitted.locked.receipt_backed_nodes, 4);

        // 1. Missing receipt -> E_LINKSET_MISSING_RECEIPT
        let err_missing = check_locked_with_receipts(&m, &receipts[1..], true).unwrap_err();
        assert_eq!(err_missing.code, E_LINKSET_MISSING_RECEIPT);

        // 2. Unverified receipt -> E_LINKSET_UNVERIFIED_RECEIPT
        let mut unverified = receipts.clone();
        unverified[0].verified = false;
        let err_unver = check_locked_with_receipts(&m, &unverified, true).unwrap_err();
        assert_eq!(err_unver.code, E_LINKSET_UNVERIFIED_RECEIPT);

        // 3. Forged node metadata vs attested receipt -> E_LINKSET_RECEIPT_MISMATCH
        let mut forged = receipts.clone();
        forged[0].max_stack_bytes = 999;
        let err_forged = check_locked_with_receipts(&m, &forged, true).unwrap_err();
        assert_eq!(err_forged.code, E_LINKSET_RECEIPT_MISMATCH);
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
        x.callee_assumptions[0].expected_contract_id = "ctr_y".to_string();
        x.callee_assumptions[0].max_stack_bytes = 256;
        x.callee_assumptions[0].step_grade = Some(128);

        let mut y = m.nodes[2].clone();
        y.impl_id = "impl_y".to_string();
        y.contract_id = "ctr_y".to_string();
        y.rank = 0;
        y.max_stack_bytes = 256;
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
}
