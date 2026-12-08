#![forbid(unsafe_code)]
//! Single-Input PCC Release Verification Authority (`crates/noble-pcc/src/release/check.rs`).
//!
//! Structural Anti-Regression Invariants (Astra 6.2 Plan Audit §1):
//! - ONE single-input release authority:
//!   `ReleaseChecker::certify(&self, input: BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial>`
//! - NO detached `(&Subject, &Module)` pairing! `BoundObligation<'_>` has strictly PRIVATE fields
//!   and family-specific `pub(crate)` constructors (`for_leaf`, `for_linked`,
//!   `for_store_world_builtin`, `for_store_world_ssa`, `for_store_world_regalloc`) that take ONE
//!   consumer-parsed program + extracted artifact bytes + resolved callees or allocation map and
//!   internally derive:
//!   1. the exact consumer-owned Lean module source,
//!   2. the exact expected exported Lean theorem declarations AND Lean proposition type ASTs
//!      (checked directly inside the `leanexport` NDJSON consumed by `nanoda_bin`),
//!   3. the exact exported artifact byte-list definitions checked byte-for-byte in `leanexport`,
//!   4. the exact `Subject` identity (`artifact_blake3`, `claim_id`, `canonical_ssa_blake3`).
//! - FORBIDDEN: NO constructor taking raw Lean text, caller-authored statement digest, caller
//!   success flags (`lean_exit_ok: true`), or an independently rendered module!
//! - `DualKernelObservation` is strictly private inside `release::runner`; `evaluate_release_gate`
//!   is strictly private inside `release::check`.
//! - NONE of `BoundObligation`, `ReleaseEvidence`, `ReleaseChecker` derive `Deserialize` or `Default`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    Blake3Hex, CalleeMemoryEffect, CalleeOrigin, IsaRequirement, ParsedScalarCallFn,
};
use noble_ssa::nssa_store_world_ir::{
    StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::pcc_elf::{LeanTrustOptions, PINNED_LEAN_435_BINARY_SHA256};
use crate::pcc_leaf::{
    compute_leaf_ssa_blake3, compute_leaf_stmt_blake3, render_leaf_verification_lean, LeafKernel,
};
use crate::pcc_linked::{
    all_callees_support_inclusive_resource_sound, compute_linked_module_name,
    render_linked_pcc_lean_and_canonical_stmt, AdmittedCalleeOlean, CanonicalCalleeIdentifiers,
    VerifiedOleanBytes,
};
use crate::pcc_store_world::{
    compute_store_world_contract_core_digest, render_store_world_pcc_lean_module,
    render_store_world_ssa_pcc_lean_and_canonical_stmt, AdmittedStoreWorldCalleeOlean,
    AuthenticatedSwCalleeBinding, CanonicalStoreWorldCalleeIds, StoreWorldProgram,
    VerifiedStoreWorldCalleeInfo, DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
    PCC_STORE_WORLD_STMT_DOMAIN,
};
use crate::pcc_store_world_regalloc::{
    render_regalloc_linked_pcc_lean_module, render_regalloc_pcc_lean_module,
    validate_and_build_consumer_plan_and_prog, RegallocAllocMapInput, RenderedDirectCalleeMeta,
    RenderedTransitiveChildMeta, ValidatedLinkedRegallocPlan,
    DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS, PCC_REGALLOC_STMT_DOMAIN,
};

use super::custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, PinnedToolchain, ReleaseBasePin, ReleaseDenial,
    SourceSnapshot, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
use super::runner::{
    run_private_dual_kernel_check, DualKernelObservation, ExpectedBinderSpec,
    ExpectedByteDefSpec, ExpectedConjunctSpec, ExpectedExprSpec, ExpectedLetSpec,
    ExpectedTheoremSpec, LeanFailureFamily, ReleaseRunRequest,
};

static CHECKER_SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

/// Decode a canonical 64-character lowercase/uppercase hexadecimal BLAKE3 digest into raw 32 bytes.
pub fn decode_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let trimmed = hex.trim();
    if trimmed.len() != 64 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_INVALID_HEX_DIGEST",
            format!(
                "field `{field}` must be a 64-char hex digest, got {} bytes",
                trimmed.len()
            ),
        ));
    }
    let mut out = [0u8; 32];
    let bytes = trimmed.as_bytes();
    for i in 0..32 {
        let hi = (bytes[i * 2] as char).to_digit(16).ok_or_else(|| {
            ReleaseDenial::new(
                "E_RELEASE_INVALID_HEX_DIGEST",
                format!("field `{field}` contains non-hex character"),
            )
        })?;
        let lo = (bytes[i * 2 + 1] as char).to_digit(16).ok_or_else(|| {
            ReleaseDenial::new(
                "E_RELEASE_INVALID_HEX_DIGEST",
                format!("field `{field}` contains non-hex character"),
            )
        })?;
        out[i] = ((hi << 4) | lo) as u8;
    }
    Ok(out)
}

/// Single release-authority predicate checking whether `trust` + `lean_binary_sha256` +
/// semantics/base/callee-store pins satisfy pinned release custody.
///
/// Exhaustively destructures `LeanTrustOptions` with ZERO `..` wildcards.
pub fn is_release_pinned_trust(
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> bool {
    let LeanTrustOptions {
        ref expected_lean_sha256,
        ref expected_libleanshared_sha256,
        allow_unpinned_lean,
        allow_unpinned_semantics,
        expected_source_closure: _,
        expected_olean_blake3: _,
        require_pinned_oleans: _,
        allow_unpinned_base_cache,
    } = *trust;

    if !semantics_pinned
        || !base_oleans_authenticated
        || !callee_store_pinned
        || allow_unpinned_lean
        || allow_unpinned_semantics
        || allow_unpinned_base_cache
        || expected_lean_sha256.is_some()
        || expected_libleanshared_sha256.is_some()
    {
        return false;
    }
    lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256
}

/// Single release-authority `trust_model` classifier with a caller-selected pinned mode label.
pub fn classify_trust_model_with_label(
    pinned_mode_label: &str,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    if !is_release_pinned_trust(
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    ) {
        "unpinned-dev".to_string()
    } else {
        pinned_mode_label.to_string()
    }
}

/// Single release-authority `trust_model` classifier shared by all PCC verifiers.
pub fn classify_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    let label = if independent_kernel {
        RELEASE_TRUST_MODEL
    } else {
        "lean4.35-only"
    };
    classify_trust_model_with_label(
        label,
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    )
}

/// Domain tag for canonical `Subject::claim_id`.
pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";

/// Closed enum of PCC verification subjects carrying ONLY typed artifact digests & metadata.
///
/// Explicitly forbids raw Lean text, tactics, search paths, or caller success callbacks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    Leaf {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    Linked {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        callee_count: usize,
    },
    StoreWorld {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    StoreWorldConnectedNvme {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
    },
    GpuConnectedE2E {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
    },
    StoreWorldRegalloc {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    StoreWorldRegallocLinked {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        callee_count: usize,
    },
    ComposedNvmeAuthE2E {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
        callee_count: usize,
    },
    ComposedNvmeAuthParametric {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        cand_nvme_ssa_blake3: [u8; 32],
        cand_nvme_import_id: [u8; 32],
        cand_nvme_bytes_blake3: [u8; 32],
        cand_nvme_stack_bytes: u64,
        root_peak_stack_bytes: u64,
        connected_theorem: String,
        callee_count: usize,
    },
    TransitionSpec {
        spec_name: String,
        spec_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
}

impl Subject {
    pub const fn kind_tag(&self) -> &'static str {
        match self {
            Self::Leaf {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            } => "leaf",
            Self::Linked {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                callee_count: _,
            } => "linked",
            Self::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            } => "store_world",
            Self::StoreWorldConnectedNvme {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            } => "store_world",
            Self::GpuConnectedE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            } => "store_world",
            Self::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            } => "store_world_regalloc",
            Self::StoreWorldRegallocLinked {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                callee_count: _,
            } => "store_world_regalloc_linked",
            Self::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            } => "composed_nvme_auth_e2e",
            Self::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            } => "composed_nvme_auth_parametric",
            Self::TransitionSpec {
                spec_name: _,
                spec_blake3: _,
                stmt_blake3: _,
            } => "transition_spec",
        }
    }

    /// Derive the canonical 32-byte artifact BLAKE3 digest directly from `Subject`
    /// with exhaustive field matching (ZERO `..` struct wildcards).
    pub fn artifact_blake3(&self) -> [u8; 32] {
        match self {
            Self::Leaf {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
            } => *elf_text_blake3,
            Self::Linked {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                callee_count: _,
            } => *elf_text_blake3,
            Self::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
            } => *elf_text_blake3,
            Self::StoreWorldConnectedNvme {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
            } => *elf_text_blake3,
            Self::GpuConnectedE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
            } => *elf_text_blake3,
            Self::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
            } => *elf_text_blake3,
            Self::StoreWorldRegallocLinked {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                callee_count: _,
            } => *elf_text_blake3,
            Self::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            } => *elf_text_blake3,
            Self::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            } => *elf_text_blake3,
            Self::TransitionSpec {
                spec_name: _,
                spec_blake3,
                stmt_blake3: _,
            } => *spec_blake3,
        }
    }

    /// Deterministically compute the canonical `claim_id` over every field of `Subject`
    /// plus `source_closure_blake3` (ZERO `..` struct wildcards!).
    pub fn claim_id(&self, source_closure_blake3: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(RELEASE_CLAIM_ID_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(source_closure_blake3);
        match self {
            Self::Leaf {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                h.update(b"leaf\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::Linked {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                callee_count,
            } => {
                h.update(b"linked\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::StoreWorld {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                h.update(b"store_world\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::StoreWorldConnectedNvme {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                connected_theorem,
            } => {
                h.update(b"store_world_connected_nvme\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(connected_theorem.as_bytes());
                h.update(&[0u8]);
            }
            Self::GpuConnectedE2E {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                connected_theorem,
            } => {
                h.update(b"gpu_connected_e2e\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(connected_theorem.as_bytes());
                h.update(&[0u8]);
            }
            Self::StoreWorldRegalloc {
                fn_name,
                ssa_blake3,
                alloc_map_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                h.update(b"store_world_regalloc\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(alloc_map_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::StoreWorldRegallocLinked {
                fn_name,
                ssa_blake3,
                alloc_map_blake3,
                elf_text_blake3,
                stmt_blake3,
                callee_count,
            } => {
                h.update(b"store_world_regalloc_linked\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(alloc_map_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::ComposedNvmeAuthE2E {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                connected_theorem,
                callee_count,
            } => {
                h.update(b"composed_nvme_auth_e2e\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(connected_theorem.as_bytes());
                h.update(&[0u8]);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::ComposedNvmeAuthParametric {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
                cand_nvme_ssa_blake3,
                cand_nvme_import_id,
                cand_nvme_bytes_blake3,
                cand_nvme_stack_bytes,
                root_peak_stack_bytes,
                connected_theorem,
                callee_count,
            } => {
                h.update(b"composed_nvme_auth_parametric\0");
                h.update(fn_name.as_bytes());
                h.update(&[0u8]);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(cand_nvme_ssa_blake3);
                h.update(cand_nvme_import_id);
                h.update(cand_nvme_bytes_blake3);
                h.update(&cand_nvme_stack_bytes.to_le_bytes());
                h.update(&root_peak_stack_bytes.to_le_bytes());
                h.update(connected_theorem.as_bytes());
                h.update(&[0u8]);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::TransitionSpec {
                spec_name,
                spec_blake3,
                stmt_blake3,
            } => {
                h.update(b"transition_spec\0");
                h.update(spec_name.as_bytes());
                h.update(&[0u8]);
                h.update(spec_blake3);
                h.update(stmt_blake3);
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Single bound verification obligation accepted by `ReleaseChecker::certify`.
///
/// - Strictly PRIVATE fields
/// - NO `Deserialize`, NO `Default`
/// - Constructed ONLY by family-specific `pub(crate)` binders inside `release/check.rs` from ONE
///   consumer-parsed program + extracted artifact bytes + resolved callees / alloc map!
/// - Internally derives the Lean module, expected theorem type signatures, expected byte-list
///   definitions, and `Subject` identity together so caller-detached subject/module pairing is
///   impossible at compile time!
#[derive(Debug)]
pub struct BoundObligation<'a> {
    approved_closure: ApprovedSourceClosure,
    proof_dir: &'a Path,
    subject: Subject,
    mod_name: String,
    lean_source: String,
    stmt_blake3: String,
    expected_theorems: Vec<ExpectedTheoremSpec>,
    expected_byte_defs: Vec<ExpectedByteDefSpec>,
    print_axioms_targets: Vec<String>,
    extra_staged_callees: Vec<(String, Vec<u8>)>,
    certified_max_stack_bytes: Option<u64>,
    failure_family: LeanFailureFamily,
    paranoid_min_timeout_ms: u64,
}

/// Parameters for binding a `StoreWorldRegallocLinked` release obligation.
pub(crate) struct StoreWorldRegallocLinkedObligationInput<'a> {
    pub(crate) parsed: &'a StoreWorldSsaProgram,
    pub(crate) validated_plan: &'a ValidatedLinkedRegallocPlan,
    pub(crate) alloc_map_raw: &'a [u8],
    pub(crate) elf_text_bytes: &'a [u8],
    pub(crate) sw_store: Option<&'a StoreWorldCalleeStore>,
    pub(crate) proof_dir: &'a Path,
}

/// Parameters for binding a `Linked` scalar-call release obligation.
pub(crate) struct LinkedObligationInput<'a> {
    pub(crate) parsed: &'a ParsedScalarCallFn,
    pub(crate) resolved_offsets: &'a [usize],
    pub(crate) caller_len: usize,
    pub(crate) linked_image_bytes: &'a [u8],
    pub(crate) verified_callees_count: usize,
    pub(crate) caller_memory_effect: CalleeMemoryEffect,
    pub(crate) caller_isa_required: IsaRequirement,
    pub(crate) expected_static_stack_bytes: usize,
    pub(crate) export_lifted: bool,
    pub(crate) admitted_callees: &'a [AdmittedCalleeOlean],
    pub(crate) proof_dir: &'a Path,
}

/// Parameters for binding a `StoreWorld` built-in release obligation.
pub(crate) struct StoreWorldBuiltinObligationInput<'a> {
    pub(crate) program: StoreWorldProgram,
    pub(crate) fn_name: &'a str,
    pub(crate) caller_len: usize,
    pub(crate) linked_image_bytes: &'a [u8],
    pub(crate) verified_callees: &'a [VerifiedStoreWorldCalleeInfo],
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Parameters for binding a `StoreWorld` SSA release obligation.
pub(crate) struct StoreWorldSsaObligationInput<'a> {
    pub(crate) parsed: &'a StoreWorldSsaProgram,
    pub(crate) fn_name: &'a str,
    pub(crate) caller_len: usize,
    pub(crate) linked_image_bytes: &'a [u8],
    pub(crate) verified_callees: &'a [VerifiedStoreWorldCalleeInfo],
    pub(crate) direct_sw_bindings: &'a BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    pub(crate) sw_store: Option<&'a StoreWorldCalleeStore>,
    pub(crate) admitted_sw_oleans: &'a [AdmittedStoreWorldCalleeOlean],
    pub(crate) export_lifted: bool,
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Parameters for binding a connected end-to-end NVMe `StoreWorld` release obligation
/// (`os_nvme_queue.nssa` + extracted `0x0020d000` bytes + pinned `NobleNvmeConnectedE2E.lean`
/// bridge theorem `consumer_sw_pcc_sound_connected_e2e`).
pub(crate) struct StoreWorldConnectedNvmeObligationInput<'a> {
    pub(crate) parsed: &'a StoreWorldSsaProgram,
    pub(crate) fn_name: &'a str,
    pub(crate) extracted_bytes: &'a [u8],
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Canonical connected E2E theorem name checked by `BoundObligation::for_store_world_connected_nvme`.
pub const CONNECTED_NVME_E2E_THEOREM: &str = "consumer_sw_pcc_sound_connected_e2e";

/// Domain tag for canonical `stmt_blake3` of connected NVMe obligations.
const PCC_CONNECTED_NVME_STMT_DOMAIN: &str = "noble-pcc-connected-nvme-stmt/v1";

/// Canonical disclosed residual assumptions for `StoreWorldConnectedNvme` evidence.
pub const CONNECTED_NVME_E2E_ASSUMPTIONS: [&str; 3] = [
    "single-core-if=0",
    "nvme-controller-phase-compliance",
    "wx-4kib-pvh-loader",
];

/// Parameters for binding a connected end-to-end GPU compositor `StoreWorld` release obligation
/// (`os_gpu_compositor.nssa` + extracted `0x0020e000` `4,070 B` bytes + pinned
/// `NobleGpuConnectedE2E.lean` theorem `NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified`).
pub(crate) struct GpuConnectedE2EObligationInput<'a> {
    pub(crate) parsed: &'a StoreWorldSsaProgram,
    pub(crate) fn_name: &'a str,
    pub(crate) extracted_bytes: &'a [u8],
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Canonical connected E2E theorem name checked by `BoundObligation::for_gpu_connected_e2e`.
pub const CONNECTED_GPU_E2E_THEOREM: &str =
    "NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified";

/// Domain tag for canonical `stmt_blake3` of connected GPU obligations.
const PCC_CONNECTED_GPU_STMT_DOMAIN: &str = "noble-pcc-connected-gpu-stmt/v1";

/// Canonical disclosed residual assumptions for `GpuConnectedE2E` evidence.
pub const CONNECTED_GPU_E2E_ASSUMPTIONS: [&str; 3] = [
    "single-core-if=0",
    "ring0-authenticated-caller-cap",
    "wx-4kib-pvh-loader",
];

/// Parameters for binding the Step 2 composed authorized NVMe root release obligation
/// (`os_step_root_nvme_auth_v2.nssa` + extracted `13,891 B` linked root + all 4 extracted
/// certified child byte slices + pinned `NobleComposedNvmeAuthE2E.lean`).
pub(crate) struct ComposedNvmeAuthE2EObligationInput<'a> {
    pub(crate) parsed: &'a StoreWorldSsaProgram,
    pub(crate) fn_name: &'a str,
    pub(crate) linked_root_bytes: &'a [u8],
    pub(crate) child_bytes: [&'a [u8]; 4],
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Canonical closed 4-child compositional E2E theorem name checked by
/// `BoundObligation::for_composed_nvme_auth_e2e`.
pub const COMPOSED_NVME_AUTH_E2E_THEOREM: &str =
    "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified";

/// Domain tag for canonical `stmt_blake3` of Step 2 composed authorized NVMe E2E obligations.
const PCC_COMPOSED_NVME_AUTH_E2E_STMT_DOMAIN: &str = "noble-pcc-composed-nvme-auth-e2e-stmt/v1";

/// Canonical disclosed residual assumptions for `ComposedNvmeAuthE2E` shipping PVH evidence.
pub const COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS: [&str; 4] = [
    "single-core-if=0",
    "nvme-controller-phase-compliance",
    "wx-4kib-pvh-loader",
    "audited-composed-nvme-hardware-bridge",
];

/// Parameters for binding the Step 3 candidate-parametric composed authorized NVMe root release
/// obligation (`os_step_root_nvme_auth_v2.nssa` with Child 3 substituted to `cand_nvme_import_id`
/// + consumer-parsed `cand_nvme_prog` + zero-hint extracted `cand_nvme_bytes` & `linked_root_bytes`
/// + pinned `NobleNvmeQueueReflectiveSem.lean`).
pub(crate) struct ComposedNvmeAuthParametricObligationInput<'a> {
    pub(crate) cand_root_prog: &'a StoreWorldSsaProgram,
    pub(crate) cand_nvme_prog: &'a StoreWorldSsaProgram,
    pub(crate) cand_nvme_import_id_hex: &'a str,
    pub(crate) fn_name: &'a str,
    pub(crate) linked_root_bytes: &'a [u8],
    pub(crate) pinned_child_bytes: [&'a [u8]; 3],
    pub(crate) cand_nvme_bytes: &'a [u8],
    pub(crate) cand_nvme_stack_bytes: usize,
    pub(crate) root_peak_stack_bytes: usize,
    pub(crate) proof_dir: &'a Path,
}

/// Canonical closed monomorphic theorem exported by the consumer-generated Step 3 parametric
/// module (`ComposedNvmeAuthParametricPccVerify`) discharging all 11 premises of
/// `NobleNvmeQueueReflectiveSem.composed_nvme_auth_e2e_parametric_certified_budget1536`.
pub const COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM: &str = "consumer_parametric_e2e_certified";

/// Domain tag for canonical `stmt_blake3` of Step 3 candidate-parametric composed NVMe obligations.
const PCC_COMPOSED_NVME_AUTH_PARAMETRIC_STMT_DOMAIN: &str =
    "noble-pcc-composed-nvme-auth-parametric-stmt/v1";

/// Maximum permitted Child 3 compiled x86_64 code size in bytes (`NobleNvmeQueueReflectiveSem`).
pub const COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES: usize = 4_096;

/// Maximum permitted Child 3 static stack bound in bytes (`152 + 8 + 1376 = 1536`).
pub const COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES: usize = 1_376;

/// Maximum permitted composed root peak static stack bound in bytes (`1536 B`).
pub const COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES: usize = 1_536;

/// Composed root caller live stack (`152 B`) + call return-address overhead (`8 B`).
pub const COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES: usize = 160;

/// Maximum static stack bound across pinned children 0..2 (`max(136, 632, 952) = 952 B`).
pub const COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES: usize = 952;

/// Fixed linked-root byte offset where Child 3 (`candNvmeBytes`) begins (`0x0020_3880 - 0x0020_1000`).
pub const COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET: usize = 10_368;

/// Canonical disclosed residual assumptions for `ComposedNvmeAuthParametric` shipping PVH evidence.
pub const COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS: [&str; 4] = [
    "single-core-if=0",
    "nvme-controller-phase-compliance",
    "wx-4kib-pvh-loader",
    "audited-composed-nvme-hardware-bridge",
];

impl<'a> BoundObligation<'a> {
    /// Family 1 (`Leaf`): bind a proved standalone PIC leaf kernel + extracted ELF bytes.
    pub(crate) fn for_leaf(
        leaf: LeafKernel,
        fn_name: &'a str,
        extracted_bytes: &'a [u8],
        proof_dir: &'a Path,
    ) -> Result<Self, ReleaseDenial> {
        if extracted_bytes.len() != leaf.expected_len() {
            return Err(ReleaseDenial::new(
                "E_PCC_LEAF_BYTES_MISMATCH",
                format!(
                    "leaf `{}` extracted {} bytes, expected canonical length {}",
                    leaf.canonical_name(),
                    extracted_bytes.len(),
                    leaf.expected_len()
                ),
            ));
        }

        let approved_closure = ApprovedSourceClosure::Leaf(leaf);
        let pinned_sem = approved_closure.pinned_family_semantics_blake3();
        let lean_source = render_leaf_verification_lean(leaf, extracted_bytes);
        let stmt_blake3_hex = compute_leaf_stmt_blake3(&lean_source);
        let ssa_blake3_hex = compute_leaf_ssa_blake3(leaf, pinned_sem);
        let mod_name = format!("NoblePccLeaf_{}", leaf.canonical_name());
        let emitted_def_name = format!("emittedBytes_{}", leaf.canonical_name());

        let ssa_b3 = decode_hex_32(&ssa_blake3_hex, "ssa_blake3")?;
        let elf_b3 = *blake3::hash(extracted_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::Leaf {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
        };

        let expected_theorems = vec![
            build_leaf_soundness_theorem_spec(leaf),
            ExpectedTheoremSpec::ExactListUInt8Eq {
                name: "emittedBytes_eq_proved".to_string(),
                lhs_const: emitted_def_name.clone(),
                rhs_const: leaf.lean_bytes_ident().to_string(),
            },
        ];
        let expected_byte_defs = vec![ExpectedByteDefSpec {
            def_name: emitted_def_name,
            is_chunked_list: false,
            expected_bytes: extracted_bytes.to_vec(),
        }];
        let print_axioms_targets = vec![
            leaf.lean_theorem_ident().to_string(),
            "emittedBytes_eq_proved".to_string(),
        ];

        Ok(Self {
            approved_closure,
            proof_dir,
            subject,
            mod_name,
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: None,
            failure_family: LeanFailureFamily::Leaf,
            paranoid_min_timeout_ms: 180_000,
        })
    }

    /// Family 2 (`Linked`): bind ONE consumer-parsed `ParsedScalarCallFn` + extracted linked ELF
    /// image bytes + resolved callee offsets/oleans.
    pub(crate) fn for_linked(input: LinkedObligationInput<'a>) -> Result<Self, ReleaseDenial> {
        let LinkedObligationInput {
            parsed,
            resolved_offsets,
            caller_len,
            linked_image_bytes,
            verified_callees_count,
            caller_memory_effect,
            caller_isa_required,
            expected_static_stack_bytes,
            export_lifted,
            admitted_callees,
            proof_dir,
        } = input;

        if caller_len > linked_image_bytes.len() {
            return Err(ReleaseDenial::new(
                "E_PCC_LINKED_VERIFICATION_FAILED",
                format!(
                    "caller_len ({caller_len}) exceeds linked_image_bytes length ({})",
                    linked_image_bytes.len()
                ),
            ));
        }
        let caller_bytes = &linked_image_bytes[..caller_len];
        let approved_closure = ApprovedSourceClosure::Linked;
        let pinned_sem = approved_closure.pinned_family_semantics_blake3();
        let raw_linked_blake3 = blake3::hash(linked_image_bytes).to_hex().to_string();
        let linked_text_blake3 = hash_pcc_text_bytes(linked_image_bytes);

        let mod_name = compute_linked_module_name(
            parsed,
            parsed.params.len(),
            expected_static_stack_bytes,
            caller_memory_effect,
            caller_isa_required,
            &linked_text_blake3,
            pinned_sem,
        )
        .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;

        let (lean_source, stmt_blake3_hex, static_stack_bound_bytes) =
            render_linked_pcc_lean_and_canonical_stmt(
                &mod_name,
                parsed,
                resolved_offsets,
                caller_bytes,
                linked_image_bytes,
                &raw_linked_blake3,
                export_lifted,
            )
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;

        if static_stack_bound_bytes != expected_static_stack_bytes {
            return Err(ReleaseDenial::new(
                "E_PCC_LINKED_STACK_BOUND_MISMATCH",
                format!(
                    "rendered static stack bound ({static_stack_bound_bytes} B) disagrees with expected ({expected_static_stack_bytes} B)"
                ),
            ));
        }

        let ssa_b3 = decode_hex_32(&parsed.canonical_ssa_blake3, "ssa_blake3")?;
        let elf_b3 = *blake3::hash(linked_image_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;
        let subject = Subject::Linked {
            fn_name: parsed.fn_name.clone(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            callee_count: verified_callees_count,
        };

        let stack_u64 = static_stack_bound_bytes as u64;
        let prog_const = format!("{mod_name}Prog");
        let entry_pre_const = format!("{mod_name}EntryPre");
        let chunks_const = format!("{mod_name}LinkedImageChunks");
        let callees_const = format!("{mod_name}LinkedCallees");

        let theorem_name = format!("{mod_name}_linked_binary_sound");
        let nonvac_name = format!("{mod_name}_entry_pre_nonvacuous");

        let mut expected_theorems = vec![
            build_linked_sound_theorem_spec(
                &theorem_name,
                stack_u64,
                &prog_const,
                &entry_pre_const,
                &chunks_const,
                &callees_const,
                false,
            ),
            build_nonvacuous_theorem_spec(
                &nonvac_name,
                stack_u64,
                "X86_64CallLinkSem.EntryPreSat",
                &entry_pre_const,
            ),
        ];
        let mut print_axioms_targets = vec![theorem_name, nonvac_name];

        if all_callees_support_inclusive_resource_sound(parsed) {
            let inc_name = format!("{mod_name}_inclusive_resource_sound");
            expected_theorems.push(build_linked_sound_theorem_spec(
                &inc_name,
                stack_u64,
                &prog_const,
                &entry_pre_const,
                &chunks_const,
                &callees_const,
                true,
            ));
            print_axioms_targets.push(inc_name);
        }

        if export_lifted {
            let canon = CanonicalCalleeIdentifiers::from_validated_module(&mod_name)
                .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;
            let frame_thm = canon.lean_frame_theorem().to_string();
            let res_thm = canon.lean_resource_theorem().to_string();
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: frame_thm.clone(),
                expected_leading_foralls: vec![
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.YmmReg".to_string(),
                            "X86_64Avx2Sem.Ymm".to_string(),
                        ],
                    },
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.YmmReg".to_string(),
                            "BitVec".to_string(),
                        ],
                    },
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.KReg".to_string(),
                            "BitVec".to_string(),
                        ],
                    },
                ],
                expected_lets: Vec::new(),
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: Some("X86_64CallLinkSem.CalleeFramePreserving".to_string()),
                expected_conjuncts: Vec::new(),
                required_consts_anywhere: vec![
                    "X86_64CallLinkSem.CalleeFramePreserving".to_string(),
                    "X86_64CallLinkSem.callerToCalleeContract".to_string(),
                    prog_const.clone(),
                    entry_pre_const.clone(),
                ],
            });
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: res_thm.clone(),
                expected_leading_foralls: vec![
                    ExpectedBinderSpec::AppHead {
                        head_const: "Nat".to_string(),
                        required_consts: vec!["Nat".to_string()],
                    },
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.YmmReg".to_string(),
                            "X86_64Avx2Sem.Ymm".to_string(),
                        ],
                    },
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.YmmReg".to_string(),
                            "BitVec".to_string(),
                        ],
                    },
                    ExpectedBinderSpec::Arrow {
                        required_consts: vec![
                            "X86_64Avx2Sem.KReg".to_string(),
                            "BitVec".to_string(),
                        ],
                    },
                ],
                expected_lets: Vec::new(),
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: Some("X86_64CallLinkSem.CalleeResourceSound".to_string()),
                expected_conjuncts: Vec::new(),
                required_consts_anywhere: vec![
                    "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                    format!("{mod_name}_as_linked_callee"),
                ],
            });
            print_axioms_targets.push(frame_thm);
            print_axioms_targets.push(res_thm);
        }

        let expected_byte_defs = vec![ExpectedByteDefSpec {
            def_name: chunks_const,
            is_chunked_list: true,
            expected_bytes: linked_image_bytes.to_vec(),
        }];

        let parsed_imports_self = parsed.callees.iter().any(|c| match &c.origin {
            CalleeOrigin::CertifiedCaller {
                depth: _,
                lean_module,
                lean_linked_callee_fn: _,
                lean_frame_theorem: _,
                lean_resource_theorem: _,
                olean_dir: _,
                olean_blake3: _,
                parsed_fn: _,
            } => lean_module == &mod_name,
            CalleeOrigin::Builtin { kind: _ } => false,
        });
        let extra_staged_callees: Vec<(String, Vec<u8>)> = admitted_callees
            .iter()
            .filter(|c| parsed_imports_self || c.lean_module != mod_name)
            .map(|c| (c.lean_module.clone(), c.olean_bytes().to_vec()))
            .collect();

        Ok(Self {
            approved_closure,
            proof_dir,
            subject,
            mod_name,
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees,
            certified_max_stack_bytes: Some(stack_u64),
            failure_family: LeanFailureFamily::Linked,
            paranoid_min_timeout_ms: 300_000,
        })
    }

    /// Family 3A (`StoreWorld` built-in): bind a canonical `StoreWorldProgram` + extracted ELF bytes.
    pub(crate) fn for_store_world_builtin(
        input: StoreWorldBuiltinObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let StoreWorldBuiltinObligationInput {
            program,
            fn_name,
            caller_len,
            linked_image_bytes,
            verified_callees,
            static_stack_bound_bytes,
            proof_dir,
        } = input;

        if caller_len > linked_image_bytes.len() {
            return Err(ReleaseDenial::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "caller_len ({caller_len}) exceeds linked_image_bytes length ({})",
                    linked_image_bytes.len()
                ),
            ));
        }
        let caller_bytes = &linked_image_bytes[..caller_len];
        let lean_source = render_store_world_pcc_lean_module(
            program,
            caller_bytes,
            linked_image_bytes,
            verified_callees,
        )
        .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;
        let stmt_blake3_hex = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_source.as_bytes());
        let elf_b3 = *blake3::hash(linked_image_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::StoreWorld {
            fn_name: fn_name.to_string(),
            ssa_blake3: [0u8; 32],
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
        };

        let prog_const = format!("X86_64StoreWorldSem.{}", program.lean_prog_ident());
        let entry_pre_const = format!("X86_64StoreWorldSem.{}", program.lean_entry_pre_ident());
        let stack_u64 = static_stack_bound_bytes as u64;

        let expected_theorems = vec![
            build_store_world_sound_theorem_spec(
                "sw_store_world_pcc_sound",
                stack_u64,
                &prog_const,
                &entry_pre_const,
                "swLinkedImageChunks",
                "swLinkedCallees",
                false,
            ),
            build_store_world_sound_theorem_spec(
                "sw_inclusive_resource_sound",
                stack_u64,
                &prog_const,
                &entry_pre_const,
                "swLinkedImageChunks",
                "swLinkedCallees",
                true,
            ),
            build_nonvacuous_theorem_spec(
                "sw_entry_pre_nonvacuous",
                stack_u64,
                "X86_64StoreWorldSem.SWEntryPreSat",
                &entry_pre_const,
            ),
        ];
        let expected_byte_defs = vec![ExpectedByteDefSpec {
            def_name: "swLinkedImageChunks".to_string(),
            is_chunked_list: true,
            expected_bytes: linked_image_bytes.to_vec(),
        }];
        let print_axioms_targets = vec![
            "sw_store_world_pcc_sound".to_string(),
            "sw_inclusive_resource_sound".to_string(),
            "sw_entry_pre_nonvacuous".to_string(),
        ];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::StoreWorld,
            proof_dir,
            subject,
            mod_name: "StoreWorldPccVerify".to_string(),
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: Some(stack_u64),
            failure_family: LeanFailureFamily::StoreWorld,
            paranoid_min_timeout_ms: DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 3B (`StoreWorld` SSA): bind ONE consumer-parsed `StoreWorldSsaProgram` + extracted
    /// ELF bytes + authenticated transitive callees.
    pub(crate) fn for_store_world_ssa(
        input: StoreWorldSsaObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let StoreWorldSsaObligationInput {
            parsed,
            fn_name,
            caller_len,
            linked_image_bytes,
            verified_callees,
            direct_sw_bindings,
            sw_store,
            admitted_sw_oleans,
            export_lifted,
            static_stack_bound_bytes,
            proof_dir,
        } = input;

        if caller_len > linked_image_bytes.len() {
            return Err(ReleaseDenial::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "caller_len ({caller_len}) exceeds linked_image_bytes length ({})",
                    linked_image_bytes.len()
                ),
            ));
        }
        let approved_closure = ApprovedSourceClosure::StoreWorld;
        let pinned_sem = approved_closure.pinned_family_semantics_blake3();
        let raw_linked_hash = blake3::hash(linked_image_bytes).to_hex().to_string();
        let raw_linked_hash_hex = Blake3Hex::parse(&raw_linked_hash)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;
        let linked_text_b3 = hash_pcc_text_bytes(linked_image_bytes);

        let register_canon_ids = if export_lifted {
            let core_digest = compute_store_world_contract_core_digest(
                parsed,
                &raw_linked_hash,
                &linked_text_b3,
            );
            Some(
                CanonicalStoreWorldCalleeIds::from_identity_hashes(
                    &core_digest,
                    &linked_text_b3,
                    pinned_sem,
                )
                .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?,
            )
        } else {
            None
        };

        let caller_bytes = &linked_image_bytes[..caller_len];
        let (lean_source, stmt_blake3_hex, binding_theorems) =
            render_store_world_ssa_pcc_lean_and_canonical_stmt(
                parsed,
                caller_bytes,
                linked_image_bytes,
                verified_callees,
                direct_sw_bindings,
                sw_store,
                register_canon_ids
                    .as_ref()
                    .map(|ids| (ids, &raw_linked_hash_hex)),
            )
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;

        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let elf_b3 = *blake3::hash(linked_image_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::StoreWorld {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
        };

        let mod_name = register_canon_ids
            .as_ref()
            .map(|ids| ids.lean_module().to_string())
            .unwrap_or_else(|| "StoreWorldPccVerify".to_string());
        let ns_prefix = register_canon_ids
            .as_ref()
            .map(|ids| format!("{}.", ids.lean_module()))
            .unwrap_or_default();

        let prog_const = format!("{ns_prefix}swParsedProg");
        let entry_pre_const = format!("{ns_prefix}swParsedEntryPre");
        let chunks_const = format!("{ns_prefix}swLinkedImageChunks");
        let callees_const = format!("{ns_prefix}swLinkedCallees");
        let stack_u64 = static_stack_bound_bytes as u64;

        let sound_thm = format!("{ns_prefix}sw_store_world_pcc_sound");
        let inc_thm = format!("{ns_prefix}sw_inclusive_resource_sound");
        let nonvac_thm = format!("{ns_prefix}sw_entry_pre_nonvacuous");

        let mut expected_theorems = vec![
            build_store_world_sound_theorem_spec(
                &sound_thm,
                stack_u64,
                &prog_const,
                &entry_pre_const,
                &chunks_const,
                &callees_const,
                false,
            ),
            build_store_world_sound_theorem_spec(
                &inc_thm,
                stack_u64,
                &prog_const,
                &entry_pre_const,
                &chunks_const,
                &callees_const,
                true,
            ),
            build_nonvacuous_theorem_spec(
                &nonvac_thm,
                stack_u64,
                "X86_64StoreWorldSem.SWEntryPreSat",
                &entry_pre_const,
            ),
        ];
        let mut print_axioms_targets = vec![sound_thm, inc_thm, nonvac_thm];

        if let Some(ref canon_ids) = register_canon_ids {
            let fn_ident = canon_ids.lean_callee_fn().to_string();
            let frame_thm = canon_ids.lean_frame_theorem().to_string();
            let res_thm = canon_ids.lean_resource_theorem().to_string();
            let contract_thm = canon_ids.lean_contract_theorem().to_string();
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: frame_thm.clone(),
                expected_leading_foralls: sw_lifted_four_binders(),
                expected_lets: Vec::new(),
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: Some("X86_64CallLinkSem.CalleeFramePreserving".to_string()),
                expected_conjuncts: Vec::new(),
                required_consts_anywhere: vec![
                    "X86_64CallLinkSem.CalleeFramePreserving".to_string(),
                    fn_ident.clone(),
                ],
            });
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: res_thm.clone(),
                expected_leading_foralls: sw_lifted_four_binders(),
                expected_lets: Vec::new(),
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: Some("X86_64CallLinkSem.CalleeResourceSound".to_string()),
                expected_conjuncts: Vec::new(),
                required_consts_anywhere: vec![
                    "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                    fn_ident.clone(),
                ],
            });
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: contract_thm.clone(),
                expected_leading_foralls: sw_lifted_four_binders(),
                expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![fn_ident])],
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: None,
                expected_conjuncts: vec![
                    ExpectedConjunctSpec::AppHead {
                        head_const: "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                        required_consts: vec!["X86_64CallLinkSem.CalleeResourceSound".to_string()],
                    },
                    ExpectedConjunctSpec::Forall {
                        required_consts: vec![
                            "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes".to_string(),
                            "X86_64StoreWorldSem.swStepBound".to_string(),
                            "NobleMemSem.memFramePreserved".to_string(),
                            prog_const.clone(),
                        ],
                    },
                ],
                required_consts_anywhere: vec![
                    "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                    "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes".to_string(),
                ],
            });
            print_axioms_targets.push(frame_thm);
            print_axioms_targets.push(res_thm);
            print_axioms_targets.push(contract_thm);
        }

        for bthm in binding_theorems {
            let is_universal_res = bthm.contains("sw_callee_universal_res_");
            let spec = if is_universal_res {
                ExpectedTheoremSpec::StructuredProp {
                    name: bthm.clone(),
                    expected_leading_foralls: vec![
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.YmmReg".to_string(),
                                "X86_64Avx2Sem.Ymm".to_string(),
                            ],
                        },
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.YmmReg".to_string(),
                                "BitVec".to_string(),
                            ],
                        },
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.KReg".to_string(),
                                "BitVec".to_string(),
                            ],
                        },
                    ],
                    expected_lets: vec![
                        ExpectedLetSpec::RequiredConsts(vec![]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
                        ]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64StoreWorldSem.storeWorldToCalleeContract".to_string(),
                        ]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64StoreWorldSem.swStaticStackBound".to_string(),
                        ]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                        ]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                        ]),
                    ],
                    expected_inner_foralls: 0,
                    expected_exists_count: 0,
                    expected_body_head: None,
                    expected_conjuncts: vec![
                        ExpectedConjunctSpec::AppHead {
                            head_const: "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                            required_consts: vec![
                                "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                            ],
                        },
                        ExpectedConjunctSpec::Forall {
                            required_consts: vec![
                                "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes".to_string(),
                                "X86_64StoreWorldSem.swStepBound".to_string(),
                                "NobleMemSem.memFramePreserved".to_string(),
                            ],
                        },
                    ],
                    required_consts_anywhere: vec![
                        "X86_64CallLinkSem.CalleeResourceSound".to_string(),
                        "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes".to_string(),
                    ],
                }
            } else {
                let tag = bthm.rsplit_once("sw_callee_binding_").map(|(_, t)| t).unwrap_or("0");
                let child_entry_pre = format!("{ns_prefix}swChildEntryPre_{tag}");
                let child_chunks = format!("{ns_prefix}swChildBytesChunks_{tag}");
                let child_prog = format!("{ns_prefix}swChildProg_{tag}");
                let swc_linked = ExpectedExprSpec::App {
                    head_const: "X86_64StoreWorldSem.StoreWorldCallee.linked".to_string(),
                    exact_arity: Some(1),
                    tail_args: vec![ExpectedExprSpec::BVar(3)],
                    required_consts: Vec::new(),
                };
                ExpectedTheoremSpec::StructuredProp {
                    name: bthm.clone(),
                    expected_leading_foralls: vec![
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.YmmReg".to_string(),
                                "X86_64Avx2Sem.Ymm".to_string(),
                            ],
                        },
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.YmmReg".to_string(),
                                "BitVec".to_string(),
                            ],
                        },
                        ExpectedBinderSpec::Arrow {
                            required_consts: vec![
                                "X86_64Avx2Sem.KReg".to_string(),
                                "BitVec".to_string(),
                            ],
                        },
                    ],
                    expected_lets: vec![
                        ExpectedLetSpec::RequiredConsts(vec![]),
                        ExpectedLetSpec::RequiredConsts(vec![]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
                        ]),
                        ExpectedLetSpec::RequiredConsts(vec![
                            "X86_64StoreWorldSem.swStaticStackBound".to_string(),
                        ]),
                    ],
                    expected_inner_foralls: 0,
                    expected_exists_count: 0,
                    expected_body_head: None,
                    expected_conjuncts: vec![
                        // swc.swEntryPre = swChildEntryPre_{tag}
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64StoreWorldSem.StoreWorldCallee.swEntryPre"
                                    .to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![ExpectedExprSpec::BVar(3)],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::Const(child_entry_pre.clone()),
                        },
                        // swc.linked.targetOff = <target_offset : Nat>
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64CallLinkSem.LinkedCallee.targetOff".to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![swc_linked.clone()],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::AnyNatLit,
                        },
                        // swc.linked.calleeBytes = swChildBytesChunks_{tag}.flatten
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64CallLinkSem.LinkedCallee.calleeBytes"
                                    .to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![swc_linked.clone()],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::App {
                                head_const: "List.flatten".to_string(),
                                exact_arity: Some(2),
                                tail_args: vec![ExpectedExprSpec::Const(child_chunks)],
                                required_consts: Vec::new(),
                            },
                        },
                        // swc.linked.contract = storeWorldToCalleeContract ...
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64CallLinkSem.LinkedCallee.contract".to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![swc_linked.clone()],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::App {
                                head_const: "X86_64StoreWorldSem.storeWorldToCalleeContract"
                                    .to_string(),
                                exact_arity: None,
                                tail_args: Vec::new(),
                                required_consts: vec![
                                    "X86_64StoreWorldSem.storeWorldToCalleeContract".to_string(),
                                    child_prog,
                                    child_entry_pre,
                                ],
                            },
                        },
                        // swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees _ childStackLim
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64CallLinkSem.LinkedCallee.execFn".to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![swc_linked.clone()],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::App {
                                head_const: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn"
                                    .to_string(),
                                exact_arity: Some(3),
                                tail_args: vec![ExpectedExprSpec::BVar(0)],
                                required_consts: vec![
                                    "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                                ],
                            },
                        },
                        // swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees _ childStackLim
                        ExpectedConjunctSpec::EqOperands {
                            lhs: ExpectedExprSpec::App {
                                head_const: "X86_64CallLinkSem.LinkedCallee.peakStackFn"
                                    .to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![swc_linked],
                                required_consts: Vec::new(),
                            },
                            rhs: ExpectedExprSpec::App {
                                head_const: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn"
                                    .to_string(),
                                exact_arity: Some(3),
                                tail_args: vec![ExpectedExprSpec::BVar(0)],
                                required_consts: vec![
                                    "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn"
                                        .to_string(),
                                ],
                            },
                        },
                    ],
                    required_consts_anywhere: vec![
                        "X86_64StoreWorldSem.storeWorldToCalleeContract".to_string(),
                        "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                        "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                    ],
                }
            };
            expected_theorems.push(spec);
            print_axioms_targets.push(bthm);
        }

        let expected_byte_defs = vec![ExpectedByteDefSpec {
            def_name: chunks_const,
            is_chunked_list: true,
            expected_bytes: linked_image_bytes.to_vec(),
        }];

        let extra_staged_callees: Vec<(String, Vec<u8>)> = admitted_sw_oleans
            .iter()
            .map(|c| {
                (
                    c.canon_ids().lean_module().to_string(),
                    c.olean().as_bytes().to_vec(),
                )
            })
            .collect();

        Ok(Self {
            approved_closure,
            proof_dir,
            subject,
            mod_name,
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees,
            certified_max_stack_bytes: Some(stack_u64),
            failure_family: LeanFailureFamily::StoreWorld,
            paranoid_min_timeout_ms: DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 3C (`StoreWorldConnectedNvme`): bind ONE consumer-parsed `os_nvme_queue.nssa` +
    /// extracted `0x0020d000` (`3,433 B`) bytes + pinned `NobleNvmeConnectedE2E.lean` bridge
    /// proving BOTH:
    /// 1. Consumer byte refinement (`sw_store_world_pcc_sound`, `sw_inclusive_resource_sound`,
    ///    `sw_entry_pre_nonvacuous`),
    /// 2. Exact `rfl` definitional equalities linking consumer-generated `swParsedProg`,
    ///    `swParsedEntryPre`, `swLinkedImageChunks`, `swCallerChunks` to
    ///    `NobleNvmeConnectedE2E.{osNvmeQueueSwProg,osNvmeQueueEntryPre,osNvmeQueueChunks}`, AND
    /// 3. The full connected end-to-end theorem `consumer_sw_pcc_sound_connected_e2e` checked
    ///    through Lean 4.35 + `ExportDag` NDJSON + `nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh`.
    pub(crate) fn for_store_world_connected_nvme(
        input: StoreWorldConnectedNvmeObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let StoreWorldConnectedNvmeObligationInput {
            parsed,
            fn_name,
            extracted_bytes,
            static_stack_bound_bytes,
            proof_dir,
        } = input;

        if fn_name != "os_nvme_queue_exec" {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_store_world_connected_nvme only binds `os_nvme_queue_exec`, got `{fn_name}`"
                ),
            ));
        }
        if !parsed.callees().is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_store_world_connected_nvme requires leaf os_nvme_queue.nssa (0 callees), got {}",
                    parsed.callees().len()
                ),
            ));
        }
        if static_stack_bound_bytes != 856 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_store_world_connected_nvme requires static_stack_bound_bytes == 856, got {static_stack_bound_bytes}"
                ),
            ));
        }

        let empty_bindings = BTreeMap::new();
        let (base_lean_source, _base_stmt_hex, binding_theorems) =
            render_store_world_ssa_pcc_lean_and_canonical_stmt(
                parsed,
                extracted_bytes,
                extracted_bytes,
                &[],
                &empty_bindings,
                None,
                None,
            )
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;
        if !binding_theorems.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                "for_store_world_connected_nvme encountered unexpected callee binding theorems",
            ));
        }

        const IMPORT_ANCHOR: &str = "import X86_64StoreWorldSem\n";
        if !base_lean_source.contains(IMPORT_ANCHOR) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                "base StoreWorld Lean module missing `import X86_64StoreWorldSem` anchor",
            ));
        }
        let mut lean_source = base_lean_source.replacen(
            IMPORT_ANCHOR,
            "import X86_64StoreWorldSem\nimport NobleNvmeConnectedE2E\n",
            1,
        );
        lean_source.push_str(
            "\ntheorem consumer_swParsedProg_eq :\n\
             \x20\x20\x20\x20NobleNvmeConnectedE2E.osNvmeQueueSwProg = swParsedProg := rfl\n\n\
             theorem consumer_swParsedEntryPre_eq :\n\
             \x20\x20\x20\x20NobleNvmeConnectedE2E.osNvmeQueueEntryPre = swParsedEntryPre := rfl\n\n\
             theorem consumer_swLinkedImageChunks_eq :\n\
             \x20\x20\x20\x20NobleNvmeConnectedE2E.osNvmeQueueChunks = swLinkedImageChunks := rfl\n\n\
             theorem consumer_swCallerChunks_eq :\n\
             \x20\x20\x20\x20NobleNvmeConnectedE2E.osNvmeQueueChunks = swCallerChunks := rfl\n\n\
             theorem consumer_sw_pcc_sound_connected_e2e\n\
             \x20\x20\x20\x20(ymmInit : X86_64Avx2Sem.YmmReg → X86_64Avx2Sem.Ymm)\n\
             \x20\x20\x20\x20(zmmHiInit : X86_64Avx2Sem.YmmReg → BitVec 256)\n\
             \x20\x20\x20\x20(kInit : X86_64Avx2Sem.KReg → BitVec 64)\n\
             \x20\x20\x20\x20(c : NobleNvmeConnectedE2E.NvmeFrozenCase)\n\
             \x20\x20\x20\x20(init : MemAbiInitState)\n\
             \x20\x20\x20\x20(writable : List MemRange)\n\
             \x20\x20\x20\x20(stackLimit : Nat)\n\
             \x20\x20\x20\x20(stackMem0 : Mem)\n\
             \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20\x20\x20(hstack : 856 ≤ stackLimit)\n\
             \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20\x20\x20(hpre : SWEntryPreSat swParsedEntryPre init writable)\n\
             \x20\x20\x20\x20(hcase : NobleNvmeConnectedE2E.NvmeCasePrecond c init) :\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecStoreWorldLinked swLinkedImageChunks.flatten\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(swLinkedCallees ymmInit zmmHiInit kInit) havoc steps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ swStepBound swParsedProg\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(List.map LinkedCallee.toLinkEntry (swLinkedCallees ymmInit zmmHiInit kInit)) init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rax = NobleNvmeConnectedE2E.nvmeExpectedRax c ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = NobleNvmeConnectedE2E.nvmeExpectedMem c init.mem0 init.rdi init.rsi addr) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ 856 := by\n\
             \x20\x20intro havoc\n\
             \x20\x20have hbyte := sw_store_world_pcc_sound\n\
             \x20\x20\x20\x20ymmInit zmmHiInit kInit init writable stackLimit stackMem0 halign hstack hdisj hpre havoc\n\
             \x20\x20rcases hbyte with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩\n\
             \x20\x20rcases hcase with ⟨hlayout, hq, hbranch⟩\n\
             \x20\x20have hspec :\n\
             \x20\x20\x20\x20\x20\x20evalStoreWorldProg swParsedProg\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(List.map LinkedCallee.toLinkEntry (swLinkedCallees ymmInit zmmHiInit kInit))\n\
             \x20\x20\x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0 =\n\
             \x20\x20\x20\x20\x20\x20(NobleNvmeConnectedE2E.nvmeExpectedRax c, NobleNvmeConnectedE2E.nvmeExpectedMem c init.mem0 init.rdi init.rsi) := by\n\
             \x20\x20\x20\x20change evalStoreWorldProg NobleNvmeConnectedE2E.osNvmeQueueSwProg []\n\
             \x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0 = _\n\
             \x20\x20\x20\x20cases c with\n\
             \x20\x20\x20\x20| submitFull =>\n\
             \x20\x20\x20\x20\x20\x20rcases hbranch with ⟨hop, hv, hf⟩\n\
             \x20\x20\x20\x20\x20\x20rw [hop]\n\
             \x20\x20\x20\x20\x20\x20exact NobleNvmeConnectedE2E.nvme_submit_full_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hf\n\
             \x20\x20\x20\x20| submitAccept =>\n\
             \x20\x20\x20\x20\x20\x20rcases hbranch with ⟨hop, hv, hnf⟩\n\
             \x20\x20\x20\x20\x20\x20rw [hop]\n\
             \x20\x20\x20\x20\x20\x20exact NobleNvmeConnectedE2E.nvme_submit_accept_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hnf\n\
             \x20\x20\x20\x20| pollErrorCqe =>\n\
             \x20\x20\x20\x20\x20\x20rcases hbranch with ⟨hop, hph, herr⟩\n\
             \x20\x20\x20\x20\x20\x20rw [hop]\n\
             \x20\x20\x20\x20\x20\x20exact NobleNvmeConnectedE2E.nvme_poll_error_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hph herr\n\
             \x20\x20\x20\x20| pollStaleCqe =>\n\
             \x20\x20\x20\x20\x20\x20rcases hbranch with ⟨hop, hstale⟩\n\
             \x20\x20\x20\x20\x20\x20rw [hop]\n\
             \x20\x20\x20\x20\x20\x20exact NobleNvmeConnectedE2E.nvme_poll_stale_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hstale\n\
             \x20\x20exact ⟨steps, post, hexec, hsteps, hhalt, by rw [hrax, hspec], fun a => by rw [hmemPt a, hspec],\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩\n\n\
             #print axioms consumer_swParsedProg_eq\n\
             #print axioms consumer_swParsedEntryPre_eq\n\
             #print axioms consumer_swLinkedImageChunks_eq\n\
             #print axioms consumer_swCallerChunks_eq\n\
             #print axioms consumer_sw_pcc_sound_connected_e2e\n",
        );

        let stmt_blake3_hex = blake3_domain(PCC_CONNECTED_NVME_STMT_DOMAIN, lean_source.as_bytes());
        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let elf_b3 = *blake3::hash(extracted_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::StoreWorldConnectedNvme {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            connected_theorem: CONNECTED_NVME_E2E_THEOREM.to_string(),
        };

        let stack_u64 = static_stack_bound_bytes as u64;
        let expected_theorems = vec![
            build_store_world_sound_theorem_spec(
                "sw_store_world_pcc_sound",
                stack_u64,
                "swParsedProg",
                "swParsedEntryPre",
                "swLinkedImageChunks",
                "swLinkedCallees",
                false,
            ),
            build_store_world_sound_theorem_spec(
                "sw_inclusive_resource_sound",
                stack_u64,
                "swParsedProg",
                "swParsedEntryPre",
                "swLinkedImageChunks",
                "swLinkedCallees",
                true,
            ),
            build_nonvacuous_theorem_spec(
                "sw_entry_pre_nonvacuous",
                stack_u64,
                "X86_64StoreWorldSem.SWEntryPreSat",
                "swParsedEntryPre",
            ),
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_swParsedProg_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldProg".to_string(),
                lhs_const: "NobleNvmeConnectedE2E.osNvmeQueueSwProg".to_string(),
                rhs_const: "swParsedProg".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_swParsedEntryPre_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldEntryPre".to_string(),
                lhs_const: "NobleNvmeConnectedE2E.osNvmeQueueEntryPre".to_string(),
                rhs_const: "swParsedEntryPre".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_swLinkedImageChunks_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleNvmeConnectedE2E.osNvmeQueueChunks".to_string(),
                rhs_const: "swLinkedImageChunks".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_swCallerChunks_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleNvmeConnectedE2E.osNvmeQueueChunks".to_string(),
                rhs_const: "swCallerChunks".to_string(),
            },
            build_connected_nvme_e2e_theorem_spec(stack_u64),
        ];

        let expected_byte_defs = vec![
            ExpectedByteDefSpec {
                def_name: "swLinkedImageChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: extracted_bytes.to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "swCallerChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: extracted_bytes.to_vec(),
            },
        ];

        let print_axioms_targets = vec![
            "sw_store_world_pcc_sound".to_string(),
            "sw_inclusive_resource_sound".to_string(),
            "sw_entry_pre_nonvacuous".to_string(),
            "consumer_swParsedProg_eq".to_string(),
            "consumer_swParsedEntryPre_eq".to_string(),
            "consumer_swLinkedImageChunks_eq".to_string(),
            "consumer_swCallerChunks_eq".to_string(),
            CONNECTED_NVME_E2E_THEOREM.to_string(),
        ];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::StoreWorldConnectedNvme,
            proof_dir,
            subject,
            mod_name: "StoreWorldConnectedNvmePccVerify".to_string(),
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: Some(static_stack_bound_bytes as u64),
            failure_family: LeanFailureFamily::StoreWorld,
            paranoid_min_timeout_ms: DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 3C-GPU (`GpuConnectedE2E`): bind ONE consumer-parsed `os_gpu_compositor.nssa` +
    /// extracted `0x0020e000` (`4,070 B`) bytes + pinned `NobleGpuConnectedE2E.lean` bridge
    /// proving BOTH:
    /// 1. Consumer byte refinement (`sw_store_world_pcc_sound`, `sw_inclusive_resource_sound`,
    ///    `sw_entry_pre_nonvacuous`),
    /// 2. Exact `rfl` definitional equalities (`consumer_gpu_prog_eq`,
    ///    `consumer_gpu_entry_pre_eq`, `consumer_gpu_chunks_eq`, `consumer_gpu_caller_chunks_eq`)
    ///    linking consumer-generated `swParsedProg`, `swParsedEntryPre`, `swLinkedImageChunks`,
    ///    `swCallerChunks` directly to
    ///    `NobleGpuConnectedE2E.{osGpuCompositorSwProg,osGpuCompositorEntryPre,osGpuCompositorChunks}`, AND
    /// 3. The full connected end-to-end theorem
    ///    `NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified` checked through Lean
    ///    4.35 + `ExportDag` NDJSON + `nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
    ///    `leanchecker-paranoid --fresh`.
    pub(crate) fn for_gpu_connected_e2e(
        input: GpuConnectedE2EObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let GpuConnectedE2EObligationInput {
            parsed,
            fn_name,
            extracted_bytes,
            static_stack_bound_bytes,
            proof_dir,
        } = input;

        if fn_name != "os_gpu_compositor_exec" {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_gpu_connected_e2e only binds `os_gpu_compositor_exec`, got `{fn_name}`"
                ),
            ));
        }
        if !parsed.callees().is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_gpu_connected_e2e requires leaf os_gpu_compositor.nssa (0 callees), got {}",
                    parsed.callees().len()
                ),
            ));
        }
        if static_stack_bound_bytes != 872 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_gpu_connected_e2e requires static_stack_bound_bytes == 872, got {static_stack_bound_bytes}"
                ),
            ));
        }

        let empty_bindings = BTreeMap::new();
        let (base_lean_source, _base_stmt_hex, binding_theorems) =
            render_store_world_ssa_pcc_lean_and_canonical_stmt(
                parsed,
                extracted_bytes,
                extracted_bytes,
                &[],
                &empty_bindings,
                None,
                None,
            )
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;
        if !binding_theorems.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                "for_gpu_connected_e2e encountered unexpected callee binding theorems",
            ));
        }

        const IMPORT_ANCHOR: &str = "import X86_64StoreWorldSem\n";
        if !base_lean_source.contains(IMPORT_ANCHOR) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                "base StoreWorld Lean module missing `import X86_64StoreWorldSem` anchor",
            ));
        }
        let mut lean_source = base_lean_source.replacen(
            IMPORT_ANCHOR,
            "import X86_64StoreWorldSem\nimport NobleGpuConnectedE2E\n",
            1,
        );
        lean_source.push_str(
            "\ntheorem consumer_gpu_prog_eq :\n\
             \x20\x20\x20\x20NobleGpuConnectedE2E.osGpuCompositorSwProg = swParsedProg := rfl\n\n\
             theorem consumer_gpu_entry_pre_eq :\n\
             \x20\x20\x20\x20NobleGpuConnectedE2E.osGpuCompositorEntryPre = swParsedEntryPre := rfl\n\n\
             theorem consumer_gpu_chunks_eq :\n\
             \x20\x20\x20\x20NobleGpuConnectedE2E.osGpuCompositorChunks = swLinkedImageChunks := rfl\n\n\
             theorem consumer_gpu_caller_chunks_eq :\n\
             \x20\x20\x20\x20NobleGpuConnectedE2E.osGpuCompositorChunks = swCallerChunks := rfl\n\n\
             #print axioms consumer_gpu_prog_eq\n\
             #print axioms consumer_gpu_entry_pre_eq\n\
             #print axioms consumer_gpu_chunks_eq\n\
             #print axioms consumer_gpu_caller_chunks_eq\n\
             #print axioms NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified\n",
        );

        let stmt_blake3_hex = blake3_domain(PCC_CONNECTED_GPU_STMT_DOMAIN, lean_source.as_bytes());
        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let elf_b3 = *blake3::hash(extracted_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::GpuConnectedE2E {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            connected_theorem: CONNECTED_GPU_E2E_THEOREM.to_string(),
        };

        let stack_u64 = static_stack_bound_bytes as u64;
        let expected_theorems = vec![
            build_store_world_sound_theorem_spec(
                "sw_store_world_pcc_sound",
                stack_u64,
                "swParsedProg",
                "swParsedEntryPre",
                "swLinkedImageChunks",
                "swLinkedCallees",
                false,
            ),
            build_store_world_sound_theorem_spec(
                "sw_inclusive_resource_sound",
                stack_u64,
                "swParsedProg",
                "swParsedEntryPre",
                "swLinkedImageChunks",
                "swLinkedCallees",
                true,
            ),
            build_nonvacuous_theorem_spec(
                "sw_entry_pre_nonvacuous",
                stack_u64,
                "X86_64StoreWorldSem.SWEntryPreSat",
                "swParsedEntryPre",
            ),
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_gpu_prog_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldProg".to_string(),
                lhs_const: "NobleGpuConnectedE2E.osGpuCompositorSwProg".to_string(),
                rhs_const: "swParsedProg".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_gpu_entry_pre_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldEntryPre".to_string(),
                lhs_const: "NobleGpuConnectedE2E.osGpuCompositorEntryPre".to_string(),
                rhs_const: "swParsedEntryPre".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_gpu_chunks_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleGpuConnectedE2E.osGpuCompositorChunks".to_string(),
                rhs_const: "swLinkedImageChunks".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_gpu_caller_chunks_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleGpuConnectedE2E.osGpuCompositorChunks".to_string(),
                rhs_const: "swCallerChunks".to_string(),
            },
            build_gpu_connected_e2e_theorem_spec(stack_u64),
        ];

        let expected_byte_defs = vec![
            ExpectedByteDefSpec {
                def_name: "swLinkedImageChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: extracted_bytes.to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "swCallerChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: extracted_bytes.to_vec(),
            },
        ];

        let print_axioms_targets = vec![
            "sw_store_world_pcc_sound".to_string(),
            "sw_inclusive_resource_sound".to_string(),
            "sw_entry_pre_nonvacuous".to_string(),
            "consumer_gpu_prog_eq".to_string(),
            "consumer_gpu_entry_pre_eq".to_string(),
            "consumer_gpu_chunks_eq".to_string(),
            "consumer_gpu_caller_chunks_eq".to_string(),
            CONNECTED_GPU_E2E_THEOREM.to_string(),
        ];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::GpuConnectedE2E,
            proof_dir,
            subject,
            mod_name: "GpuConnectedE2EPccVerify".to_string(),
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: Some(static_stack_bound_bytes as u64),
            failure_family: LeanFailureFamily::StoreWorld,
            paranoid_min_timeout_ms: DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 3D (`ComposedNvmeAuthE2E`): bind ONE consumer-parsed
    /// `os_step_root_nvme_auth_v2.nssa` + extracted `13,891 B` linked root + ALL 4 extracted
    /// child byte slices (`569 B`, `2,727 B`, `4,072 B`, `3,523 B`) + pinned
    /// `NobleComposedNvmeAuthE2E.lean`, proving:
    /// 1. All 8 exact definitional / `congrArg` equalities linking consumer-generated
    ///    `consumerComposedProg`, `consumerComposedEntryPre`, `consumerComposedImageChunks`,
    ///    `osStepRootNvmeAuthV2LinkedBytes = consumerComposedImageChunks.flatten`, and
    ///    `consumerChildChunks_0..3` directly to `NobleComposedNvmeAuthE2E.*`,
    /// 2. All 5 `ExpectedByteDefSpec`s checked byte-for-byte in `ExportDag` NDJSON, AND
    /// 3. The CLOSED concrete 4-child theorem
    ///    `NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified`
    ///    (ZERO abstract `ComposedChildren` quantifier; exact 11 binders + 10 let-bindings +
    ///    15 right-nested conjuncts verified 100% structurally in `ExportDag` NDJSON) under
    ///    Lean 4.35 + `ExportDag` + `nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
    ///    `leanchecker-paranoid --fresh`.
    pub(crate) fn for_composed_nvme_auth_e2e(
        input: ComposedNvmeAuthE2EObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let ComposedNvmeAuthE2EObligationInput {
            parsed,
            fn_name,
            linked_root_bytes,
            child_bytes,
            static_stack_bound_bytes,
            proof_dir,
        } = input;

        if fn_name != "os_step_root_nvme_auth_exec" {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_e2e only binds `os_step_root_nvme_auth_exec`, got `{fn_name}`"
                ),
            ));
        }
        if parsed.fn_name() != "os_step_root_nvme_auth_exec" {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_e2e parsed fn_name `{}` != `os_step_root_nvme_auth_exec`",
                    parsed.fn_name()
                ),
            ));
        }
        if parsed.sw_imports().len() != 4 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_e2e requires exactly 4 v2 sw_imports, got {}",
                    parsed.sw_imports().len()
                ),
            ));
        }
        if static_stack_bound_bytes != 1112 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_e2e requires static_stack_bound_bytes == 1112, got {static_stack_bound_bytes}"
                ),
            ));
        }
        if linked_root_bytes.is_empty() || child_bytes.iter().any(|b| b.is_empty()) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                "for_composed_nvme_auth_e2e requires non-empty linked root and 4 child byte slices",
            ));
        }

        let mut lean_source = String::with_capacity(linked_root_bytes.len() * 8 + 32_768);
        lean_source.push_str(
            "/- Consumer-owned hash-pinned Noble PCC verification module (`ComposedNvmeAuthE2E`). -/\n\
             import NobleComposedNvmeAuthE2E\n\n\
             open X86_64StoreWorldSem (StoreWorldStmt StoreWorldProg StoreWorldEntryPre)\n\
             open NobleComposedNvmeAuthE2E\n\n\
             set_option maxRecDepth 65536\n\
             set_option maxHeartbeats 16000000\n\
             set_option linter.unusedVariables false\n\n",
        );

        lean_source.push_str("def consumerComposedEntryPre : StoreWorldEntryPre where\n");
        fmt_composed_sw_entry_pre_lean(parsed.entry_pre(), &mut lean_source)?;
        lean_source.push('\n');

        lean_source.push_str(&format!(
            "def consumerComposedProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            parsed.num_slots(),
            parsed.frame_bytes(),
            parsed.ret_slot()
        ));
        fmt_composed_sw_stmt_lean(parsed.body(), &mut lean_source, 6);
        lean_source.push_str("\n\n");

        for (idx, bytes) in child_bytes.iter().enumerate() {
            emit_balanced_byte_chunks_def(
                &format!("consumerChildChunks_{idx}"),
                bytes,
                &mut lean_source,
            );
            lean_source.push('\n');
        }
        emit_balanced_byte_chunks_def(
            "consumerComposedImageChunks",
            linked_root_bytes,
            &mut lean_source,
        );
        lean_source.push('\n');

        lean_source.push_str(
            "theorem consumer_composedProg_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.osStepRootNvmeAuthProg = consumerComposedProg := rfl\n\n\
             theorem consumer_composedEntryPre_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre = consumerComposedEntryPre := rfl\n\n\
             theorem consumer_composedImageChunks_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.osStepRootNvmeAuthImageChunks = consumerComposedImageChunks := rfl\n\n\
             theorem consumer_linkedBytes_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes = consumerComposedImageChunks.flatten :=\n\
             \x20\x20congrArg List.flatten consumer_composedImageChunks_eq\n\n\
             theorem consumer_childChunks_0_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_0 = consumerChildChunks_0 := rfl\n\n\
             theorem consumer_childChunks_1_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_1 = consumerChildChunks_1 := rfl\n\n\
             theorem consumer_childChunks_2_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_2 = consumerChildChunks_2 := rfl\n\n\
             theorem consumer_childChunks_3_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_3 = consumerChildChunks_3 := rfl\n\n\
             #print axioms consumer_composedProg_eq\n\
             #print axioms consumer_composedEntryPre_eq\n\
             #print axioms consumer_composedImageChunks_eq\n\
             #print axioms consumer_linkedBytes_eq\n\
             #print axioms consumer_childChunks_0_eq\n\
             #print axioms consumer_childChunks_1_eq\n\
             #print axioms consumer_childChunks_2_eq\n\
             #print axioms consumer_childChunks_3_eq\n\
             #print axioms NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified\n",
        );

        let stmt_blake3_hex = blake3_domain(
            PCC_COMPOSED_NVME_AUTH_E2E_STMT_DOMAIN,
            lean_source.as_bytes(),
        );
        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let elf_b3 = *blake3::hash(linked_root_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::ComposedNvmeAuthE2E {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            connected_theorem: COMPOSED_NVME_AUTH_E2E_THEOREM.to_string(),
            callee_count: 4,
        };

        let expected_theorems = vec![
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_composedProg_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldProg".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthProg".to_string(),
                rhs_const: "consumerComposedProg".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_composedEntryPre_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldEntryPre".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre".to_string(),
                rhs_const: "consumerComposedEntryPre".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_composedImageChunks_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthImageChunks".to_string(),
                rhs_const: "consumerComposedImageChunks".to_string(),
            },
            ExpectedTheoremSpec::ExactEqExpr {
                name: "consumer_linkedBytes_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs: ExpectedExprSpec::Const(
                    "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes".to_string(),
                ),
                rhs: ExpectedExprSpec::App {
                    head_const: "List.flatten".to_string(),
                    exact_arity: Some(2),
                    tail_args: vec![
                        ExpectedExprSpec::Const("UInt8".to_string()),
                        ExpectedExprSpec::Const("consumerComposedImageChunks".to_string()),
                    ],
                    required_consts: Vec::new(),
                },
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_0_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_0".to_string(),
                rhs_const: "consumerChildChunks_0".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_1_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_1".to_string(),
                rhs_const: "consumerChildChunks_1".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_2_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_2".to_string(),
                rhs_const: "consumerChildChunks_2".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_3_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_3".to_string(),
                rhs_const: "consumerChildChunks_3".to_string(),
            },
            build_composed_nvme_auth_e2e_theorem_spec(static_stack_bound_bytes as u64),
        ];

        let expected_byte_defs = vec![
            ExpectedByteDefSpec {
                def_name: "consumerComposedImageChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: linked_root_bytes.to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_0".to_string(),
                is_chunked_list: true,
                expected_bytes: child_bytes[0].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_1".to_string(),
                is_chunked_list: true,
                expected_bytes: child_bytes[1].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_2".to_string(),
                is_chunked_list: true,
                expected_bytes: child_bytes[2].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_3".to_string(),
                is_chunked_list: true,
                expected_bytes: child_bytes[3].to_vec(),
            },
        ];

        let print_axioms_targets = vec![
            "consumer_composedProg_eq".to_string(),
            "consumer_composedEntryPre_eq".to_string(),
            "consumer_composedImageChunks_eq".to_string(),
            "consumer_linkedBytes_eq".to_string(),
            "consumer_childChunks_0_eq".to_string(),
            "consumer_childChunks_1_eq".to_string(),
            "consumer_childChunks_2_eq".to_string(),
            "consumer_childChunks_3_eq".to_string(),
            COMPOSED_NVME_AUTH_E2E_THEOREM.to_string(),
        ];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::ComposedNvmeAuthE2E,
            proof_dir,
            subject,
            mod_name: "ComposedNvmeAuthE2EPccVerify".to_string(),
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: Some(static_stack_bound_bytes as u64),
            failure_family: LeanFailureFamily::StoreWorldRegallocLinked,
            paranoid_min_timeout_ms: DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 3E (`ComposedNvmeAuthParametric`): Option A pure candidate-parametric reflective
    /// PCC obligation over ANY unseen valid Child 3 NVMe v2 queue candidate (`.nssa`) + extracted
    /// dynamic-length linked root (`10,368 + cand_len`, `1 <= cand_len <= 4,096`, `last == 0xC3`)
    /// + pinned `NobleNvmeQueueReflectiveSem.lean`:
    /// 1. Discharges ALL 11 executable premises of
    ///    `NobleNvmeQueueReflectiveSem.composed_nvme_auth_e2e_parametric_certified_budget1536`
    ///    strictly by `rfl` / `decide` inside consumer-generated `ComposedNvmeAuthParametricPccVerify`,
    /// 2. Exports ONE closed monomorphic theorem `consumer_parametric_e2e_certified` (matching the
    ///    exact 11-binder / 14-`letE` / 18-conjunct AST of `candidateA_parametric_e2e_certified`),
    /// 3. Structurally verifies the ENTIRE theorem AST, BOTH `consumerCandNvmeProg` AND
    ///    `consumerCandRootProg` `StoreWorldProg` ASTs (`DefApp`), `consumerCandNvmeHash`,
    ///    dynamic stack bounds (`cand_child_stack <= 1,376 B`, `root_peak_stack <= 1,536 B`),
    ///    5 equality theorems, and ALL 5 `ExpectedByteDefSpec` byte lists directly inside the
    ///    `leanexport` NDJSON checked by `nanoda_bin` (8 MiB), `con-ron --verified --jobs=1`, and
    ///    `leanchecker-paranoid --fresh`!
    pub(crate) fn for_composed_nvme_auth_parametric(
        input: ComposedNvmeAuthParametricObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let ComposedNvmeAuthParametricObligationInput {
            cand_root_prog,
            cand_nvme_prog,
            cand_nvme_import_id_hex,
            fn_name,
            linked_root_bytes,
            pinned_child_bytes,
            cand_nvme_bytes,
            cand_nvme_stack_bytes,
            root_peak_stack_bytes,
            proof_dir,
        } = input;

        if fn_name != "os_step_root_nvme_auth_exec"
            || cand_root_prog.fn_name() != "os_step_root_nvme_auth_exec"
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_parametric only binds `os_step_root_nvme_auth_exec`, got `{fn_name}` / `{}`",
                    cand_root_prog.fn_name()
                ),
            ));
        }
        if cand_root_prog.sw_imports().len() != 4 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_parametric requires exactly 4 v2 sw_imports, got {}",
                    cand_root_prog.sw_imports().len()
                ),
            ));
        }
        if cand_nvme_prog.arity() != 4
            || !cand_nvme_prog.callees().is_empty()
            || !cand_nvme_prog.sw_callees().is_empty()
            || !cand_nvme_prog.sw_imports().is_empty()
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_parametric requires arity-4 call-free Child 3 leaf, got `{}` (arity {})",
                    cand_nvme_prog.fn_name(),
                    cand_nvme_prog.arity()
                ),
            ));
        }
        let cand_import_b3 = decode_hex_32(cand_nvme_import_id_hex, "cand_nvme_import_id")?;
        let cand_import_hex_lower = blake3::Hash::from_bytes(cand_import_b3).to_hex().to_string();
        if cand_nvme_bytes.is_empty()
            || cand_nvme_bytes.len() > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES
            || cand_nvme_bytes.last() != Some(&0xC3)
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_parametric requires Child 3 bytes in 1..={} ending with 0xC3, got len {} last {:?}",
                    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES,
                    cand_nvme_bytes.len(),
                    cand_nvme_bytes.last()
                ),
            ));
        }
        let expected_linked_len = COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + cand_nvme_bytes.len();
        if linked_root_bytes.len() != expected_linked_len
            || pinned_child_bytes.iter().any(|b| b.is_empty())
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BIND_FAILED",
                format!(
                    "for_composed_nvme_auth_parametric linked_root_bytes len {} != expected {expected_linked_len}",
                    linked_root_bytes.len()
                ),
            ));
        }
        let parsed_child_stack = cand_nvme_prog.static_stack_bound_bytes();
        if cand_nvme_stack_bytes == 0
            || cand_nvme_stack_bytes % 8 != 0
            || cand_nvme_stack_bytes != parsed_child_stack
            || cand_nvme_stack_bytes > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STACK_BOUND_INVALID",
                format!(
                    "for_composed_nvme_auth_parametric Child 3 stack {cand_nvme_stack_bytes} B invalid (parsed={parsed_child_stack} B, max={} B)",
                    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES
                ),
            ));
        }
        let expected_root_peak = COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES
            + COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES.max(cand_nvme_stack_bytes);
        if root_peak_stack_bytes != expected_root_peak
            || root_peak_stack_bytes > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STACK_BOUND_INVALID",
                format!(
                    "for_composed_nvme_auth_parametric root peak stack {root_peak_stack_bytes} B invalid (expected={expected_root_peak} B, max={} B)",
                    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES
                ),
            ));
        }

        let mut lean_source = String::with_capacity(linked_root_bytes.len() * 8 + 65_536);
        lean_source.push_str(
            "/- Consumer-owned hash-pinned Noble PCC verification module (`ComposedNvmeAuthParametric`). -/\n\
             import NobleNvmeQueueReflectiveSem\n\n\
             open NobleMemSem (Mem MemRange inRange readU64)\n\
             open X86_64MemSem (MemAbiInitState)\n\
             open X86_64CallLinkSem (LinkEntry StackMemDisjoint hasBytesAt)\n\
             open X86_64StoreWorldSem (StoreWorldStmt StoreWorldProg StoreWorldEntryPre\n\
               swArityOkB validateStoreWorldLinked checkStoreWorldSafeWithCallees\n\
               swStaticStackBound evalStoreWorldProg SWEntryPreSat)\n\
             open X86_64RegAllocLinkedSem (RALinkedState RALinkedCallee RAHavoc\n\
               mkInitialRAState validateRALinked raStaticStackBound ExecRALinked)\n\
             open NobleAuthorityInterfaceSem (ProtectedEvent EventTraceAuthorized)\n\
             open NobleRegAllocTraceSem (ExecRALinkedWithEvents)\n\
             open NobleComposedNvmeAuthE2E\n\
             open NobleNvmeQueueReflectiveSem\n\n\
             set_option maxRecDepth 65536\n\
             set_option maxHeartbeats 16000000\n\
             set_option linter.unusedVariables false\n\n",
        );

        lean_source.push_str(&format!(
            "def consumerCandNvmeHash : String := \"{cand_import_hex_lower}\"\n\n"
        ));

        lean_source.push_str("def consumerComposedEntryPre : StoreWorldEntryPre where\n");
        fmt_composed_sw_entry_pre_lean(cand_root_prog.entry_pre(), &mut lean_source)?;
        lean_source.push('\n');

        lean_source.push_str("def consumerCandNvmeEntryPre : StoreWorldEntryPre where\n");
        fmt_composed_sw_entry_pre_lean(cand_nvme_prog.entry_pre(), &mut lean_source)?;
        lean_source.push('\n');

        lean_source.push_str(&format!(
            "def consumerCandNvmeProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            cand_nvme_prog.num_slots(),
            cand_nvme_prog.frame_bytes(),
            cand_nvme_prog.ret_slot()
        ));
        fmt_composed_sw_stmt_lean(cand_nvme_prog.body(), &mut lean_source, 6);
        lean_source.push_str("\n\n");

        lean_source.push_str(&format!(
            "def consumerCandRootProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            cand_root_prog.num_slots(),
            cand_root_prog.frame_bytes(),
            cand_root_prog.ret_slot()
        ));
        fmt_composed_sw_stmt_lean(cand_root_prog.body(), &mut lean_source, 6);
        lean_source.push_str("\n\n");

        for (idx, bytes) in pinned_child_bytes.iter().enumerate() {
            emit_balanced_byte_chunks_def(
                &format!("consumerChildChunks_{idx}"),
                bytes,
                &mut lean_source,
            );
            lean_source.push('\n');
        }
        emit_balanced_byte_chunks_def(
            "consumerCandNvmeBytesChunks",
            cand_nvme_bytes,
            &mut lean_source,
        );
        lean_source.push('\n');
        emit_balanced_byte_chunks_def(
            "consumerCandLinkedImageChunks",
            linked_root_bytes,
            &mut lean_source,
        );
        lean_source.push('\n');

        lean_source.push_str(&format!(
            "theorem consumer_composedEntryPre_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre = consumerComposedEntryPre := rfl\n\n\
             theorem consumer_candNvmeEntryPre_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childPre_3 = consumerCandNvmeEntryPre := rfl\n\n\
             theorem consumer_childChunks_0_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_0 = consumerChildChunks_0 := rfl\n\n\
             theorem consumer_childChunks_1_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_1 = consumerChildChunks_1 := rfl\n\n\
             theorem consumer_childChunks_2_eq :\n\
             \x20\x20\x20\x20NobleComposedNvmeAuthE2E.childBytesChunks_2 = consumerChildChunks_2 := rfl\n\n\
             private theorem h_cand_nvme_arity :\n\
             \x20\x20\x20\x20swArityOkB 4 consumerCandNvmeProg childPre_3 = true := rfl\n\n\
             private theorem h_cand_nvme_validated :\n\
             \x20\x20\x20\x20validateStoreWorldLinked consumerCandNvmeProg [] consumerCandNvmeBytesChunks consumerCandNvmeBytesChunks = true := rfl\n\n\
             private theorem h_cand_nvme_safe :\n\
             \x20\x20\x20\x20checkStoreWorldSafeWithCallees consumerCandNvmeProg [] childPre_3 [] = true := rfl\n\n\
             private theorem h_cand_nvme_stack_eq :\n\
             \x20\x20\x20\x20swStaticStackBound consumerCandNvmeProg [] = {cand_nvme_stack_bytes} := rfl\n\n\
             private theorem h_cand_nvme_stack_le : ({cand_nvme_stack_bytes} : Nat) ≤ 1376 := by decide\n\n\
             private theorem h_cand_root_struct :\n\
             \x20\x20\x20\x20checkParametricRootStructure consumerCandRootProg consumerCandNvmeHash = true := rfl\n\n\
             private theorem h_cand_root_val_meta :\n\
             \x20\x20\x20\x20validateRALinked consumerCandRootProg osStepRootNvmeAuthPlan\n\
             \x20\x20\x20\x20\x20\x20(mkParametricMetaCallees consumerCandNvmeHash {cand_nvme_stack_bytes} consumerCandNvmeBytesChunks)\n\
             \x20\x20\x20\x20\x20\x20consumerCandLinkedImageChunks = true := rfl\n\n\
             private theorem h_cand_root_stack_meta :\n\
             \x20\x20\x20\x20raStaticStackBound osStepRootNvmeAuthPlan consumerCandRootProg\n\
             \x20\x20\x20\x20\x20\x20((mkParametricMetaCallees consumerCandNvmeHash {cand_nvme_stack_bytes} consumerCandNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =\n\
             \x20\x20\x20\x20\x20\x20{root_peak_stack_bytes} := rfl\n\n\
             private theorem h_cand_root_stack_le : ({root_peak_stack_bytes} : Nat) ≤ 1536 := by decide\n\n\
             private theorem h_cand_layout :\n\
             \x20\x20\x20\x20checkParametricShippingLayout 2966 consumerCandNvmeBytesChunks consumerCandLinkedImageChunks = true := rfl\n\n\
             private theorem h_cand_contract :\n\
             \x20\x20\x20\x20checkNvmeV2QueueContract consumerCandNvmeProg = true := rfl\n\n\
             theorem {COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM}\n\
             \x20\x20\x20\x20(init : MemAbiInitState)\n\
             \x20\x20\x20\x20(writable : List MemRange)\n\
             \x20\x20\x20\x20(stackLimit : Nat)\n\
             \x20\x20\x20\x20(stackMem0 : Mem)\n\
             \x20\x20\x20\x20(havoc : RAHavoc)\n\
             \x20\x20\x20\x20(hevent : init.rdx = 3#64)\n\
             \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20\x20\x20(hstack : 1536 ≤ stackLimit)\n\
             \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20\x20\x20(hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)\n\
             \x20\x20\x20\x20(hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :\n\
             \x20\x20\x20\x20let candCallee    := mkCandNvmeCallee consumerCandNvmeHash consumerCandNvmeProg consumerCandNvmeBytesChunks\n\
             \x20\x20\x20\x20\x20\x20\x20\x20h_cand_nvme_arity h_cand_nvme_validated h_cand_nvme_safe\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(candNvmeStack_lt_2_20 h_cand_nvme_stack_eq h_cand_nvme_stack_le)\n\
             \x20\x20\x20\x20let callees       := mkParametricCallees candCallee\n\
             \x20\x20\x20\x20let linkedBytes   := consumerCandLinkedImageChunks.flatten\n\
             \x20\x20\x20\x20let candNvmeBytes := consumerCandNvmeBytesChunks.flatten\n\
             \x20\x20\x20\x20let cfg           := realNvmeAuthCfg init.rdi\n\
             \x20\x20\x20\x20let subOp         := readU64 init.mem0 (init.rsi + 24#64)\n\
             \x20\x20\x20\x20let opcode        := readU64 init.mem0 (init.rsi + 32#64)\n\
             \x20\x20\x20\x20let capSlot       := readU64 init.mem0 (init.rsi + 0#64)\n\
             \x20\x20\x20\x20let capGen        := readU64 init.mem0 (init.rsi + 8#64)\n\
             \x20\x20\x20\x20let reqR          := requiredNvmeRight subOp opcode\n\
             \x20\x20\x20\x20let mPre          := memPreCheckEvent3 init.mem0 init.rsi\n\
             \x20\x20\x20\x20let checkOk       := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 == 0#64)\n\
             \x20\x20\x20\x20let policy        := nvmeAuthPolicy init.rdi capGen reqR checkOk\n\
             \x20\x20\x20\x20let s0            := mkInitialRAState init stackLimit stackMem0\n\
             \x20\x20\x20\x20candNvmeBytes.length ≤ 4096 ∧\n\
             \x20\x20\x20\x20linkedBytes.length = 10368 + candNvmeBytes.length ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 2966 (List.replicate (2976 - 2966) (0xcc : UInt8)) ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 6279 (List.replicate 9 (0xcc : UInt8)) ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 10360 (List.replicate 8 (0xcc : UInt8)) ∧\n\
             \x20\x20\x20\x20hasBytesAt linkedBytes 10368 candNvmeBytes ∧\n\
             \x20\x20\x20\x20raStaticStackBound osStepRootNvmeAuthPlan consumerCandRootProg (callees.map RALinkedCallee.toLinkEntry) = {root_peak_stack_bytes} ∧\n\
             \x20\x20\x20\x20{root_peak_stack_bytes} ≤ 1536 ∧\n\
             \x20\x20\x20\x20(∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st →\n\
             \x20\x20\x20\x20\x20\x20EventTraceAuthorized policy machEvs ∧\n\
             \x20\x20\x20\x20\x20\x20SinkPrecededByMatchingCheck machEvs) ∧\n\
             \x20\x20\x20\x20(∀ (steps : Nat) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20ExecRALinked linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps s0 st →\n\
             \x20\x20\x20\x20\x20\x20∃ machEvs : List ProtectedEvent,\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20EventTraceAuthorized policy machEvs ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20SinkPrecededByMatchingCheck machEvs) ∧\n\
             \x20\x20\x20\x20(readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64 →\n\
             \x20\x20\x20\x20\x20\x20(∃ (steps : Nat) (post : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps [] s0 post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.callCount = 0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.regs .rax = 0xffffffffffffffe2#64 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20machEvs = [] ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.callCount = 0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(st.halted = true → st.regs .rax = 0xffffffffffffffe2#64))) ∧\n\
             \x20\x20\x20\x20(readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →\n\
             \x20\x20\x20\x20\x20\x20subOp ≠ 1#64 → subOp ≠ 2#64 →\n\
             \x20\x20\x20\x20\x20\x20(∃ (steps : Nat) (post : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps [] s0 post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.callCount = 0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.regs .rax = 0xfffffffffffffffe#64 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20machEvs = [] ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.callCount = 0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(st.halted = true → st.regs .rax = 0xfffffffffffffffe#64))) ∧\n\
             \x20\x20\x20\x20(readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →\n\
             \x20\x20\x20\x20\x20\x20(subOp = 1#64 ∨ subOp = 2#64) →\n\
             \x20\x20\x20\x20\x20\x20¬ Event3CapAuthorized init.mem0 init.rdi init.rsi →\n\
             \x20\x20\x20\x20\x20\x20(evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0xffffffffffffffe2#64 ∧\n\
             \x20\x20\x20\x20\x20\x20(∃ (steps : Nat) (post : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20[.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] s0 post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.callCount = 1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.regs .rax = 0xffffffffffffffe2#64 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20machEvs.countP isNvmeSinkEvent = 0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(st.halted = true →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20machEvs = [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20st.callCount = 1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20st.regs .rax = 0xffffffffffffffe2#64))) ∧\n\
             \x20\x20\x20\x20(readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →\n\
             \x20\x20\x20\x20\x20\x20(subOp = 1#64 ∨ subOp = 2#64) →\n\
             \x20\x20\x20\x20\x20\x20Event3CapAuthorized init.mem0 init.rdi init.rsi →\n\
             \x20\x20\x20\x20\x20\x20(evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧\n\
             \x20\x20\x20\x20\x20\x20(nvmeV2IsNonMutating init.mem0 (init.rdi + 8192#64) init.rsi subOp →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(evalStoreWorldProgWithLog consumerCandNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).2.2 = []) ∧\n\
             \x20\x20\x20\x20\x20\x20(∃ (steps : Nat) (post : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20[.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20.commitProtectedSink nvmeSinkId (init.rdi + 8192#64)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20s0 post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.callCount = 2 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.regs .rax = (evalStoreWorldProg consumerCandNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (init.rsi + 96#64, 24#64) →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20[.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20.commitProtectedSink nvmeSinkId (init.rdi + 8192#64)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20SinkPrecededByMatchingCheck\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20[.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20.commitProtectedSink nvmeSinkId (init.rdi + 8192#64)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]) ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecRALinkedWithEvents cfg linkedBytes callees\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20init.readable writable havoc steps machEvs s0 st →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.halted = true →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20machEvs =\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20[.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20.commitProtectedSink nvmeSinkId (init.rdi + 8192#64)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.callCount = 2 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.regs .rax = (evalStoreWorldProg consumerCandNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (nvmeStateRange init.rdi) →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ a, inRange a (init.rsi + 96#64, 24#64) →\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true) machEvs ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20SinkPrecededByMatchingCheck machEvs)) :=\n\
             \x20\x20composed_nvme_auth_e2e_parametric_certified_budget1536\n\
             \x20\x20\x20\x20consumerCandNvmeHash consumerCandNvmeProg consumerCandNvmeBytesChunks {cand_nvme_stack_bytes}\n\
             \x20\x20\x20\x20consumerCandRootProg osStepRootNvmeAuthPlan 2966 {root_peak_stack_bytes} consumerCandLinkedImageChunks\n\
             \x20\x20\x20\x20h_cand_contract h_cand_nvme_arity h_cand_nvme_validated h_cand_nvme_safe h_cand_nvme_stack_eq\n\
             \x20\x20\x20\x20h_cand_nvme_stack_le h_cand_root_struct h_cand_root_val_meta h_cand_root_stack_meta\n\
             \x20\x20\x20\x20h_cand_root_stack_le h_cand_layout\n\
             \x20\x20\x20\x20init writable stackLimit stackMem0 havoc\n\
             \x20\x20\x20\x20hevent halign hstack hdisj hpre hworldIo\n\n\
             #print axioms consumer_composedEntryPre_eq\n\
             #print axioms consumer_candNvmeEntryPre_eq\n\
             #print axioms consumer_childChunks_0_eq\n\
             #print axioms consumer_childChunks_1_eq\n\
             #print axioms consumer_childChunks_2_eq\n\
             #print axioms {COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM}\n"
        ));

        let stmt_blake3_hex = blake3_domain(
            PCC_COMPOSED_NVME_AUTH_PARAMETRIC_STMT_DOMAIN,
            lean_source.as_bytes(),
        );
        let ssa_b3 = decode_hex_32(cand_root_prog.ssa_blake3(), "ssa_blake3")?;
        let cand_nvme_ssa_b3 = decode_hex_32(cand_nvme_prog.ssa_blake3(), "cand_nvme_ssa_blake3")?;
        let elf_b3 = *blake3::hash(linked_root_bytes).as_bytes();
        let cand_nvme_bytes_b3 = *blake3::hash(cand_nvme_bytes).as_bytes();
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::ComposedNvmeAuthParametric {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            cand_nvme_ssa_blake3: cand_nvme_ssa_b3,
            cand_nvme_import_id: cand_import_b3,
            cand_nvme_bytes_blake3: cand_nvme_bytes_b3,
            cand_nvme_stack_bytes: cand_nvme_stack_bytes as u64,
            root_peak_stack_bytes: root_peak_stack_bytes as u64,
            connected_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
            callee_count: 4,
        };

        let expected_theorems = vec![
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_composedEntryPre_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldEntryPre".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre".to_string(),
                rhs_const: "consumerComposedEntryPre".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_candNvmeEntryPre_eq".to_string(),
                ty_head_const: "X86_64StoreWorldSem.StoreWorldEntryPre".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childPre_3".to_string(),
                rhs_const: "consumerCandNvmeEntryPre".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_0_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_0".to_string(),
                rhs_const: "consumerChildChunks_0".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_1_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_1".to_string(),
                rhs_const: "consumerChildChunks_1".to_string(),
            },
            ExpectedTheoremSpec::ExactConstEq {
                name: "consumer_childChunks_2_eq".to_string(),
                ty_head_const: "List".to_string(),
                lhs_const: "NobleComposedNvmeAuthE2E.childBytesChunks_2".to_string(),
                rhs_const: "consumerChildChunks_2".to_string(),
            },
            build_composed_nvme_auth_parametric_theorem_spec(
                &cand_import_hex_lower,
                cand_nvme_prog,
                cand_root_prog,
                cand_nvme_stack_bytes as u64,
                root_peak_stack_bytes as u64,
            ),
        ];

        let expected_byte_defs = vec![
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_0".to_string(),
                is_chunked_list: true,
                expected_bytes: pinned_child_bytes[0].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_1".to_string(),
                is_chunked_list: true,
                expected_bytes: pinned_child_bytes[1].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerChildChunks_2".to_string(),
                is_chunked_list: true,
                expected_bytes: pinned_child_bytes[2].to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerCandNvmeBytesChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: cand_nvme_bytes.to_vec(),
            },
            ExpectedByteDefSpec {
                def_name: "consumerCandLinkedImageChunks".to_string(),
                is_chunked_list: true,
                expected_bytes: linked_root_bytes.to_vec(),
            },
        ];

        let print_axioms_targets = vec![
            "consumer_composedEntryPre_eq".to_string(),
            "consumer_candNvmeEntryPre_eq".to_string(),
            "consumer_childChunks_0_eq".to_string(),
            "consumer_childChunks_1_eq".to_string(),
            "consumer_childChunks_2_eq".to_string(),
            COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
        ];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::ComposedNvmeAuthParametric,
            proof_dir,
            subject,
            mod_name: "ComposedNvmeAuthParametricPccVerify".to_string(),
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            certified_max_stack_bytes: Some(root_peak_stack_bytes as u64),
            failure_family: LeanFailureFamily::ComposedNvmeAuthParametric,
            paranoid_min_timeout_ms: DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 4 (`StoreWorldRegalloc`): bind ONE consumer-parsed leaf `StoreWorldSsaProgram` +
    /// validated `RegallocAllocMapInput` + extracted ELF `.text` bytes.
    pub(crate) fn for_store_world_regalloc(
        parsed: &'a StoreWorldSsaProgram,
        alloc_map: &'a RegallocAllocMapInput,
        alloc_map_raw: &'a [u8],
        elf_text_bytes: &'a [u8],
        proof_dir: &'a Path,
    ) -> Result<Self, ReleaseDenial> {
        let (plan, prog) = validate_and_build_consumer_plan_and_prog(parsed, alloc_map)
            .map_err(|e| ReleaseDenial::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", e.to_string()))?;

        let alloc_map_b3 = *blake3::hash(alloc_map_raw).as_bytes();
        let alloc_map_hex = blake3::Hash::from_bytes(alloc_map_b3).to_hex().to_string();
        let elf_b3 = *blake3::hash(elf_text_bytes).as_bytes();
        let raw_text_hex = blake3::Hash::from_bytes(elf_b3).to_hex().to_string();

        let mod_id_hash = blake3_domain(
            "noble-pcc-regalloc-mod/v1",
            format!(
                "{}:{}:{}:{}",
                parsed.fn_name(),
                parsed.ssa_blake3(),
                raw_text_hex,
                alloc_map_hex
            )
            .as_bytes(),
        );
        let mod_name = format!("NoblePccRegAlloc_{}", &mod_id_hash[..16]);
        let lean_source = render_regalloc_pcc_lean_module(
            &mod_name,
            parsed.fn_name(),
            &plan,
            &prog,
            elf_text_bytes,
        );
        let stmt_blake3_hex = blake3_domain(PCC_REGALLOC_STMT_DOMAIN, lean_source.as_bytes());
        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let stmt_b3 = decode_hex_32(&stmt_blake3_hex, "stmt_blake3")?;

        let subject = Subject::StoreWorldRegalloc {
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: ssa_b3,
            alloc_map_blake3: alloc_map_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
        };

        let plan_const = format!("{mod_name}.regallocPlan");
        let prog_const = format!("{mod_name}.regallocProg");
        let bytes_const = format!("{mod_name}.regallocElfBytes");
        let thm_val = format!("{mod_name}.regalloc_elf_validates");
        let thm_snd = format!("{mod_name}.regalloc_elf_sound");

        let expected_theorems = vec![
            ExpectedTheoremSpec::ExactBoolAppEqTrue {
                name: thm_val.clone(),
                validator_const: "X86_64RegAllocSem.validateRegAllocProg".to_string(),
                arg_consts: vec![plan_const.clone(), prog_const.clone(), bytes_const.clone()],
            },
            ExpectedTheoremSpec::StructuredProp {
                name: thm_snd.clone(),
                expected_leading_foralls: vec![
                    ExpectedBinderSpec::AppHead {
                        head_const: "X86_64RegAllocSem.RegFile".to_string(),
                        required_consts: vec!["X86_64RegAllocSem.RegFile".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "X86_64RegAllocSem.X86Flags".to_string(),
                        required_consts: vec!["X86_64RegAllocSem.X86Flags".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "BitVec".to_string(),
                        required_consts: vec!["BitVec".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "BitVec".to_string(),
                        required_consts: vec!["BitVec".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "BitVec".to_string(),
                        required_consts: vec!["BitVec".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "BitVec".to_string(),
                        required_consts: vec!["BitVec".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "X86_64RegAllocSem.Mem".to_string(),
                        required_consts: vec!["X86_64RegAllocSem.Mem".to_string()],
                    },
                    ExpectedBinderSpec::AppHead {
                        head_const: "X86_64RegAllocSem.stmtHeapDisjoint".to_string(),
                        required_consts: vec![
                            "X86_64RegAllocSem.stmtHeapDisjoint".to_string(),
                            "X86_64RegAllocSem.planTotalStack".to_string(),
                            plan_const.clone(),
                            prog_const.clone(),
                        ],
                    },
                ],
                expected_lets: Vec::new(),
                expected_inner_foralls: 0,
                expected_exists_count: 2,
                expected_body_head: None,
                expected_conjuncts: vec![
                    // execX86 regallocElfBytes fuel (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stFinal
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocSem.execX86".to_string(),
                            exact_arity: Some(3),
                            tail_args: vec![
                                ExpectedExprSpec::Const(bytes_const.clone()),
                                ExpectedExprSpec::BVar(1),
                                ExpectedExprSpec::App {
                                    head_const: "X86_64RegAllocSem.initMachineState".to_string(),
                                    exact_arity: Some(7),
                                    tail_args: vec![
                                        ExpectedExprSpec::BVar(9),
                                        ExpectedExprSpec::BVar(8),
                                        ExpectedExprSpec::BVar(7),
                                        ExpectedExprSpec::BVar(6),
                                        ExpectedExprSpec::BVar(5),
                                        ExpectedExprSpec::BVar(4),
                                        ExpectedExprSpec::BVar(3),
                                    ],
                                    required_consts: Vec::new(),
                                },
                            ],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "Option.some".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![ExpectedExprSpec::BVar(0)],
                            required_consts: Vec::new(),
                        },
                    },
                    // stFinal.halted = true
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocSem.RegAllocState.halted".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![ExpectedExprSpec::BVar(0)],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::Const("Bool.true".to_string()),
                    },
                    // stFinal.regs .rax = (evalRegAllocSource regallocProg a0 a1 a2 a3 mem0).1
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocSem.RegAllocState.regs".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![
                                ExpectedExprSpec::BVar(0),
                                ExpectedExprSpec::Const("X86_64RegAllocSem.Gpr.rax".to_string()),
                            ],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "Prod.fst".to_string(),
                            exact_arity: Some(3),
                            tail_args: vec![ExpectedExprSpec::App {
                                head_const: "X86_64RegAllocSem.evalRegAllocSource".to_string(),
                                exact_arity: Some(6),
                                tail_args: vec![
                                    ExpectedExprSpec::Const(prog_const.clone()),
                                    ExpectedExprSpec::BVar(7),
                                    ExpectedExprSpec::BVar(6),
                                    ExpectedExprSpec::BVar(5),
                                    ExpectedExprSpec::BVar(4),
                                    ExpectedExprSpec::BVar(3),
                                ],
                                required_consts: Vec::new(),
                            }],
                            required_consts: Vec::new(),
                        },
                    },
                    // ∀ a, ¬ inStackFrame ... → stFinal.mem a = (evalRegAllocSource ...).2 a
                    ExpectedConjunctSpec::ForallEqOperands {
                        binder_count: 2,
                        required_consts: vec![
                            "X86_64RegAllocSem.inStackFrame".to_string(),
                            "X86_64RegAllocSem.planTotalStack".to_string(),
                            "X86_64RegAllocSem.evalRegAllocSource".to_string(),
                            plan_const.clone(),
                            prog_const.clone(),
                        ],
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocSem.RegAllocState.mem".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![ExpectedExprSpec::BVar(2), ExpectedExprSpec::BVar(1)],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "Prod.snd".to_string(),
                            exact_arity: Some(4),
                            tail_args: vec![
                                ExpectedExprSpec::App {
                                    head_const: "X86_64RegAllocSem.evalRegAllocSource".to_string(),
                                    exact_arity: Some(6),
                                    tail_args: vec![
                                        ExpectedExprSpec::Const(prog_const.clone()),
                                        ExpectedExprSpec::BVar(9),
                                        ExpectedExprSpec::BVar(8),
                                        ExpectedExprSpec::BVar(7),
                                        ExpectedExprSpec::BVar(6),
                                        ExpectedExprSpec::BVar(5),
                                    ],
                                    required_consts: Vec::new(),
                                },
                                ExpectedExprSpec::BVar(1),
                            ],
                            required_consts: Vec::new(),
                        },
                    },
                    // ∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r
                    ExpectedConjunctSpec::ForallEqOperands {
                        binder_count: 2,
                        required_consts: vec!["X86_64RegAllocSem.Gpr.isSysVPreserved".to_string()],
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocSem.RegAllocState.regs".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![ExpectedExprSpec::BVar(2), ExpectedExprSpec::BVar(1)],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::BVarApp {
                            fn_bvar: 11,
                            args: vec![ExpectedExprSpec::BVar(1)],
                        },
                    },
                ],
                required_consts_anywhere: vec![
                    "X86_64RegAllocSem.execX86".to_string(),
                    "X86_64RegAllocSem.evalRegAllocSource".to_string(),
                    bytes_const.clone(),
                    plan_const,
                    prog_const,
                ],
            },
        ];
        let expected_byte_defs = vec![ExpectedByteDefSpec {
            def_name: bytes_const,
            is_chunked_list: false,
            expected_bytes: elf_text_bytes.to_vec(),
        }];
        let print_axioms_targets = vec![thm_val, thm_snd];

        Ok(Self {
            approved_closure: ApprovedSourceClosure::StoreWorldRegalloc,
            proof_dir,
            subject,
            mod_name,
            lean_source,
            stmt_blake3: stmt_blake3_hex,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees: Vec::new(),
            // Leaf regalloc verifies symbolic `planTotalStack regallocPlan` rather than a numeric
            // Nat literal in ExportDag, so `certified_max_stack_bytes` stays honestly `None`.
            certified_max_stack_bytes: None,
            failure_family: LeanFailureFamily::StoreWorldRegalloc,
            paranoid_min_timeout_ms: DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    /// Family 4B (`StoreWorldRegallocLinked`): bind ONE consumer-parsed linked
    /// `StoreWorldSsaProgram` + validated `ValidatedLinkedRegallocPlan` + extracted loader-view
    /// ELF64 `.text` bytes + authenticated transitive child `.olean`s!
    pub(crate) fn for_store_world_regalloc_linked(
        input: StoreWorldRegallocLinkedObligationInput<'a>,
    ) -> Result<Self, ReleaseDenial> {
        let StoreWorldRegallocLinkedObligationInput {
            parsed,
            validated_plan,
            alloc_map_raw,
            elf_text_bytes,
            sw_store,
            proof_dir,
        } = input;

        let alloc_map_b3 = *blake3::hash(alloc_map_raw).as_bytes();
        let alloc_map_hex = blake3::Hash::from_bytes(alloc_map_b3).to_hex().to_string();
        let elf_b3 = *blake3::hash(elf_text_bytes).as_bytes();

        let rendered = render_regalloc_linked_pcc_lean_module(
            parsed,
            validated_plan,
            &alloc_map_hex,
            elf_text_bytes,
            sw_store,
        )
        .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.to_string()))?;

        let ssa_b3 = decode_hex_32(parsed.ssa_blake3(), "ssa_blake3")?;
        let stmt_b3 = decode_hex_32(&rendered.stmt_blake3, "stmt_blake3")?;
        let callee_count = validated_plan.callees().len();

        let subject = Subject::StoreWorldRegallocLinked {
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: ssa_b3,
            alloc_map_blake3: alloc_map_b3,
            elf_text_blake3: elf_b3,
            stmt_blake3: stmt_b3,
            callee_count,
        };

        let mod_name = rendered.mod_name.clone();
        let prog_const = format!("{mod_name}.raProg");
        let entry_pre_const = format!("{mod_name}.raEntryPre");
        let plan_const = format!("{mod_name}.raPlan");
        let image_chunks_const = format!("{mod_name}.raImageChunks");
        let callees_const = format!("{mod_name}.raCallees");
        let callees_closed_const = format!("{mod_name}.raCalleesClosed");
        let sw_pre_map_const = format!("{mod_name}.raSWPreMap");
        let static_stack_u64 = validated_plan.static_stack_bound_bytes() as u64;

        let vec_three_binders = || -> Vec<ExpectedBinderSpec> {
            vec![
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.YmmReg".to_string(),
                        "X86_64Avx2Sem.Ymm".to_string(),
                    ],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.YmmReg".to_string(),
                        "BitVec".to_string(),
                    ],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.KReg".to_string(),
                        "BitVec".to_string(),
                    ],
                },
            ]
        };

        let ra_link_table_closed = ExpectedExprSpec::App {
            head_const: "List.map".to_string(),
            exact_arity: Some(4),
            tail_args: vec![
                ExpectedExprSpec::Const("X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry".to_string()),
                ExpectedExprSpec::Const(callees_closed_const.clone()),
            ],
            required_consts: Vec::new(),
        };

        let mut expected_theorems: Vec<ExpectedTheoremSpec> = Vec::new();
        let mut expected_byte_defs: Vec<ExpectedByteDefSpec> = vec![ExpectedByteDefSpec {
            def_name: image_chunks_const.clone(),
            is_chunked_list: true,
            expected_bytes: elf_text_bytes.to_vec(),
        }];

        let build_expected_child_linked_callees_list =
            |children: &[RenderedTransitiveChildMeta]| -> ExpectedExprSpec {
                let mut cur = ExpectedExprSpec::App {
                    head_const: "List.nil".to_string(),
                    exact_arity: Some(1),
                    tail_args: vec![ExpectedExprSpec::Const(
                        "X86_64CallLinkSem.LinkedCallee".to_string(),
                    )],
                    required_consts: Vec::new(),
                };
                for child in children.iter().rev() {
                    let elem = match child {
                        RenderedTransitiveChildMeta::StoreWorld {
                            lean_callee_fn,
                            target_offset,
                        } => ExpectedExprSpec::App {
                            head_const: "X86_64StoreWorldSem.StoreWorldCallee.linked".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![ExpectedExprSpec::App {
                                head_const: lean_callee_fn.clone(),
                                exact_arity: Some(4),
                                tail_args: vec![
                                    ExpectedExprSpec::NatLit(*target_offset as u64),
                                    ExpectedExprSpec::BVar(2),
                                    ExpectedExprSpec::BVar(1),
                                    ExpectedExprSpec::BVar(0),
                                ],
                                required_consts: Vec::new(),
                            }],
                            required_consts: Vec::new(),
                        },
                        RenderedTransitiveChildMeta::BuiltinFnv1a {
                            target_offset,
                            raw_text_blake3,
                        } => ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.mk".to_string(),
                            exact_arity: Some(6),
                            tail_args: vec![
                                ExpectedExprSpec::NatLit(*target_offset as u64),
                                ExpectedExprSpec::App {
                                    head_const: "X86_64CallLinkSem.fnv1aHashU8Contract".to_string(),
                                    exact_arity: Some(1),
                                    tail_args: vec![ExpectedExprSpec::StrLit(
                                        raw_text_blake3.clone(),
                                    )],
                                    required_consts: Vec::new(),
                                },
                                ExpectedExprSpec::Const(
                                    "X86_64Fnv1aSem.fnv1aHashU8Bytes".to_string(),
                                ),
                                ExpectedExprSpec::Const(
                                    "X86_64CallLinkSem.execFnv1aCallee".to_string(),
                                ),
                                ExpectedExprSpec::Const(
                                    "X86_64CallLinkSem.execFnv1aPeakStack".to_string(),
                                ),
                                ExpectedExprSpec::App {
                                    head_const: "X86_64CallLinkSem.fnv1a_hash_u8_callee_sound"
                                        .to_string(),
                                    exact_arity: Some(1),
                                    tail_args: vec![ExpectedExprSpec::StrLit(
                                        raw_text_blake3.clone(),
                                    )],
                                    required_consts: Vec::new(),
                                },
                            ],
                            required_consts: Vec::new(),
                        },
                    };
                    cur = ExpectedExprSpec::App {
                        head_const: "List.cons".to_string(),
                        exact_arity: Some(3),
                        tail_args: vec![
                            ExpectedExprSpec::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            elem,
                            cur,
                        ],
                        required_consts: Vec::new(),
                    };
                }
                cur
            };

        let expected_ra_callees_list = {
            let mut cur = ExpectedExprSpec::App {
                head_const: "List.nil".to_string(),
                exact_arity: Some(1),
                tail_args: vec![ExpectedExprSpec::Const(
                    "X86_64RegAllocLinkedSem.RALinkedCallee".to_string(),
                )],
                required_consts: Vec::new(),
            };
            for dc in rendered.direct_callees.iter().rev() {
                let elem = match dc {
                    RenderedDirectCalleeMeta::StackStoreWorld {
                        lean_callee_fn,
                        target_offset,
                        retag_hash,
                    } => {
                        let base_expr = ExpectedExprSpec::App {
                            head_const: "X86_64RegAllocLinkedSem.RALinkedCallee.ofLinkedCallee"
                                .to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![ExpectedExprSpec::App {
                                head_const: "X86_64StoreWorldSem.StoreWorldCallee.linked"
                                    .to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![ExpectedExprSpec::App {
                                    head_const: lean_callee_fn.clone(),
                                    exact_arity: Some(4),
                                    tail_args: vec![
                                        ExpectedExprSpec::NatLit(*target_offset as u64),
                                        ExpectedExprSpec::BVar(2),
                                        ExpectedExprSpec::BVar(1),
                                        ExpectedExprSpec::BVar(0),
                                    ],
                                    required_consts: Vec::new(),
                                }],
                                required_consts: Vec::new(),
                            }],
                            required_consts: Vec::new(),
                        };
                        match retag_hash {
                            None => base_expr,
                            Some(h) => ExpectedExprSpec::App {
                                head_const: format!("{mod_name}.retagRACalleeHash"),
                                exact_arity: Some(2),
                                tail_args: vec![base_expr, ExpectedExprSpec::StrLit(h.clone())],
                                required_consts: Vec::new(),
                            },
                        }
                    }
                    RenderedDirectCalleeMeta::BuiltinFnv1a {
                        target_offset,
                        raw_text_blake3,
                    } => ExpectedExprSpec::App {
                        head_const: "X86_64RegAllocLinkedSem.fnv1aRACallee".to_string(),
                        exact_arity: Some(2),
                        tail_args: vec![
                            ExpectedExprSpec::NatLit(*target_offset as u64),
                            ExpectedExprSpec::StrLit(raw_text_blake3.clone()),
                        ],
                        required_consts: Vec::new(),
                    },
                };
                cur = ExpectedExprSpec::App {
                    head_const: "List.cons".to_string(),
                    exact_arity: Some(3),
                    tail_args: vec![
                        ExpectedExprSpec::Const(
                            "X86_64RegAllocLinkedSem.RALinkedCallee".to_string(),
                        ),
                        elem,
                        cur,
                    ],
                    required_consts: Vec::new(),
                };
            }
            cur
        };

        // 1. Audit EVERY direct + transitive child binding theorem (`sw_ra_callee_binding_<tag>`)
        //    including EXACT AST verification of ALL 4 `letE` bindings AND every child byte chunk
        //    list (`raChildBytesChunks_<tag>`) in `ExportDag`!
        for cb in &rendered.child_bindings {
            let child_entry_pre = format!("{mod_name}.raChildEntryPre_{}", cb.tag);
            let child_chunks = format!("{mod_name}.raChildBytesChunks_{}", cb.tag);
            let child_prog = format!("{mod_name}.raChildProg_{}", cb.tag);
            let child_callees_def = format!("{mod_name}.raChildLinkedCallees_{}", cb.tag);
            let swc_linked = ExpectedExprSpec::App {
                head_const: "X86_64StoreWorldSem.StoreWorldCallee.linked".to_string(),
                exact_arity: Some(1),
                tail_args: vec![ExpectedExprSpec::BVar(3)],
                required_consts: Vec::new(),
            };
            expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
                name: cb.binding_theorem.clone(),
                expected_leading_foralls: vec_three_binders(),
                expected_lets: vec![
                    // Let 0: `let swc := <lean_callee_fn> <target_offset> ymmInit zmmHiInit kInit`
                    ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                        head_const: cb.lean_callee_fn.clone(),
                        exact_arity: Some(4),
                        tail_args: vec![
                            ExpectedExprSpec::NatLit(cb.target_offset as u64),
                            ExpectedExprSpec::BVar(2),
                            ExpectedExprSpec::BVar(1),
                            ExpectedExprSpec::BVar(0),
                        ],
                        required_consts: Vec::new(),
                    }),
                    // Let 1: `let childCallees := raChildLinkedCallees_<tag> ymmInit zmmHiInit kInit`
                    // (auditing BOTH the application AND the exact ordered `List.cons`/`List.nil` def body!)
                    ExpectedLetSpec::ExactExpr(ExpectedExprSpec::DefApp {
                        def_name: child_callees_def,
                        args: vec![
                            ExpectedExprSpec::BVar(3),
                            ExpectedExprSpec::BVar(2),
                            ExpectedExprSpec::BVar(1),
                        ],
                        expected_lams: 3,
                        expected_body: Box::new(build_expected_child_linked_callees_list(
                            &cb.transitive_children,
                        )),
                    }),
                    // Let 2: `let childLinkTable := childCallees.map LinkedCallee.toLinkEntry`
                    ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                        head_const: "List.map".to_string(),
                        exact_arity: Some(4),
                        tail_args: vec![
                            ExpectedExprSpec::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            ExpectedExprSpec::Const("X86_64CallLinkSem.LinkEntry".to_string()),
                            ExpectedExprSpec::Const(
                                "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
                            ),
                            ExpectedExprSpec::BVar(0),
                        ],
                        required_consts: Vec::new(),
                    }),
                    // Let 3: `let childStackLim := swStaticStackBound raChildProg_<tag> childLinkTable`
                    ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                        head_const: "X86_64StoreWorldSem.swStaticStackBound".to_string(),
                        exact_arity: Some(2),
                        tail_args: vec![
                            ExpectedExprSpec::Const(child_prog.clone()),
                            ExpectedExprSpec::BVar(0),
                        ],
                        required_consts: Vec::new(),
                    }),
                ],
                expected_inner_foralls: 0,
                expected_exists_count: 0,
                expected_body_head: None,
                expected_conjuncts: vec![
                    // swc.swEntryPre = raChildEntryPre_<tag>
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64StoreWorldSem.StoreWorldCallee.swEntryPre"
                                .to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![ExpectedExprSpec::BVar(3)],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::Const(child_entry_pre.clone()),
                    },
                    // swc.linked.targetOff = <exact target_offset>
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.targetOff".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![swc_linked.clone()],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::NatLit(cb.target_offset as u64),
                    },
                    // swc.linked.calleeBytes = raChildBytesChunks_<tag>.flatten
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.calleeBytes".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![swc_linked.clone()],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "List.flatten".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![ExpectedExprSpec::Const(child_chunks.clone())],
                            required_consts: Vec::new(),
                        },
                    },
                    // swc.linked.contract = storeWorldToCalleeContract "<raw>" <arity> prog childLinkTable pre _
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.contract".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![swc_linked.clone()],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "X86_64StoreWorldSem.storeWorldToCalleeContract"
                                .to_string(),
                            exact_arity: Some(6),
                            tail_args: vec![
                                ExpectedExprSpec::StrLit(cb.raw_text_blake3.clone()),
                                ExpectedExprSpec::NatLit(cb.arity as u64),
                                ExpectedExprSpec::Const(child_prog.clone()),
                                ExpectedExprSpec::BVar(1),
                                ExpectedExprSpec::Const(child_entry_pre.clone()),
                                ExpectedExprSpec::ProofOrInstanceWildcard,
                            ],
                            required_consts: Vec::new(),
                        },
                    },
                    // swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees _ childStackLim
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.execFn".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![swc_linked.clone()],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn"
                                .to_string(),
                            exact_arity: Some(3),
                            tail_args: vec![
                                ExpectedExprSpec::BVar(2),
                                ExpectedExprSpec::ProofOrInstanceWildcard,
                                ExpectedExprSpec::BVar(0),
                            ],
                            required_consts: Vec::new(),
                        },
                    },
                    // swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees _ childStackLim
                    ExpectedConjunctSpec::EqOperands {
                        lhs: ExpectedExprSpec::App {
                            head_const: "X86_64CallLinkSem.LinkedCallee.peakStackFn".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![swc_linked],
                            required_consts: Vec::new(),
                        },
                        rhs: ExpectedExprSpec::App {
                            head_const: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn"
                                .to_string(),
                            exact_arity: Some(3),
                            tail_args: vec![
                                ExpectedExprSpec::BVar(2),
                                ExpectedExprSpec::ProofOrInstanceWildcard,
                                ExpectedExprSpec::BVar(0),
                            ],
                            required_consts: Vec::new(),
                        },
                    },
                ],
                required_consts_anywhere: vec![
                    "X86_64StoreWorldSem.storeWorldToCalleeContract".to_string(),
                    "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                    "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                    child_prog,
                    child_entry_pre,
                ],
            });
            expected_byte_defs.push(ExpectedByteDefSpec {
                def_name: child_chunks,
                is_chunked_list: true,
                expected_bytes: cb.text_bytes.clone(),
            });
        }

        // 2. `ra_linked_validates_closed`: exact `validateRALinked raProg raPlan raCalleesClosed raImageChunks = true`
        expected_theorems.push(ExpectedTheoremSpec::ExactBoolAppEqTrue {
            name: format!("{mod_name}.ra_linked_validates_closed"),
            validator_const: "X86_64RegAllocLinkedSem.validateRALinked".to_string(),
            arg_consts: vec![
                prog_const.clone(),
                plan_const.clone(),
                callees_closed_const.clone(),
                image_chunks_const.clone(),
            ],
        });

        // 3. `ra_check_safe_closed`: exact `checkStoreWorldSafeWithCallees ... = true`
        expected_theorems.push(ExpectedTheoremSpec::ExactEqExpr {
            name: format!("{mod_name}.ra_check_safe_closed"),
            ty_head_const: "Bool".to_string(),
            lhs: ExpectedExprSpec::App {
                head_const: "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees".to_string(),
                exact_arity: Some(4),
                tail_args: vec![
                    ExpectedExprSpec::Const(prog_const.clone()),
                    ra_link_table_closed.clone(),
                    ExpectedExprSpec::Const(entry_pre_const.clone()),
                    ExpectedExprSpec::Const(sw_pre_map_const.clone()),
                ],
                required_consts: Vec::new(),
            },
            rhs: ExpectedExprSpec::Const("Bool.true".to_string()),
        });

        // 4. `ra_static_stack_bound_closed`: exact `raStaticStackBound raPlan raProg ... = <static_stack>`
        expected_theorems.push(ExpectedTheoremSpec::ExactEqExpr {
            name: format!("{mod_name}.ra_static_stack_bound_closed"),
            ty_head_const: "Nat".to_string(),
            lhs: ExpectedExprSpec::App {
                head_const: "X86_64RegAllocLinkedSem.raStaticStackBound".to_string(),
                exact_arity: Some(3),
                tail_args: vec![
                    ExpectedExprSpec::Const(plan_const.clone()),
                    ExpectedExprSpec::Const(prog_const.clone()),
                    ra_link_table_closed,
                ],
                required_consts: Vec::new(),
            },
            rhs: ExpectedExprSpec::NatLit(static_stack_u64),
        });

        // 5. `ra_sw_pre_map_sound`: exact `SWPreMapSound ((raCallees ...).map toLinkEntry) raSWPreMap`
        //    AND exact ordered `List.cons`/`List.nil` body audit of `raCallees` via `DefApp`!
        expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
            name: format!("{mod_name}.ra_sw_pre_map_sound"),
            expected_leading_foralls: vec_three_binders(),
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 0,
            expected_body_head: Some("X86_64StoreWorldSem.SWPreMapSound".to_string()),
            expected_conjuncts: vec![ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::App {
                head_const: "X86_64StoreWorldSem.SWPreMapSound".to_string(),
                exact_arity: Some(2),
                tail_args: vec![
                    ExpectedExprSpec::App {
                        head_const: "List.map".to_string(),
                        exact_arity: Some(4),
                        tail_args: vec![
                            ExpectedExprSpec::Const(
                                "X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry".to_string(),
                            ),
                            ExpectedExprSpec::DefApp {
                                def_name: callees_const.clone(),
                                args: vec![
                                    ExpectedExprSpec::BVar(2),
                                    ExpectedExprSpec::BVar(1),
                                    ExpectedExprSpec::BVar(0),
                                ],
                                expected_lams: 3,
                                expected_body: Box::new(expected_ra_callees_list),
                            },
                        ],
                        required_consts: Vec::new(),
                    },
                    ExpectedExprSpec::Const(sw_pre_map_const.clone()),
                ],
                required_consts: Vec::new(),
            })],
            required_consts_anywhere: vec![
                "X86_64StoreWorldSem.SWPreMapSound".to_string(),
                callees_const.clone(),
                sw_pre_map_const,
            ],
        });

        // 6. `ra_callees_interface_holds`: exact `∀ lc ∈ raCallees ..., CalleeInterfaceHolds lc`
        let mut iface_binders = vec_three_binders();
        iface_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::Const(
            "X86_64RegAllocLinkedSem.RALinkedCallee".to_string(),
        )));
        iface_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::App {
            head_const: "Membership.mem".to_string(),
            exact_arity: Some(5),
            tail_args: vec![
                ExpectedExprSpec::App {
                    head_const: callees_const.clone(),
                    exact_arity: Some(3),
                    tail_args: vec![
                        ExpectedExprSpec::BVar(3),
                        ExpectedExprSpec::BVar(2),
                        ExpectedExprSpec::BVar(1),
                    ],
                    required_consts: Vec::new(),
                },
                ExpectedExprSpec::BVar(0),
            ],
            required_consts: Vec::new(),
        }));
        expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
            name: format!("{mod_name}.ra_callees_interface_holds"),
            expected_leading_foralls: iface_binders,
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 0,
            expected_body_head: Some("X86_64RegAllocLinkedSem.CalleeInterfaceHolds".to_string()),
            expected_conjuncts: vec![ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::App {
                head_const: "X86_64RegAllocLinkedSem.CalleeInterfaceHolds".to_string(),
                exact_arity: Some(1),
                tail_args: vec![ExpectedExprSpec::BVar(1)],
                required_consts: Vec::new(),
            })],
            required_consts_anywhere: vec![
                "X86_64RegAllocLinkedSem.CalleeInterfaceHolds".to_string(),
                callees_const.clone(),
            ],
        });

        // 7. `ra_entry_pre_nonvacuous`: constructive non-vacuity witness on `raEntryPre` & `static_stack`
        expected_theorems.push(build_nonvacuous_theorem_spec(
            &format!("{mod_name}.ra_entry_pre_nonvacuous"),
            static_stack_u64,
            "X86_64StoreWorldSem.SWEntryPreSat",
            &entry_pre_const,
        ));

        // 8. `consumer_ra_linked_pcc_sound`: full operand-by-operand `ExportDag` audit of all
        //    12 leading binders (including explicit `SWEntryPreSat raEntryPre` AND
        //    `raStaticStackBound raPlan raProg ... ≤ stackLimit` per Astra Amendment #3!) +
        //    all 3 existential conjuncts (`ExecRALinked`, `steps ≤ raCallerStepBound`, `LinkedPost`)!
        let mut sound_binders = vec_three_binders();
        // 3: init : MemAbiInitState
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::Const(
            "X86_64MemSem.MemAbiInitState".to_string(),
        )));
        // 4: writable : List MemRange
        sound_binders.push(ExpectedBinderSpec::AppHead {
            head_const: "List".to_string(),
            required_consts: vec!["NobleMemSem.MemRange".to_string()],
        });
        // 5: stackLimit : Nat
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::Const(
            "Nat".to_string(),
        )));
        // 6: stackMem0 : Mem
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::Const(
            "NobleMemSem.Mem".to_string(),
        )));
        // 7: havoc : RAHavoc
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::Const(
            "X86_64RegAllocLinkedSem.RAHavoc".to_string(),
        )));
        // 8: halign : init.rsp0.toNat % 16 = 8  (init = BVar(4))
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::App {
            head_const: "Eq".to_string(),
            exact_arity: Some(3),
            tail_args: vec![
                ExpectedExprSpec::Const("Nat".to_string()),
                ExpectedExprSpec::App {
                    head_const: "HMod.hMod".to_string(),
                    exact_arity: Some(6),
                    tail_args: vec![
                        ExpectedExprSpec::App {
                            head_const: "BitVec.toNat".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![
                                ExpectedExprSpec::NatLit(64),
                                init_field("rsp0", 4),
                            ],
                            required_consts: Vec::new(),
                        },
                        ExpectedExprSpec::NatLit(16),
                    ],
                    required_consts: Vec::new(),
                },
                ExpectedExprSpec::NatLit(8),
            ],
            required_consts: Vec::new(),
        }));
        // 9: hstack : raStaticStackBound raPlan raProg ((raCallees ymmInit zmmHiInit kInit).map toLinkEntry) ≤ stackLimit
        //    (stackLimit = BVar(3), kInit = BVar(6), zmmHiInit = BVar(7), ymmInit = BVar(8))
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::App {
            head_const: "LE.le".to_string(),
            exact_arity: Some(4),
            tail_args: vec![
                ExpectedExprSpec::Const("Nat".to_string()),
                ExpectedExprSpec::ProofOrInstanceWildcard,
                ExpectedExprSpec::App {
                    head_const: "X86_64RegAllocLinkedSem.raStaticStackBound".to_string(),
                    exact_arity: Some(3),
                    tail_args: vec![
                        ExpectedExprSpec::Const(plan_const.clone()),
                        ExpectedExprSpec::Const(prog_const.clone()),
                        ExpectedExprSpec::App {
                            head_const: "List.map".to_string(),
                            exact_arity: Some(4),
                            tail_args: vec![
                                ExpectedExprSpec::Const(
                                    "X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry"
                                        .to_string(),
                                ),
                                ExpectedExprSpec::App {
                                    head_const: callees_const.clone(),
                                    exact_arity: Some(3),
                                    tail_args: vec![
                                        ExpectedExprSpec::BVar(8),
                                        ExpectedExprSpec::BVar(7),
                                        ExpectedExprSpec::BVar(6),
                                    ],
                                    required_consts: Vec::new(),
                                },
                            ],
                            required_consts: Vec::new(),
                        },
                    ],
                    required_consts: Vec::new(),
                },
                ExpectedExprSpec::BVar(3),
            ],
            required_consts: Vec::new(),
        }));
        // 10: hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable
        //     (stackLimit = BVar(4), writable = BVar(5), init = BVar(6))
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::App {
            head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
            exact_arity: Some(4),
            tail_args: vec![
                init_field("rsp0", 6),
                ExpectedExprSpec::BVar(4),
                init_field("readable", 6),
                ExpectedExprSpec::BVar(5),
            ],
            required_consts: Vec::new(),
        }));
        // 11: hpre : SWEntryPreSat raEntryPre init writable
        //     (writable = BVar(6), init = BVar(7))
        sound_binders.push(ExpectedBinderSpec::ExactExpr(ExpectedExprSpec::App {
            head_const: "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
            exact_arity: Some(3),
            tail_args: vec![
                ExpectedExprSpec::Const(entry_pre_const.clone()),
                ExpectedExprSpec::BVar(7),
                ExpectedExprSpec::BVar(6),
            ],
            required_consts: Vec::new(),
        }));

        // Inside 2-exists body (`steps = BVar(1)`, `post = BVar(0)`):
        // havoc = 6, stackMem0 = 7, stackLimit = 8, writable = 9, init = 10, kInit = 11, zmmHiInit = 12, ymmInit = 13.
        let callees_body_app = ExpectedExprSpec::App {
            head_const: callees_const.clone(),
            exact_arity: Some(3),
            tail_args: vec![
                ExpectedExprSpec::BVar(13),
                ExpectedExprSpec::BVar(12),
                ExpectedExprSpec::BVar(11),
            ],
            required_consts: Vec::new(),
        };
        let link_table_body_app = ExpectedExprSpec::App {
            head_const: "List.map".to_string(),
            exact_arity: Some(4),
            tail_args: vec![
                ExpectedExprSpec::Const(
                    "X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry".to_string(),
                ),
                callees_body_app.clone(),
            ],
            required_consts: Vec::new(),
        };
        let sound_conjuncts = vec![
            // 1. ExecRALinked raImageChunks.flatten (raCallees ...) init.readable writable havoc steps (mkInitialRAState init stackLimit stackMem0) post
            ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::App {
                head_const: "X86_64RegAllocLinkedSem.ExecRALinked".to_string(),
                exact_arity: Some(8),
                tail_args: vec![
                    ExpectedExprSpec::App {
                        head_const: "List.flatten".to_string(),
                        exact_arity: Some(2),
                        tail_args: vec![ExpectedExprSpec::Const(image_chunks_const.clone())],
                        required_consts: Vec::new(),
                    },
                    callees_body_app.clone(),
                    init_field("readable", 10),
                    ExpectedExprSpec::BVar(9),
                    ExpectedExprSpec::BVar(6),
                    ExpectedExprSpec::BVar(1),
                    ExpectedExprSpec::App {
                        head_const: "X86_64RegAllocLinkedSem.mkInitialRAState".to_string(),
                        exact_arity: Some(3),
                        tail_args: vec![
                            ExpectedExprSpec::BVar(10),
                            ExpectedExprSpec::BVar(8),
                            ExpectedExprSpec::BVar(7),
                        ],
                        required_consts: Vec::new(),
                    },
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            }),
            // 2. steps ≤ raCallerStepBound raProg raPlan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
            ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::App {
                head_const: "LE.le".to_string(),
                exact_arity: Some(4),
                tail_args: vec![
                    ExpectedExprSpec::Const("Nat".to_string()),
                    ExpectedExprSpec::ProofOrInstanceWildcard,
                    ExpectedExprSpec::BVar(1),
                    ExpectedExprSpec::App {
                        head_const: "X86_64RegAllocLinkedSem.raCallerStepBound".to_string(),
                        exact_arity: Some(8),
                        tail_args: vec![
                            ExpectedExprSpec::Const(prog_const.clone()),
                            ExpectedExprSpec::Const(plan_const.clone()),
                            link_table_body_app,
                            init_field("rdi", 10),
                            init_field("rsi", 10),
                            init_field("rdx", 10),
                            init_field("rcx", 10),
                            init_field("mem0", 10),
                        ],
                        required_consts: Vec::new(),
                    },
                ],
                required_consts: Vec::new(),
            }),
            // 3. LinkedPost raProg raPlan (raCallees ...) init writable stackLimit post
            ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::App {
                head_const: "X86_64RegAllocLinkedSem.LinkedPost".to_string(),
                exact_arity: Some(7),
                tail_args: vec![
                    ExpectedExprSpec::Const(prog_const.clone()),
                    ExpectedExprSpec::Const(plan_const.clone()),
                    callees_body_app,
                    ExpectedExprSpec::BVar(10),
                    ExpectedExprSpec::BVar(9),
                    ExpectedExprSpec::BVar(8),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            }),
        ];

        expected_theorems.push(ExpectedTheoremSpec::StructuredProp {
            name: format!("{mod_name}.consumer_ra_linked_pcc_sound"),
            expected_leading_foralls: sound_binders,
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 2,
            expected_body_head: None,
            expected_conjuncts: sound_conjuncts,
            required_consts_anywhere: vec![
                "X86_64RegAllocLinkedSem.ExecRALinked".to_string(),
                "X86_64RegAllocLinkedSem.raCallerStepBound".to_string(),
                "X86_64RegAllocLinkedSem.LinkedPost".to_string(),
                "X86_64RegAllocLinkedSem.raStaticStackBound".to_string(),
                "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
                prog_const,
                plan_const,
                entry_pre_const,
                image_chunks_const,
                callees_const,
            ],
        });

        let extra_staged_callees: Vec<(String, Vec<u8>)> = validated_plan
            .admitted_sw_oleans()
            .iter()
            .map(|c| {
                (
                    c.canon_ids().lean_module().to_string(),
                    c.olean().as_bytes().to_vec(),
                )
            })
            .collect();

        Ok(Self {
            approved_closure: ApprovedSourceClosure::StoreWorldRegallocLinked,
            proof_dir,
            subject,
            mod_name,
            lean_source: rendered.lean_source,
            stmt_blake3: rendered.stmt_blake3,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets: rendered.print_axioms_targets,
            extra_staged_callees,
            certified_max_stack_bytes: Some(static_stack_u64),
            failure_family: LeanFailureFamily::StoreWorldRegallocLinked,
            paranoid_min_timeout_ms: DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS,
        })
    }

    pub fn subject(&self) -> &Subject {
        &self.subject
    }

    pub(crate) fn lean_source(&self) -> &str {
        &self.lean_source
    }
}

fn sw_lifted_four_binders() -> Vec<ExpectedBinderSpec> {
    vec![
        ExpectedBinderSpec::AppHead {
            head_const: "Nat".to_string(),
            required_consts: vec!["Nat".to_string()],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "X86_64Avx2Sem.Ymm".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "BitVec".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.KReg".to_string(),
                "BitVec".to_string(),
            ],
        },
    ]
}

fn common_call_link_leading_binders(
    static_stack: u64,
    pre_const: &str,
    entry_pre_const: &str,
) -> Vec<ExpectedBinderSpec> {
    vec![
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "X86_64Avx2Sem.Ymm".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "BitVec".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.KReg".to_string(),
                "BitVec".to_string(),
            ],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64MemSem.MemAbiInitState".to_string(),
            required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "List".to_string(),
            required_consts: vec!["NobleMemSem.MemRange".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Nat".to_string(),
            required_consts: vec!["Nat".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleMemSem.Mem".to_string(),
            required_consts: vec!["NobleMemSem.Mem".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Eq".to_string(),
            required_consts: vec!["Eq".to_string(), "HMod.hMod".to_string()],
        },
        ExpectedBinderSpec::NatLeLowerBound {
            expected_lhs_nat: static_stack,
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
            required_consts: vec!["X86_64CallLinkSem.StackMemDisjoint".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: pre_const.to_string(),
            required_consts: vec![pre_const.to_string(), entry_pre_const.to_string()],
        },
    ]
}

fn build_nonvacuous_theorem_spec(
    name: &str,
    static_stack: u64,
    pre_const: &str,
    entry_pre_const: &str,
) -> ExpectedTheoremSpec {
    ExpectedTheoremSpec::StructuredProp {
        name: name.to_string(),
        expected_leading_foralls: Vec::new(),
        expected_lets: Vec::new(),
        expected_inner_foralls: 0,
        expected_exists_count: 2,
        expected_body_head: None,
        expected_conjuncts: vec![
            // init.rsp0.toNat % 16 = 8
            ExpectedConjunctSpec::EqOperands {
                lhs: ExpectedExprSpec::App {
                    head_const: "HMod.hMod".to_string(),
                    exact_arity: Some(6),
                    tail_args: vec![
                        ExpectedExprSpec::App {
                            head_const: "BitVec.toNat".to_string(),
                            exact_arity: Some(2),
                            tail_args: vec![ExpectedExprSpec::App {
                                head_const: "X86_64MemSem.MemAbiInitState.rsp0".to_string(),
                                exact_arity: Some(1),
                                tail_args: vec![ExpectedExprSpec::BVar(1)],
                                required_consts: Vec::new(),
                            }],
                            required_consts: Vec::new(),
                        },
                        ExpectedExprSpec::NatLit(16),
                    ],
                    required_consts: Vec::new(),
                },
                rhs: ExpectedExprSpec::NatLit(8),
            },
            ExpectedConjunctSpec::AppWithNatArg {
                head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
                nat_arg_index: 1,
                expected_nat: static_stack,
                required_consts: vec!["X86_64CallLinkSem.StackMemDisjoint".to_string()],
            },
            ExpectedConjunctSpec::AppHead {
                head_const: pre_const.to_string(),
                required_consts: vec![pre_const.to_string(), entry_pre_const.to_string()],
            },
        ],
        required_consts_anywhere: vec![
            "X86_64CallLinkSem.StackMemDisjoint".to_string(),
            pre_const.to_string(),
            entry_pre_const.to_string(),
        ],
    }
}

fn build_linked_sound_theorem_spec(
    name: &str,
    static_stack: u64,
    prog_const: &str,
    entry_pre_const: &str,
    chunks_const: &str,
    callees_const: &str,
    inclusive: bool,
) -> ExpectedTheoremSpec {
    let exec_head = if inclusive {
        "X86_64CallLinkSem.ExecLinkedBinaryResource"
    } else {
        "X86_64CallLinkSem.ExecLinkedBinary"
    };
    let step_const = if inclusive {
        "X86_64CallLinkSem.callerStepBound"
    } else {
        "X86_64CallLinkSem.stepBound"
    };
    let mut conjuncts = vec![
        ExpectedConjunctSpec::AppHead {
            head_const: exec_head.to_string(),
            required_consts: vec![
                exec_head.to_string(),
                chunks_const.to_string(),
                callees_const.to_string(),
                "X86_64CallLinkSem.initCallLinkState".to_string(),
            ],
        },
        ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![step_const.to_string(), prog_const.to_string()],
        },
    ];
    if inclusive {
        conjuncts.push(ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![
                "X86_64CallLinkSem.inclusiveStepBound".to_string(),
                prog_const.to_string(),
                callees_const.to_string(),
            ],
        });
    }
    conjuncts.extend(common_post_state_conjuncts(static_stack, inclusive));

    ExpectedTheoremSpec::StructuredProp {
        name: name.to_string(),
        expected_leading_foralls: common_call_link_leading_binders(
            static_stack,
            "X86_64CallLinkSem.EntryPreSat",
            entry_pre_const,
        ),
        expected_lets: vec![
            ExpectedLetSpec::RequiredConsts(vec![
                callees_const.to_string(),
                "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
            ]),
            ExpectedLetSpec::RequiredConsts(vec![
                "X86_64CallLinkSem.evalScalarCallProg".to_string(),
                prog_const.to_string(),
            ]),
        ],
        expected_inner_foralls: 1,
        expected_exists_count: if inclusive { 3 } else { 2 },
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            exec_head.to_string(),
            "X86_64CallLinkSem.evalScalarCallProg".to_string(),
            "NobleMemSem.memFramePreserved".to_string(),
            prog_const.to_string(),
            chunks_const.to_string(),
        ],
    }
}

fn build_store_world_sound_theorem_spec(
    name: &str,
    static_stack: u64,
    prog_const: &str,
    entry_pre_const: &str,
    chunks_const: &str,
    callees_const: &str,
    inclusive: bool,
) -> ExpectedTheoremSpec {
    let exec_head = if inclusive {
        "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes"
    } else {
        "X86_64StoreWorldSem.ExecStoreWorldLinked"
    };
    let mut conjuncts = vec![
        ExpectedConjunctSpec::AppHead {
            head_const: exec_head.to_string(),
            required_consts: vec![
                exec_head.to_string(),
                chunks_const.to_string(),
                callees_const.to_string(),
                "X86_64CallLinkSem.initCallLinkState".to_string(),
            ],
        },
        ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.swStepBound".to_string(),
                prog_const.to_string(),
            ],
        },
    ];
    if inclusive {
        conjuncts.push(ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.swInclusiveStepBound".to_string(),
                prog_const.to_string(),
            ],
        });
    }
    conjuncts.extend(common_post_state_conjuncts(static_stack, inclusive));

    ExpectedTheoremSpec::StructuredProp {
        name: name.to_string(),
        expected_leading_foralls: common_call_link_leading_binders(
            static_stack,
            "X86_64StoreWorldSem.SWEntryPreSat",
            entry_pre_const,
        ),
        expected_lets: vec![
            ExpectedLetSpec::RequiredConsts(vec![
                callees_const.to_string(),
                "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
            ]),
            ExpectedLetSpec::RequiredConsts(vec![
                "X86_64StoreWorldSem.evalStoreWorldProg".to_string(),
                prog_const.to_string(),
            ]),
        ],
        expected_inner_foralls: 1,
        expected_exists_count: if inclusive { 3 } else { 2 },
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            exec_head.to_string(),
            "X86_64StoreWorldSem.evalStoreWorldProg".to_string(),
            "NobleMemSem.memFramePreserved".to_string(),
            prog_const.to_string(),
            chunks_const.to_string(),
        ],
    }
}

fn post_field(field: &str, post_bvar: u64) -> ExpectedExprSpec {
    ExpectedExprSpec::App {
        head_const: format!("X86_64CallLinkSem.CallLinkState.{field}"),
        exact_arity: Some(1),
        tail_args: vec![ExpectedExprSpec::BVar(post_bvar)],
        required_consts: Vec::new(),
    }
}

fn init_field(field: &str, init_bvar: u64) -> ExpectedExprSpec {
    ExpectedExprSpec::App {
        head_const: format!("X86_64MemSem.MemAbiInitState.{field}"),
        exact_arity: Some(1),
        tail_args: vec![ExpectedExprSpec::BVar(init_bvar)],
        required_consts: Vec::new(),
    }
}

fn abi_preserved_and_stack_conjuncts(
    static_stack: u64,
    post_bvar: u64,
    init_bvar: u64,
) -> Vec<ExpectedConjunctSpec> {
    vec![
        // memFramePreserved init.mem0 post.mem writable
        ExpectedConjunctSpec::AppHead {
            head_const: "NobleMemSem.memFramePreserved".to_string(),
            required_consts: vec![
                "NobleMemSem.memFramePreserved".to_string(),
                "X86_64MemSem.MemAbiInitState.mem0".to_string(),
                "X86_64CallLinkSem.CallLinkState.mem".to_string(),
            ],
        },
        // post.rbx = init.rbx0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rbx", post_bvar),
            rhs: init_field("rbx0", init_bvar),
        },
        // post.rbp = init.rbp0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rbp", post_bvar),
            rhs: init_field("rbp0", init_bvar),
        },
        // post.r12 = init.r12_0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("r12", post_bvar),
            rhs: init_field("r12_0", init_bvar),
        },
        // post.r13 = init.r13_0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("r13", post_bvar),
            rhs: init_field("r13_0", init_bvar),
        },
        // post.r14 = init.r14_0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("r14", post_bvar),
            rhs: init_field("r14_0", init_bvar),
        },
        // post.r15 = init.r15_0
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("r15", post_bvar),
            rhs: init_field("r15_0", init_bvar),
        },
        // post.rsp = init.rsp0 + 8#64
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rsp", post_bvar),
            rhs: ExpectedExprSpec::App {
                head_const: "HAdd.hAdd".to_string(),
                exact_arity: Some(6),
                tail_args: vec![
                    init_field("rsp0", init_bvar),
                    ExpectedExprSpec::BitVecLit { width: 64, val: 8 },
                ],
                required_consts: Vec::new(),
            },
        },
        // post.retPc = init.retAddr
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("retPc", post_bvar),
            rhs: init_field("retAddr", init_bvar),
        },
        // post.maxStackUsed ≤ static_stack
        ExpectedConjunctSpec::NatLeUpperBound {
            expected_lhs: Some(post_field("maxStackUsed", post_bvar)),
            expected_rhs_nat: static_stack,
            required_consts: vec!["LE.le".to_string()],
        },
    ]
}

fn common_post_state_conjuncts(static_stack: u64, inclusive: bool) -> Vec<ExpectedConjunctSpec> {
    // Binder layout (from outermost to innermost):
    // 11 leading foralls (`init` at pos 3), 2 lets (`spec` at pos 12), 1 inner forall (`havoc`),
    // 2 exists (`steps`, `post`) when `!inclusive` or 3 exists (`steps`, `totalSteps`, `post`)
    // when `inclusive`:
    //   !inclusive: post = BVar(0), spec = BVar(3), init = BVar(12)
    //    inclusive: post = BVar(0), spec = BVar(4), init = BVar(13)
    let post_bvar = 0u64;
    let spec_bvar = if inclusive { 4u64 } else { 3u64 };
    let init_bvar = if inclusive { 13u64 } else { 12u64 };

    let mut conjuncts = vec![
        // post.halted = true
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("halted", post_bvar),
            rhs: ExpectedExprSpec::Const("Bool.true".to_string()),
        },
        // post.rax = spec.1
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rax", post_bvar),
            rhs: ExpectedExprSpec::App {
                head_const: "Prod.fst".to_string(),
                exact_arity: Some(3),
                tail_args: vec![ExpectedExprSpec::BVar(spec_bvar)],
                required_consts: Vec::new(),
            },
        },
        // ∀ addr : BitVec 64, post.mem addr = spec.2 addr
        ExpectedConjunctSpec::ForallEqOperands {
            binder_count: 1,
            required_consts: vec!["BitVec".to_string(), "Eq".to_string()],
            lhs: ExpectedExprSpec::App {
                head_const: "X86_64CallLinkSem.CallLinkState.mem".to_string(),
                exact_arity: Some(2),
                tail_args: vec![
                    ExpectedExprSpec::BVar(post_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
            rhs: ExpectedExprSpec::App {
                head_const: "Prod.snd".to_string(),
                exact_arity: Some(4),
                tail_args: vec![
                    ExpectedExprSpec::BVar(spec_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
        },
    ];
    conjuncts.extend(abi_preserved_and_stack_conjuncts(
        static_stack,
        post_bvar,
        init_bvar,
    ));
    conjuncts
}

fn build_connected_nvme_e2e_theorem_spec(static_stack: u64) -> ExpectedTheoremSpec {
    // Leading foralls (14 binders, since there are 0 `let` binders before `havoc`):
    // 0:ymmInit, 1:zmmHiInit, 2:kInit, 3:c (NvmeFrozenCase), 4:init, 5:writable, 6:stackLimit,
    // 7:stackMem0, 8:halign, 9:hstack, 10:hdisj, 11:hpre, 12:hcase (NvmeCasePrecond c init),
    // 13:havoc (Nat → CallerSavedHavoc).
    // 0 lets, 0 inner foralls, 2 exists (14:steps, 15:post).
    // Inside conjunction body: post = BVar(0), init = BVar(11), c = BVar(12).
    // Inside `∀ addr : BitVec 64`: addr = BVar(0), post = BVar(1), init = BVar(12), c = BVar(13).
    let post_bvar = 0u64;
    let init_bvar = 11u64;
    let case_bvar = 12u64;

    let leading_foralls = vec![
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "X86_64Avx2Sem.Ymm".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.YmmReg".to_string(),
                "BitVec".to_string(),
            ],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "X86_64Avx2Sem.KReg".to_string(),
                "BitVec".to_string(),
            ],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleNvmeConnectedE2E.NvmeFrozenCase".to_string(),
            required_consts: vec!["NobleNvmeConnectedE2E.NvmeFrozenCase".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64MemSem.MemAbiInitState".to_string(),
            required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "List".to_string(),
            required_consts: vec!["NobleMemSem.MemRange".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Nat".to_string(),
            required_consts: vec!["Nat".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleMemSem.Mem".to_string(),
            required_consts: vec!["NobleMemSem.Mem".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Eq".to_string(),
            required_consts: vec!["Eq".to_string(), "HMod.hMod".to_string()],
        },
        ExpectedBinderSpec::NatLeLowerBound {
            expected_lhs_nat: static_stack,
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
            required_consts: vec!["X86_64CallLinkSem.StackMemDisjoint".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
                "swParsedEntryPre".to_string(),
            ],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleNvmeConnectedE2E.NvmeCasePrecond".to_string(),
            required_consts: vec!["NobleNvmeConnectedE2E.NvmeCasePrecond".to_string()],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "Nat".to_string(),
                "X86_64CallLinkSem.CallerSavedHavoc".to_string(),
            ],
        },
    ];

    let mut conjuncts = vec![
        ExpectedConjunctSpec::AppHead {
            head_const: "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
                "swLinkedImageChunks".to_string(),
                "swLinkedCallees".to_string(),
                "X86_64CallLinkSem.initCallLinkState".to_string(),
            ],
        },
        ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.swStepBound".to_string(),
                "swParsedProg".to_string(),
            ],
        },
        // post.halted = true
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("halted", post_bvar),
            rhs: ExpectedExprSpec::Const("Bool.true".to_string()),
        },
        // post.rax = NobleNvmeConnectedE2E.nvmeExpectedRax c
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rax", post_bvar),
            rhs: ExpectedExprSpec::App {
                head_const: "NobleNvmeConnectedE2E.nvmeExpectedRax".to_string(),
                exact_arity: Some(1),
                tail_args: vec![ExpectedExprSpec::BVar(case_bvar)],
                required_consts: Vec::new(),
            },
        },
        // ∀ addr : BitVec 64, post.mem addr = NobleNvmeConnectedE2E.nvmeExpectedMem c init.mem0 init.rdi init.rsi addr
        ExpectedConjunctSpec::ForallEqOperands {
            binder_count: 1,
            required_consts: vec![
                "BitVec".to_string(),
                "Eq".to_string(),
                "NobleNvmeConnectedE2E.nvmeExpectedMem".to_string(),
            ],
            lhs: ExpectedExprSpec::App {
                head_const: "X86_64CallLinkSem.CallLinkState.mem".to_string(),
                exact_arity: Some(2),
                tail_args: vec![
                    ExpectedExprSpec::BVar(post_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
            rhs: ExpectedExprSpec::App {
                head_const: "NobleNvmeConnectedE2E.nvmeExpectedMem".to_string(),
                exact_arity: Some(5),
                tail_args: vec![
                    ExpectedExprSpec::BVar(case_bvar + 1),
                    init_field("mem0", init_bvar + 1),
                    init_field("rdi", init_bvar + 1),
                    init_field("rsi", init_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
        },
    ];
    conjuncts.extend(abi_preserved_and_stack_conjuncts(
        static_stack,
        post_bvar,
        init_bvar,
    ));

    ExpectedTheoremSpec::StructuredProp {
        name: CONNECTED_NVME_E2E_THEOREM.to_string(),
        expected_leading_foralls: leading_foralls,
        expected_lets: Vec::new(),
        expected_inner_foralls: 0,
        expected_exists_count: 2,
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
            "NobleNvmeConnectedE2E.NvmeFrozenCase".to_string(),
            "NobleNvmeConnectedE2E.NvmeCasePrecond".to_string(),
            "NobleNvmeConnectedE2E.nvmeExpectedRax".to_string(),
            "NobleNvmeConnectedE2E.nvmeExpectedMem".to_string(),
            "NobleMemSem.memFramePreserved".to_string(),
            "swParsedProg".to_string(),
            "swLinkedImageChunks".to_string(),
        ],
    }
}

fn build_gpu_connected_e2e_theorem_spec(static_stack: u64) -> ExpectedTheoremSpec {
    // Leading foralls (11 binders for `NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified`):
    // 0:c (GpuFrozenCase), 1:init, 2:writable, 3:stackLimit, 4:stackMem0, 5:halign, 6:hstack,
    // 7:hdisj, 8:hpre (SWEntryPreSat osGpuCompositorEntryPre init writable),
    // 9:hcase (GpuCasePrecond c init), 10:havoc (Nat → CallerSavedHavoc).
    // 0 lets, 0 inner foralls, 2 exists (11:steps, 12:post).
    // Inside conjunction body: post = BVar(0), init = BVar(11), c = BVar(12).
    // Inside `∀ addr : BitVec 64`: addr = BVar(0), post = BVar(1), init = BVar(12), c = BVar(13).
    let post_bvar = 0u64;
    let init_bvar = 11u64;
    let case_bvar = 12u64;

    let leading_foralls = vec![
        ExpectedBinderSpec::AppHead {
            head_const: "NobleGpuConnectedE2E.GpuFrozenCase".to_string(),
            required_consts: vec!["NobleGpuConnectedE2E.GpuFrozenCase".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64MemSem.MemAbiInitState".to_string(),
            required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "List".to_string(),
            required_consts: vec!["NobleMemSem.MemRange".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Nat".to_string(),
            required_consts: vec!["Nat".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleMemSem.Mem".to_string(),
            required_consts: vec!["NobleMemSem.Mem".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "Eq".to_string(),
            required_consts: vec!["Eq".to_string(), "HMod.hMod".to_string()],
        },
        ExpectedBinderSpec::NatLeLowerBound {
            expected_lhs_nat: static_stack,
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
            required_consts: vec!["X86_64CallLinkSem.StackMemDisjoint".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.SWEntryPreSat".to_string(),
                "NobleGpuConnectedE2E.osGpuCompositorEntryPre".to_string(),
            ],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "NobleGpuConnectedE2E.GpuCasePrecond".to_string(),
            required_consts: vec!["NobleGpuConnectedE2E.GpuCasePrecond".to_string()],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec![
                "Nat".to_string(),
                "X86_64CallLinkSem.CallerSavedHavoc".to_string(),
            ],
        },
    ];

    let mut conjuncts = vec![
        ExpectedConjunctSpec::AppHead {
            head_const: "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
                "NobleGpuConnectedE2E.osGpuCompositorChunks".to_string(),
                "X86_64CallLinkSem.initCallLinkState".to_string(),
            ],
        },
        ExpectedConjunctSpec::AppHead {
            head_const: "LE.le".to_string(),
            required_consts: vec![
                "X86_64StoreWorldSem.swStepBound".to_string(),
                "NobleGpuConnectedE2E.osGpuCompositorSwProg".to_string(),
            ],
        },
        // post.halted = true
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("halted", post_bvar),
            rhs: ExpectedExprSpec::Const("Bool.true".to_string()),
        },
        // post.rax = NobleGpuConnectedE2E.gpuExpectedRax c init.mem0 init.rdi init.rsi
        ExpectedConjunctSpec::EqOperands {
            lhs: post_field("rax", post_bvar),
            rhs: ExpectedExprSpec::App {
                head_const: "NobleGpuConnectedE2E.gpuExpectedRax".to_string(),
                exact_arity: Some(4),
                tail_args: vec![
                    ExpectedExprSpec::BVar(case_bvar),
                    init_field("mem0", init_bvar),
                    init_field("rdi", init_bvar),
                    init_field("rsi", init_bvar),
                ],
                required_consts: Vec::new(),
            },
        },
        // ∀ addr : BitVec 64, post.mem addr = NobleGpuConnectedE2E.gpuExpectedMem c init.mem0 init.rdi init.rsi addr
        ExpectedConjunctSpec::ForallEqOperands {
            binder_count: 1,
            required_consts: vec![
                "BitVec".to_string(),
                "Eq".to_string(),
                "NobleGpuConnectedE2E.gpuExpectedMem".to_string(),
            ],
            lhs: ExpectedExprSpec::App {
                head_const: "X86_64CallLinkSem.CallLinkState.mem".to_string(),
                exact_arity: Some(2),
                tail_args: vec![
                    ExpectedExprSpec::BVar(post_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
            rhs: ExpectedExprSpec::App {
                head_const: "NobleGpuConnectedE2E.gpuExpectedMem".to_string(),
                exact_arity: Some(5),
                tail_args: vec![
                    ExpectedExprSpec::BVar(case_bvar + 1),
                    init_field("mem0", init_bvar + 1),
                    init_field("rdi", init_bvar + 1),
                    init_field("rsi", init_bvar + 1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            },
        },
    ];
    conjuncts.extend(abi_preserved_and_stack_conjuncts(
        static_stack,
        post_bvar,
        init_bvar,
    ));

    ExpectedTheoremSpec::StructuredProp {
        name: CONNECTED_GPU_E2E_THEOREM.to_string(),
        expected_leading_foralls: leading_foralls,
        expected_lets: Vec::new(),
        expected_inner_foralls: 0,
        expected_exists_count: 2,
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            "X86_64StoreWorldSem.ExecStoreWorldLinked".to_string(),
            "NobleGpuConnectedE2E.GpuFrozenCase".to_string(),
            "NobleGpuConnectedE2E.GpuCasePrecond".to_string(),
            "NobleGpuConnectedE2E.gpuExpectedRax".to_string(),
            "NobleGpuConnectedE2E.gpuExpectedMem".to_string(),
            "NobleMemSem.memFramePreserved".to_string(),
            "NobleGpuConnectedE2E.osGpuCompositorSwProg".to_string(),
            "NobleGpuConnectedE2E.osGpuCompositorChunks".to_string(),
        ],
    }
}

fn fmt_composed_sw_stmt_lean(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".load {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".loadBE {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".store {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".storeBE {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".callSW {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_composed_sw_stmt_lean(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_composed_sw_stmt_lean(else_body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_composed_sw_stmt_lean(body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(".pair\n");
            out.push_str(&format!("{pad}("));
            fmt_composed_sw_stmt_lean(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_composed_sw_stmt_lean(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn fmt_composed_sw_entry_pre_lean(
    pre: &StoreWorldEntryPre,
    out: &mut String,
) -> Result<(), ReleaseDenial> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    out.push_str("  readableConst := [");
    for (i, &(a, n)) in readable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  writableConst := [");
    for (i, &(a, n)) in writable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  readableSlices := [");
    for (i, &(p, l, m)) in readable_slices.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({p}, {l}, {m})"));
    }
    out.push_str("]\n  writableTables := [");
    for (i, t) in writable_tables.iter().enumerate() {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride: _,
            max_cap,
        } = t;
        if i > 0 {
            out.push_str(", ");
        }
        let shift = t
            .stride_shift()
            .map_err(|e| ReleaseDenial::new("E_RELEASE_BIND_FAILED", e.message))?;
        out.push_str(&format!(
            "{{ baseArgIdx := {ptr_arg}, maskArgIdx := {cap_arg}, strideShift := {shift}, maxMask := {max_cap} }}"
        ));
    }
    out.push_str("]\n  argBounds := [");
    for (i, &(a, lo, hi)) in arg_bounds.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {lo}, {hi})"));
    }
    out.push_str(&format!(
        "]\n  hasWorldToken := {}\n",
        if *has_world_token { "true" } else { "false" }
    ));
    Ok(())
}

fn fmt_balanced_part_names(names: &[String]) -> String {
    if names.len() == 1 {
        names[0].clone()
    } else {
        let mid = names.len() / 2;
        format!(
            "({} ++ {})",
            fmt_balanced_part_names(&names[..mid]),
            fmt_balanced_part_names(&names[mid..])
        )
    }
}

fn emit_chunk_list_literal(chunks: &[&[u8]], out: &mut String) {
    out.push_str("[\n");
    for (ci, chunk) in chunks.iter().enumerate() {
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02x}"));
        }
        out.push(']');
        if ci + 1 < chunks.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push_str("]\n");
}

fn emit_balanced_byte_chunks_def(def_name: &str, bytes: &[u8], out: &mut String) {
    const CHUNK_BYTES: usize = 32;
    const PART_CHUNKS: usize = 48;
    let chunks: Vec<&[u8]> = bytes.chunks(CHUNK_BYTES).collect();
    if chunks.len() <= PART_CHUNKS {
        out.push_str(&format!("def {def_name} : List (List UInt8) := "));
        emit_chunk_list_literal(&chunks, out);
        return;
    }
    let mut part_names = Vec::new();
    for (pi, part) in chunks.chunks(PART_CHUNKS).enumerate() {
        let pname = format!("{def_name}_p{pi}");
        out.push_str(&format!("def {pname} : List (List UInt8) := "));
        emit_chunk_list_literal(part, out);
        out.push('\n');
        part_names.push(pname);
    }
    out.push_str(&format!(
        "def {def_name} : List (List UInt8) :=\n  {}\n",
        fmt_balanced_part_names(&part_names)
    ));
}

pub(super) fn build_composed_nvme_auth_e2e_theorem_spec(static_stack: u64) -> ExpectedTheoremSpec {
    let c = |name: &str| ExpectedExprSpec::Const(name.to_string());
    let bvar = ExpectedExprSpec::BVar;
    let nat = ExpectedExprSpec::NatLit;
    let u8lit = ExpectedExprSpec::UInt8Lit;
    let bv64 = |val: u64| ExpectedExprSpec::BitVecLit { width: 64, val };
    let app = |head: &str, args: Vec<ExpectedExprSpec>| ExpectedExprSpec::App {
        head_const: head.to_string(),
        exact_arity: Some(args.len()),
        tail_args: args,
        required_consts: Vec::new(),
    };
    let forall_e = |ty: ExpectedExprSpec, body: ExpectedExprSpec| ExpectedExprSpec::Forall {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let lam = |body: ExpectedExprSpec| ExpectedExprSpec::Lam {
        body: Box::new(body),
    };
    let and_e = |a: ExpectedExprSpec, b: ExpectedExprSpec| app("And", vec![a, b]);
    let or_e = |a: ExpectedExprSpec, b: ExpectedExprSpec| app("Or", vec![a, b]);
    let not_e = |a: ExpectedExprSpec| app("Not", vec![a]);
    let eq_e = |ty: ExpectedExprSpec, lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app("Eq", vec![ty, lhs, rhs])
    };
    let ne_e = |ty: ExpectedExprSpec, lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app("Ne", vec![ty, lhs, rhs])
    };
    let exists_e = |ty: ExpectedExprSpec, body: ExpectedExprSpec| app("Exists", vec![ty, lam(body)]);
    let bv64_ty = || app("BitVec", vec![nat(64)]);
    let bv64_add = |lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app(
            "HAdd.hAdd",
            vec![
                bv64_ty(),
                bv64_ty(),
                bv64_ty(),
                app(
                    "instHAdd",
                    vec![bv64_ty(), app("BitVec.instAdd", vec![nat(64)])],
                ),
                lhs,
                rhs,
            ],
        )
    };
    let list_ty = |elem: ExpectedExprSpec| app("List", vec![elem]);
    let list_nil = |elem: ExpectedExprSpec| app("List.nil", vec![elem]);
    let list_cons = |elem: ExpectedExprSpec, hd: ExpectedExprSpec, tl: ExpectedExprSpec| {
        app("List.cons", vec![elem, hd, tl])
    };
    let ev_ty = || c("NobleAuthorityInterfaceSem.ProtectedEvent");
    let permit_ty = || c("NobleAuthorityInterfaceSem.AuthPermit");
    let init_field = |field: &str, init_bvar: u64| {
        app(
            &format!("X86_64MemSem.MemAbiInitState.{field}"),
            vec![bvar(init_bvar)],
        )
    };
    let init_mem0_at = |init_bvar: u64, addr: ExpectedExprSpec| {
        app(
            "X86_64MemSem.MemAbiInitState.mem0",
            vec![bvar(init_bvar), addr],
        )
    };
    let read_u64 = |mem: ExpectedExprSpec, addr: ExpectedExprSpec| {
        app("NobleMemSem.readU64", vec![mem, addr])
    };
    let ra_halted = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.halted",
            vec![bvar(st_bvar)],
        )
    };
    let ra_call_count = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.callCount",
            vec![bvar(st_bvar)],
        )
    };
    let ra_rax = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.regs",
            vec![bvar(st_bvar), c("X86_64RegAllocSem.Gpr.rax")],
        )
    };
    let ra_mem = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.mem",
            vec![bvar(st_bvar)],
        )
    };
    let ra_mem_at = |st_bvar: u64, addr: ExpectedExprSpec| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.mem",
            vec![bvar(st_bvar), addr],
        )
    };
    let booted_word = |init_bvar: u64| {
        read_u64(
            init_field("mem0", init_bvar),
            bv64_add(bv64_add(init_field("rdi", init_bvar), bv64(2240)), bv64(0)),
        )
    };
    let eval_child = |child_const: &str,
                      arg0: ExpectedExprSpec,
                      arg1: ExpectedExprSpec,
                      arg2: ExpectedExprSpec,
                      arg3: ExpectedExprSpec,
                      mem: ExpectedExprSpec| {
        app(
            "Prod.fst",
            vec![
                bv64_ty(),
                c("NobleMemSem.Mem"),
                app(
                    "X86_64StoreWorldSem.evalStoreWorldProg",
                    vec![
                        c(child_const),
                        list_nil(c("X86_64CallLinkSem.LinkEntry")),
                        arg0,
                        arg1,
                        arg2,
                        arg3,
                        mem,
                    ],
                ),
            ],
        )
    };
    let exec_with_events = |cfg_b: u64,
                            init_b: u64,
                            writ_b: u64,
                            hav_b: u64,
                            steps_b: u64,
                            evs: ExpectedExprSpec,
                            s0_b: u64,
                            st_b: u64| {
        app(
            "NobleRegAllocTraceSem.ExecRALinkedWithEvents",
            vec![
                bvar(cfg_b),
                c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes"),
                c("NobleComposedNvmeAuthE2E.realComposedCallees"),
                init_field("readable", init_b),
                bvar(writ_b),
                bvar(hav_b),
                bvar(steps_b),
                evs,
                bvar(s0_b),
                bvar(st_b),
            ],
        )
    };
    let nvme_unchanged = |st_b: u64, init_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "NobleComposedNvmeAuthE2E.nvmeStateRange",
                            vec![init_field("rdi", init_b + 1)],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    init_mem0_at(init_b + 2, bvar(1)),
                ),
            ),
        )
    };
    let nvme_matches_spec = |st_b: u64, init_b: u64, sub_op_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "NobleComposedNvmeAuthE2E.nvmeStateRange",
                            vec![init_field("rdi", init_b + 1)],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    app(
                        "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem",
                        vec![
                            init_field("mem0", init_b + 2),
                            bv64_add(init_field("rdi", init_b + 2), bv64(8192)),
                            init_field("rsi", init_b + 2),
                            bvar(sub_op_b + 2),
                            bvar(1),
                        ],
                    ),
                ),
            ),
        )
    };
    let io_out_matches_spec = |st_b: u64, init_b: u64, sub_op_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "Prod.mk",
                            vec![
                                bv64_ty(),
                                bv64_ty(),
                                bv64_add(init_field("rsi", init_b + 1), bv64(96)),
                                bv64(24),
                            ],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    app(
                        "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem",
                        vec![
                            init_field("mem0", init_b + 2),
                            bv64_add(init_field("rdi", init_b + 2), bv64(8192)),
                            init_field("rsi", init_b + 2),
                            bvar(sub_op_b + 2),
                            bvar(1),
                        ],
                    ),
                ),
            ),
        )
    };
    let denied_trace = |init_b: u64, cap_slot_b: u64, cap_gen_b: u64, req_r_b: u64| {
        list_cons(
            ev_ty(),
            app(
                "NobleAuthorityInterfaceSem.ProtectedEvent.invokeAuthority",
                vec![
                    c("NobleComposedNvmeAuthE2E.capAuthId"),
                    app(
                        "NobleComposedNvmeAuthE2E.mkNvmeAuthRequest",
                        vec![
                            init_field("rdi", init_b),
                            bvar(cap_slot_b),
                            bvar(cap_gen_b),
                            bvar(req_r_b),
                        ],
                    ),
                    app("Option.none", vec![permit_ty()]),
                ],
            ),
            list_nil(ev_ty()),
        )
    };
    let authorized_trace = |init_b: u64, cap_slot_b: u64, cap_gen_b: u64, req_r_b: u64| {
        let permit = app(
            "Option.some",
            vec![
                permit_ty(),
                app(
                    "NobleComposedNvmeAuthE2E.mkNvmeAuthPermit",
                    vec![
                        init_field("rdi", init_b),
                        bvar(cap_slot_b),
                        bvar(cap_gen_b),
                        bvar(req_r_b),
                    ],
                ),
            ],
        );
        list_cons(
            ev_ty(),
            app(
                "NobleAuthorityInterfaceSem.ProtectedEvent.invokeAuthority",
                vec![
                    c("NobleComposedNvmeAuthE2E.capAuthId"),
                    app(
                        "NobleComposedNvmeAuthE2E.mkNvmeAuthRequest",
                        vec![
                            init_field("rdi", init_b),
                            bvar(cap_slot_b),
                            bvar(cap_gen_b),
                            bvar(req_r_b),
                        ],
                    ),
                    permit.clone(),
                ],
            ),
            list_cons(
                ev_ty(),
                app(
                    "NobleAuthorityInterfaceSem.ProtectedEvent.commitProtectedSink",
                    vec![
                        c("NobleComposedNvmeAuthE2E.nvmeSinkId"),
                        bv64_add(init_field("rdi", init_b), bv64(8192)),
                        permit,
                    ],
                ),
                list_nil(ev_ty()),
            ),
        )
    };
    let has_pad_at = |offset: u64, count: u64| {
        app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes"),
                nat(offset),
                app("List.replicate", vec![c("UInt8"), nat(count), u8lit(0xcc)]),
            ],
        )
    };
    let has_child_at = |offset: u64, child_chunks_const: &str| {
        app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes"),
                nat(offset),
                app("List.flatten", vec![c("UInt8"), c(child_chunks_const)]),
            ],
        )
    };
    const ERR_EACCES_U64: u64 = 18_446_744_073_709_551_586; // -30i64 as u64 (0xffffffffffffffe2#64)

    // 11 exact leading forall binders (ZERO abstract ComposedChildren quantifier!).
    let leading_foralls = vec![
        // [0] init : MemAbiInitState
        ExpectedBinderSpec::ExactExpr(c("X86_64MemSem.MemAbiInitState")),
        // [1] writable : List MemRange
        ExpectedBinderSpec::ExactExpr(list_ty(c("NobleMemSem.MemRange"))),
        // [2] stackLimit : Nat
        ExpectedBinderSpec::ExactExpr(c("Nat")),
        // [3] stackMem0 : Mem
        ExpectedBinderSpec::ExactExpr(c("NobleMemSem.Mem")),
        // [4] havoc : RAHavoc
        ExpectedBinderSpec::ExactExpr(c("X86_64RegAllocLinkedSem.RAHavoc")),
        // [5] hevent : init.rdx = 3#64
        ExpectedBinderSpec::ExactExpr(eq_e(bv64_ty(), init_field("rdx", 4), bv64(3))),
        // [6] halign : init.rsp0.toNat % 16 = 8
        ExpectedBinderSpec::ExactExpr(eq_e(
            c("Nat"),
            app(
                "HMod.hMod",
                vec![
                    c("Nat"),
                    c("Nat"),
                    c("Nat"),
                    app("instHMod", vec![c("Nat"), c("Nat.instMod")]),
                    app("BitVec.toNat", vec![nat(64), init_field("rsp0", 5)]),
                    nat(16),
                ],
            ),
            nat(8),
        )),
        // [7] hstack : 1112 ≤ stackLimit
        ExpectedBinderSpec::ExactExpr(app(
            "LE.le",
            vec![c("Nat"), c("instLENat"), nat(static_stack), bvar(4)],
        )),
        // [8] hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable
        ExpectedBinderSpec::ExactExpr(app(
            "X86_64CallLinkSem.StackMemDisjoint",
            vec![
                init_field("rsp0", 7),
                bvar(5),
                init_field("readable", 7),
                bvar(6),
            ],
        )),
        // [9] hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable
        ExpectedBinderSpec::ExactExpr(app(
            "X86_64StoreWorldSem.SWEntryPreSat",
            vec![
                c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre"),
                bvar(8),
                bvar(7),
            ],
        )),
        // [10] harena : RootWorldIoDisjoint init.rdi init.rsi
        ExpectedBinderSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.RootWorldIoDisjoint",
            vec![init_field("rdi", 9), init_field("rsi", 9)],
        )),
    ];

    // 10 exact let-bindings (distinct mailbox offsets 24#64, 32#64, 0#64, 8#64 + concrete childProg_1).
    let expected_lets = vec![
        // Let[0] cfg := realNvmeAuthCfg init.rdi
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.realNvmeAuthCfg",
            vec![init_field("rdi", 10)],
        )),
        // Let[1] subOp := readU64 init.mem0 (init.rsi + 24#64)
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 11),
            bv64_add(init_field("rsi", 11), bv64(24)),
        )),
        // Let[2] opcode := readU64 init.mem0 (init.rsi + 32#64)
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 12),
            bv64_add(init_field("rsi", 12), bv64(32)),
        )),
        // Let[3] capSlot := readU64 init.mem0 (init.rsi + 0#64)
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 13),
            bv64_add(init_field("rsi", 13), bv64(0)),
        )),
        // Let[4] capGen := readU64 init.mem0 (init.rsi + 8#64)
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 14),
            bv64_add(init_field("rsi", 14), bv64(8)),
        )),
        // Let[5] reqR := requiredNvmeRight subOp opcode
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.requiredNvmeRight",
            vec![bvar(3), bvar(2)],
        )),
        // Let[6] mPre := memPreCheckEvent3 init.mem0 init.rsi
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.memPreCheckEvent3",
            vec![init_field("mem0", 16), init_field("rsi", 16)],
        )),
        // Let[7] checkOk := (evalStoreWorldProg childProg_1 [] (rdi+0#64) rsi 2#64 0#64 mPre).1 == 0#64
        ExpectedLetSpec::ExactExpr(app(
            "BEq.beq",
            vec![
                bv64_ty(),
                app(
                    "instBEqOfDecidableEq",
                    vec![bv64_ty(), app("instDecidableEqBitVec", vec![nat(64)])],
                ),
                eval_child(
                    "NobleComposedNvmeAuthE2E.childProg_1",
                    bv64_add(init_field("rdi", 17), bv64(0)),
                    init_field("rsi", 17),
                    bv64(2),
                    bv64(0),
                    bvar(0),
                ),
                bv64(0),
            ],
        )),
        // Let[8] policy := nvmeAuthPolicy init.rdi capGen reqR checkOk
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.nvmeAuthPolicy",
            vec![init_field("rdi", 18), bvar(3), bvar(2), bvar(0)],
        )),
        // Let[9] s0 := mkInitialRAState init stackLimit stackMem0
        ExpectedLetSpec::ExactExpr(app(
            "X86_64RegAllocLinkedSem.mkInitialRAState",
            vec![bvar(19), bvar(17), bvar(16)],
        )),
    ];

    // 15 exact right-nested And conjuncts (ZERO occurrence-only fallback!).
    let conjuncts = vec![
        // Conj[0]: osStepRootNvmeAuthV2LinkedBytes.length = 13891
        ExpectedConjunctSpec::ExactExpr(eq_e(
            c("Nat"),
            app(
                "List.length",
                vec![
                    c("UInt8"),
                    c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes"),
                ],
            ),
            nat(13891),
        )),
        // Conj[1..8]: Exact INT3 padding & all 4 embedded child slices at exact offsets
        ExpectedConjunctSpec::ExactExpr(has_pad_at(2966, 10)),
        ExpectedConjunctSpec::ExactExpr(has_child_at(
            2976,
            "NobleComposedNvmeAuthE2E.childBytesChunks_0",
        )),
        ExpectedConjunctSpec::ExactExpr(has_pad_at(3545, 7)),
        ExpectedConjunctSpec::ExactExpr(has_child_at(
            3552,
            "NobleComposedNvmeAuthE2E.childBytesChunks_1",
        )),
        ExpectedConjunctSpec::ExactExpr(has_pad_at(6279, 9)),
        ExpectedConjunctSpec::ExactExpr(has_child_at(
            6288,
            "NobleComposedNvmeAuthE2E.childBytesChunks_2",
        )),
        ExpectedConjunctSpec::ExactExpr(has_pad_at(10360, 8)),
        ExpectedConjunctSpec::ExactExpr(has_child_at(
            10368,
            "NobleComposedNvmeAuthE2E.childBytesChunks_3",
        )),
        // Conj[9]: raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg (realComposedCallees.map toLinkEntry) = 1112
        ExpectedConjunctSpec::ExactExpr(eq_e(
            c("Nat"),
            app(
                "X86_64RegAllocLinkedSem.raStaticStackBound",
                vec![
                    c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthPlan"),
                    c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthProg"),
                    app(
                        "List.map",
                        vec![
                            c("X86_64RegAllocLinkedSem.RALinkedCallee"),
                            c("X86_64CallLinkSem.LinkEntry"),
                            c("X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry"),
                            c("NobleComposedNvmeAuthE2E.realComposedCallees"),
                        ],
                    ),
                ],
            ),
            nat(static_stack),
        )),
        // Conj[10]: ∀ steps machEvs st, ExecRALinkedWithEvents ... → EventTraceAuthorized policy machEvs ∧ SinkPrecededByMatchingCheck machEvs
        ExpectedConjunctSpec::ExactExpr(forall_e(
            c("Nat"),
            forall_e(
                list_ty(ev_ty()),
                forall_e(
                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                    forall_e(
                        exec_with_events(12, 23, 22, 19, 2, bvar(1), 3, 0),
                        and_e(
                            app(
                                "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                vec![bvar(5), bvar(2)],
                            ),
                            app(
                                "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                vec![bvar(2)],
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[11]: ∀ steps st, ExecRALinked ... → ∃ machEvs, ExecRALinkedWithEvents ... ∧ EventTraceAuthorized ∧ SinkPrecededByMatchingCheck
        ExpectedConjunctSpec::ExactExpr(forall_e(
            c("Nat"),
            forall_e(
                c("X86_64RegAllocLinkedSem.RALinkedState"),
                forall_e(
                    app(
                        "X86_64RegAllocLinkedSem.ExecRALinked",
                        vec![
                            c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes"),
                            c("NobleComposedNvmeAuthE2E.realComposedCallees"),
                            init_field("readable", 22),
                            bvar(21),
                            bvar(18),
                            bvar(1),
                            bvar(2),
                            bvar(0),
                        ],
                    ),
                    exists_e(
                        list_ty(ev_ty()),
                        and_e(
                            exec_with_events(13, 24, 23, 20, 3, bvar(0), 4, 2),
                            and_e(
                                app(
                                    "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                    vec![bvar(5), bvar(0)],
                                ),
                                app(
                                    "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                    vec![bvar(0)],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[12]: Unbooted branch (booted = 0#64) -> existential witness + universal prefix invariant
        ExpectedConjunctSpec::ExactExpr(forall_e(
            eq_e(bv64_ty(), booted_word(20), bv64(0)),
            and_e(
                exists_e(
                    c("Nat"),
                    exists_e(
                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                        and_e(
                            exec_with_events(12, 23, 22, 19, 1, list_nil(ev_ty()), 3, 0),
                            and_e(
                                eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                and_e(
                                    eq_e(c("Nat"), ra_call_count(0), nat(0)),
                                    and_e(
                                        eq_e(bv64_ty(), ra_rax(0), bv64(ERR_EACCES_U64)),
                                        nvme_unchanged(0, 23),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                forall_e(
                    c("Nat"),
                    forall_e(
                        list_ty(ev_ty()),
                        forall_e(
                            c("X86_64RegAllocLinkedSem.RALinkedState"),
                            forall_e(
                                exec_with_events(13, 24, 23, 20, 2, bvar(1), 4, 0),
                                and_e(
                                    eq_e(list_ty(ev_ty()), bvar(2), list_nil(ev_ty())),
                                    and_e(
                                        eq_e(c("Nat"), ra_call_count(1), nat(0)),
                                        and_e(
                                            nvme_unchanged(1, 25),
                                            forall_e(
                                                eq_e(c("Bool"), ra_halted(1), c("Bool.true")),
                                                eq_e(bv64_ty(), ra_rax(2), bv64(ERR_EACCES_U64)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[13]: Denied branch (booted ≠ 0#64, subOp ∈ {1,2}, ¬Event3CapAuthorized)
        ExpectedConjunctSpec::ExactExpr(forall_e(
            ne_e(bv64_ty(), booted_word(20), bv64(0)),
            forall_e(
                or_e(
                    eq_e(bv64_ty(), bvar(9), bv64(1)),
                    eq_e(bv64_ty(), bvar(9), bv64(2)),
                ),
                forall_e(
                    not_e(app(
                        "NobleComposedNvmeAuthE2E.Event3CapAuthorized",
                        vec![
                            init_field("mem0", 22),
                            init_field("rdi", 22),
                            init_field("rsi", 22),
                        ],
                    )),
                    and_e(
                        eq_e(
                            bv64_ty(),
                            eval_child(
                                "NobleComposedNvmeAuthE2E.childProg_1",
                                bv64_add(init_field("rdi", 23), bv64(0)),
                                init_field("rsi", 23),
                                bv64(2),
                                bv64(0),
                                bvar(6),
                            ),
                            bv64(ERR_EACCES_U64),
                        ),
                        and_e(
                            exists_e(
                                c("Nat"),
                                exists_e(
                                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                                    and_e(
                                        exec_with_events(
                                            14,
                                            25,
                                            24,
                                            21,
                                            1,
                                            denied_trace(25, 11, 10, 9),
                                            5,
                                            0,
                                        ),
                                        and_e(
                                            eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                            and_e(
                                                eq_e(c("Nat"), ra_call_count(0), nat(1)),
                                                and_e(
                                                    eq_e(
                                                        bv64_ty(),
                                                        ra_rax(0),
                                                        bv64(ERR_EACCES_U64),
                                                    ),
                                                    nvme_unchanged(0, 25),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            forall_e(
                                c("Nat"),
                                forall_e(
                                    list_ty(ev_ty()),
                                    forall_e(
                                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                                        forall_e(
                                            exec_with_events(15, 26, 25, 22, 2, bvar(1), 6, 0),
                                            and_e(
                                                eq_e(
                                                    c("Nat"),
                                                    app(
                                                        "List.countP",
                                                        vec![
                                                            ev_ty(),
                                                            c("NobleComposedNvmeAuthE2E.isNvmeSinkEvent"),
                                                            bvar(2),
                                                        ],
                                                    ),
                                                    nat(0),
                                                ),
                                                and_e(
                                                    nvme_unchanged(1, 27),
                                                    forall_e(
                                                        eq_e(
                                                            c("Bool"),
                                                            ra_halted(1),
                                                            c("Bool.true"),
                                                        ),
                                                        and_e(
                                                            eq_e(
                                                                list_ty(ev_ty()),
                                                                bvar(3),
                                                                denied_trace(28, 14, 13, 12),
                                                            ),
                                                            and_e(
                                                                eq_e(
                                                                    c("Nat"),
                                                                    ra_call_count(2),
                                                                    nat(1),
                                                                ),
                                                                eq_e(
                                                                    bv64_ty(),
                                                                    ra_rax(2),
                                                                    bv64(ERR_EACCES_U64),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[14]: Authorized branch (booted ≠ 0#64, subOp ∈ {1,2}, Event3CapAuthorized)
        ExpectedConjunctSpec::ExactExpr(forall_e(
            ne_e(bv64_ty(), booted_word(20), bv64(0)),
            forall_e(
                or_e(
                    eq_e(bv64_ty(), bvar(9), bv64(1)),
                    eq_e(bv64_ty(), bvar(9), bv64(2)),
                ),
                forall_e(
                    app(
                        "NobleComposedNvmeAuthE2E.Event3CapAuthorized",
                        vec![
                            init_field("mem0", 22),
                            init_field("rdi", 22),
                            init_field("rsi", 22),
                        ],
                    ),
                    and_e(
                        eq_e(
                            bv64_ty(),
                            eval_child(
                                "NobleComposedNvmeAuthE2E.childProg_1",
                                bv64_add(init_field("rdi", 23), bv64(0)),
                                init_field("rsi", 23),
                                bv64(2),
                                bv64(0),
                                bvar(6),
                            ),
                            bv64(0),
                        ),
                        and_e(
                            exists_e(
                                c("Nat"),
                                exists_e(
                                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                                    and_e(
                                        exec_with_events(
                                            14,
                                            25,
                                            24,
                                            21,
                                            1,
                                            authorized_trace(25, 11, 10, 9),
                                            5,
                                            0,
                                        ),
                                        and_e(
                                            eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                            and_e(
                                                eq_e(c("Nat"), ra_call_count(0), nat(2)),
                                                and_e(
                                                    eq_e(
                                                        bv64_ty(),
                                                        ra_rax(0),
                                                        eval_child(
                                                            "NobleComposedNvmeAuthE2E.childProg_3",
                                                            bv64_add(
                                                                init_field("rdi", 25),
                                                                bv64(8192),
                                                            ),
                                                            init_field("rsi", 25),
                                                            bvar(13),
                                                            bv64(0),
                                                            bvar(8),
                                                        ),
                                                    ),
                                                    and_e(
                                                        eq_e(
                                                            bv64_ty(),
                                                            ra_rax(0),
                                                            app(
                                                                "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet",
                                                                vec![
                                                                    init_field("mem0", 25),
                                                                    bv64_add(
                                                                        init_field("rdi", 25),
                                                                        bv64(8192),
                                                                    ),
                                                                    init_field("rsi", 25),
                                                                    bvar(13),
                                                                ],
                                                            ),
                                                        ),
                                                        and_e(
                                                            nvme_matches_spec(0, 25, 13),
                                                            and_e(
                                                                io_out_matches_spec(0, 25, 13),
                                                                eq_e(
                                                                    bv64_ty(),
                                                                    read_u64(
                                                                        ra_mem(0),
                                                                        bv64_add(
                                                                            init_field("rsi", 25),
                                                                            bv64(120),
                                                                        ),
                                                                    ),
                                                                    ra_rax(0),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            forall_e(
                                c("Nat"),
                                forall_e(
                                    list_ty(ev_ty()),
                                    forall_e(
                                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                                        forall_e(
                                            exec_with_events(15, 26, 25, 22, 2, bvar(1), 6, 0),
                                            forall_e(
                                                eq_e(c("Bool"), ra_halted(1), c("Bool.true")),
                                                and_e(
                                                    eq_e(
                                                        list_ty(ev_ty()),
                                                        bvar(3),
                                                        authorized_trace(28, 14, 13, 12),
                                                    ),
                                                    and_e(
                                                        eq_e(c("Nat"), ra_call_count(2), nat(2)),
                                                        and_e(
                                                            eq_e(
                                                                bv64_ty(),
                                                                ra_rax(2),
                                                                eval_child(
                                                                    "NobleComposedNvmeAuthE2E.childProg_3",
                                                                    bv64_add(
                                                                        init_field("rdi", 28),
                                                                        bv64(8192),
                                                                    ),
                                                                    init_field("rsi", 28),
                                                                    bvar(16),
                                                                    bv64(0),
                                                                    bvar(11),
                                                                ),
                                                            ),
                                                            and_e(
                                                                eq_e(
                                                                    bv64_ty(),
                                                                    ra_rax(2),
                                                                    app(
                                                                        "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet",
                                                                        vec![
                                                                            init_field("mem0", 28),
                                                                            bv64_add(
                                                                                init_field("rdi", 28),
                                                                                bv64(8192),
                                                                            ),
                                                                            init_field("rsi", 28),
                                                                            bvar(16),
                                                                        ],
                                                                    ),
                                                                ),
                                                                and_e(
                                                                    nvme_matches_spec(2, 28, 16),
                                                                    and_e(
                                                                        io_out_matches_spec(
                                                                            2, 28, 16,
                                                                        ),
                                                                        eq_e(
                                                                            bv64_ty(),
                                                                            read_u64(
                                                                                ra_mem(2),
                                                                                bv64_add(
                                                                                    init_field(
                                                                                        "rsi", 28,
                                                                                    ),
                                                                                    bv64(120),
                                                                                ),
                                                                            ),
                                                                            ra_rax(2),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
    ];

    ExpectedTheoremSpec::StructuredProp {
        name: COMPOSED_NVME_AUTH_E2E_THEOREM.to_string(),
        expected_leading_foralls: leading_foralls,
        expected_lets,
        expected_inner_foralls: 0,
        expected_exists_count: 0,
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            "NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2LinkedBytes".to_string(),
            "NobleComposedNvmeAuthE2E.realComposedCallees".to_string(),
            "NobleComposedNvmeAuthE2E.childProg_1".to_string(),
            "NobleComposedNvmeAuthE2E.childProg_3".to_string(),
            "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet".to_string(),
            "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem".to_string(),
            "X86_64RegAllocLinkedSem.raStaticStackBound".to_string(),
            "X86_64RegAllocLinkedSem.ExecRALinked".to_string(),
            "NobleRegAllocTraceSem.ExecRALinkedWithEvents".to_string(),
            "NobleAuthorityInterfaceSem.EventTraceAuthorized".to_string(),
            "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck".to_string(),
        ],
    }
}

fn build_nat_list_expr_spec(vals: &[usize]) -> ExpectedExprSpec {
    let mut acc = ExpectedExprSpec::App {
        head_const: "List.nil".to_string(),
        exact_arity: Some(1),
        tail_args: vec![ExpectedExprSpec::Const("Nat".to_string())],
        required_consts: Vec::new(),
    };
    for &v in vals.iter().rev() {
        acc = ExpectedExprSpec::App {
            head_const: "List.cons".to_string(),
            exact_arity: Some(3),
            tail_args: vec![
                ExpectedExprSpec::Const("Nat".to_string()),
                ExpectedExprSpec::NatLit(v as u64),
                acc,
            ],
            required_consts: Vec::new(),
        };
    }
    acc
}

fn build_store_world_stmt_expr_spec(stmt: &StoreWorldStmt) -> ExpectedExprSpec {
    let c = |name: String| ExpectedExprSpec::Const(name);
    let nat = |v: usize| ExpectedExprSpec::NatLit(v as u64);
    let app = |head: &str, args: Vec<ExpectedExprSpec>| ExpectedExprSpec::App {
        head_const: head.to_string(),
        exact_arity: Some(args.len()),
        tail_args: args,
        required_consts: Vec::new(),
    };
    match stmt {
        StoreWorldStmt::Nop => c("X86_64StoreWorldSem.StoreWorldStmt.nop".to_string()),
        StoreWorldStmt::SetConst { dst, imm } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.setConst",
            vec![nat(*dst), ExpectedExprSpec::BitVecLit { width: 64, val: *imm }],
        ),
        StoreWorldStmt::Copy { dst, src } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.copy",
            vec![nat(*dst), nat(*src)],
        ),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.binOp",
            vec![
                c(format!(
                    "X86_64CallLinkSem.ScalarBinOp.{}",
                    op.lean_ctor().trim_start_matches('.')
                )),
                nat(*dst),
                nat(*lhs),
                nat(*rhs),
            ],
        ),
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.load",
            vec![
                c(format!(
                    "X86_64StoreWorldSem.MemRegionClass.{}",
                    rc.lean_ctor().trim_start_matches('.')
                )),
                c(format!(
                    "X86_64CallLinkSem.LoadWidth.{}",
                    width.lean_ctor().trim_start_matches('.')
                )),
                nat(*dst),
                nat(*base),
                nat(*idx),
            ],
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.loadBE",
            vec![
                c(format!(
                    "X86_64StoreWorldSem.MemRegionClass.{}",
                    rc.lean_ctor().trim_start_matches('.')
                )),
                c(format!(
                    "X86_64CallLinkSem.LoadWidth.{}",
                    width.lean_ctor().trim_start_matches('.')
                )),
                nat(*dst),
                nat(*base),
                nat(*idx),
            ],
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.store",
            vec![
                c(format!(
                    "X86_64StoreWorldSem.MemRegionClass.{}",
                    rc.lean_ctor().trim_start_matches('.')
                )),
                c(format!(
                    "X86_64StoreWorldSem.StoreWidth.{}",
                    width.lean_ctor().trim_start_matches('.')
                )),
                nat(*base),
                nat(*idx),
                nat(*val),
            ],
        ),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.storeBE",
            vec![
                c(format!(
                    "X86_64StoreWorldSem.MemRegionClass.{}",
                    rc.lean_ctor().trim_start_matches('.')
                )),
                c(format!(
                    "X86_64StoreWorldSem.StoreWidth.{}",
                    width.lean_ctor().trim_start_matches('.')
                )),
                nat(*base),
                nat(*idx),
                nat(*val),
            ],
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.call",
            vec![
                nat(*dst),
                nat(*callee_idx),
                ExpectedExprSpec::StrLit(callee_hash.as_str().to_string()),
                build_nat_list_expr_spec(args),
            ],
        ),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.callSW",
            vec![
                nat(*dst),
                nat(*callee_idx),
                ExpectedExprSpec::StrLit(callee_hash.as_str().to_string()),
                build_nat_list_expr_spec(args),
            ],
        ),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.ifNz",
            vec![
                nat(*cond),
                build_store_world_stmt_expr_spec(then_body),
                build_store_world_stmt_expr_spec(else_body),
            ],
        ),
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => app(
            "X86_64StoreWorldSem.StoreWorldStmt.forLoop",
            vec![
                nat(*count_slot),
                nat(*iter_slot),
                build_store_world_stmt_expr_spec(body),
            ],
        ),
        StoreWorldStmt::Pair(a, b) => app(
            "X86_64StoreWorldSem.StoreWorldStmt.pair",
            vec![
                build_store_world_stmt_expr_spec(a),
                build_store_world_stmt_expr_spec(b),
            ],
        ),
    }
}

pub(super) fn build_store_world_prog_expr_spec(prog: &StoreWorldSsaProgram) -> ExpectedExprSpec {
    ExpectedExprSpec::App {
        head_const: "X86_64StoreWorldSem.StoreWorldProg.mk".to_string(),
        exact_arity: Some(5),
        tail_args: vec![
            ExpectedExprSpec::NatLit(prog.num_slots() as u64),
            ExpectedExprSpec::NatLit(prog.frame_bytes() as u64),
            build_store_world_stmt_expr_spec(prog.body()),
            ExpectedExprSpec::NatLit(prog.ret_slot() as u64),
            ExpectedExprSpec::Const("Bool.true".to_string()),
        ],
        required_consts: Vec::new(),
    }
}

pub(super) fn build_composed_nvme_auth_parametric_theorem_spec(
    cand_nvme_import_id_hex: &str,
    cand_nvme_prog: &StoreWorldSsaProgram,
    cand_root_prog: &StoreWorldSsaProgram,
    cand_child_stack: u64,
    root_peak_stack: u64,
) -> ExpectedTheoremSpec {
    let c = |name: &str| ExpectedExprSpec::Const(name.to_string());
    let bvar = ExpectedExprSpec::BVar;
    let nat = ExpectedExprSpec::NatLit;
    let u8lit = ExpectedExprSpec::UInt8Lit;
    let bv64 = |val: u64| ExpectedExprSpec::BitVecLit { width: 64, val };
    let app = |head: &str, args: Vec<ExpectedExprSpec>| ExpectedExprSpec::App {
        head_const: head.to_string(),
        exact_arity: Some(args.len()),
        tail_args: args,
        required_consts: Vec::new(),
    };
    let forall_e = |ty: ExpectedExprSpec, body: ExpectedExprSpec| ExpectedExprSpec::Forall {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let lam = |body: ExpectedExprSpec| ExpectedExprSpec::Lam {
        body: Box::new(body),
    };
    let and_e = |a: ExpectedExprSpec, b: ExpectedExprSpec| app("And", vec![a, b]);
    let or_e = |a: ExpectedExprSpec, b: ExpectedExprSpec| app("Or", vec![a, b]);
    let not_e = |a: ExpectedExprSpec| app("Not", vec![a]);
    let eq_e = |ty: ExpectedExprSpec, lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app("Eq", vec![ty, lhs, rhs])
    };
    let ne_e = |ty: ExpectedExprSpec, lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app("Ne", vec![ty, lhs, rhs])
    };
    let exists_e = |ty: ExpectedExprSpec, body: ExpectedExprSpec| app("Exists", vec![ty, lam(body)]);
    let bv64_ty = || app("BitVec", vec![nat(64)]);
    let bv64_add = |lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app(
            "HAdd.hAdd",
            vec![
                bv64_ty(),
                bv64_ty(),
                bv64_ty(),
                app(
                    "instHAdd",
                    vec![bv64_ty(), app("BitVec.instAdd", vec![nat(64)])],
                ),
                lhs,
                rhs,
            ],
        )
    };
    let nat_add = |lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app(
            "HAdd.hAdd",
            vec![
                c("Nat"),
                c("Nat"),
                c("Nat"),
                app("instHAdd", vec![c("Nat"), c("instAddNat")]),
                lhs,
                rhs,
            ],
        )
    };
    let nat_sub = |lhs: ExpectedExprSpec, rhs: ExpectedExprSpec| {
        app(
            "HSub.hSub",
            vec![
                c("Nat"),
                c("Nat"),
                c("Nat"),
                app("instHSub", vec![c("Nat"), c("instSubNat")]),
                lhs,
                rhs,
            ],
        )
    };
    let list_ty = |elem: ExpectedExprSpec| app("List", vec![elem]);
    let list_nil = |elem: ExpectedExprSpec| app("List.nil", vec![elem]);
    let list_cons = |elem: ExpectedExprSpec, hd: ExpectedExprSpec, tl: ExpectedExprSpec| {
        app("List.cons", vec![elem, hd, tl])
    };
    let ev_ty = || c("NobleAuthorityInterfaceSem.ProtectedEvent");
    let permit_ty = || c("NobleAuthorityInterfaceSem.AuthPermit");
    let write_ty = || c("NobleNvmeQueueReflectiveSem.ConcreteWrite");
    let init_field = |field: &str, init_bvar: u64| {
        app(
            &format!("X86_64MemSem.MemAbiInitState.{field}"),
            vec![bvar(init_bvar)],
        )
    };
    let init_mem0_at = |init_bvar: u64, addr: ExpectedExprSpec| {
        app(
            "X86_64MemSem.MemAbiInitState.mem0",
            vec![bvar(init_bvar), addr],
        )
    };
    let read_u64 = |mem: ExpectedExprSpec, addr: ExpectedExprSpec| {
        app("NobleMemSem.readU64", vec![mem, addr])
    };
    let ra_halted = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.halted",
            vec![bvar(st_bvar)],
        )
    };
    let ra_call_count = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.callCount",
            vec![bvar(st_bvar)],
        )
    };
    let ra_rax = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.regs",
            vec![bvar(st_bvar), c("X86_64RegAllocSem.Gpr.rax")],
        )
    };
    let ra_mem = |st_bvar: u64| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.mem",
            vec![bvar(st_bvar)],
        )
    };
    let ra_mem_at = |st_bvar: u64, addr: ExpectedExprSpec| {
        app(
            "X86_64RegAllocLinkedSem.RALinkedState.mem",
            vec![bvar(st_bvar), addr],
        )
    };
    let booted_word = |init_bvar: u64| {
        read_u64(
            init_field("mem0", init_bvar),
            bv64_add(bv64_add(init_field("rdi", init_bvar), bv64(2240)), bv64(0)),
        )
    };
    let eval_child = |child_const: &str,
                      arg0: ExpectedExprSpec,
                      arg1: ExpectedExprSpec,
                      arg2: ExpectedExprSpec,
                      arg3: ExpectedExprSpec,
                      mem: ExpectedExprSpec| {
        app(
            "Prod.fst",
            vec![
                bv64_ty(),
                c("NobleMemSem.Mem"),
                app(
                    "X86_64StoreWorldSem.evalStoreWorldProg",
                    vec![
                        c(child_const),
                        list_nil(c("X86_64CallLinkSem.LinkEntry")),
                        arg0,
                        arg1,
                        arg2,
                        arg3,
                        mem,
                    ],
                ),
            ],
        )
    };
    // Parametric ExecRALinkedWithEvents references let-bound `cfg`, `linkedBytes`, and `callees`
    // via De Bruijn indices (`linked_b = cfg_b + 2`, `callees_b = cfg_b + 3`).
    let exec_with_events = |cfg_b: u64,
                            init_b: u64,
                            writ_b: u64,
                            hav_b: u64,
                            steps_b: u64,
                            evs: ExpectedExprSpec,
                            s0_b: u64,
                            st_b: u64| {
        app(
            "NobleRegAllocTraceSem.ExecRALinkedWithEvents",
            vec![
                bvar(cfg_b),
                bvar(cfg_b + 2),
                bvar(cfg_b + 3),
                init_field("readable", init_b),
                bvar(writ_b),
                bvar(hav_b),
                bvar(steps_b),
                evs,
                bvar(s0_b),
                bvar(st_b),
            ],
        )
    };
    let nvme_unchanged = |st_b: u64, init_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "NobleComposedNvmeAuthE2E.nvmeStateRange",
                            vec![init_field("rdi", init_b + 1)],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    init_mem0_at(init_b + 2, bvar(1)),
                ),
            ),
        )
    };
    let nvme_matches_spec = |st_b: u64, init_b: u64, sub_op_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "NobleComposedNvmeAuthE2E.nvmeStateRange",
                            vec![init_field("rdi", init_b + 1)],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    app(
                        "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem",
                        vec![
                            init_field("mem0", init_b + 2),
                            bv64_add(init_field("rdi", init_b + 2), bv64(8192)),
                            init_field("rsi", init_b + 2),
                            bvar(sub_op_b + 2),
                            bvar(1),
                        ],
                    ),
                ),
            ),
        )
    };
    let io_out_matches_spec = |st_b: u64, init_b: u64, sub_op_b: u64| {
        forall_e(
            bv64_ty(),
            forall_e(
                app(
                    "NobleMemSem.inRange",
                    vec![
                        bvar(0),
                        app(
                            "Prod.mk",
                            vec![
                                bv64_ty(),
                                bv64_ty(),
                                bv64_add(init_field("rsi", init_b + 1), bv64(96)),
                                bv64(24),
                            ],
                        ),
                    ],
                ),
                eq_e(
                    c("UInt8"),
                    ra_mem_at(st_b + 2, bvar(1)),
                    app(
                        "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem",
                        vec![
                            init_field("mem0", init_b + 2),
                            bv64_add(init_field("rdi", init_b + 2), bv64(8192)),
                            init_field("rsi", init_b + 2),
                            bvar(sub_op_b + 2),
                            bvar(1),
                        ],
                    ),
                ),
            ),
        )
    };
    let denied_trace = |init_b: u64, cap_slot_b: u64, cap_gen_b: u64, req_r_b: u64| {
        list_cons(
            ev_ty(),
            app(
                "NobleAuthorityInterfaceSem.ProtectedEvent.invokeAuthority",
                vec![
                    c("NobleComposedNvmeAuthE2E.capAuthId"),
                    app(
                        "NobleComposedNvmeAuthE2E.mkNvmeAuthRequest",
                        vec![
                            init_field("rdi", init_b),
                            bvar(cap_slot_b),
                            bvar(cap_gen_b),
                            bvar(req_r_b),
                        ],
                    ),
                    app("Option.none", vec![permit_ty()]),
                ],
            ),
            list_nil(ev_ty()),
        )
    };
    let authorized_trace = |init_b: u64, cap_slot_b: u64, cap_gen_b: u64, req_r_b: u64| {
        let permit = app(
            "Option.some",
            vec![
                permit_ty(),
                app(
                    "NobleComposedNvmeAuthE2E.mkNvmeAuthPermit",
                    vec![
                        init_field("rdi", init_b),
                        bvar(cap_slot_b),
                        bvar(cap_gen_b),
                        bvar(req_r_b),
                    ],
                ),
            ],
        );
        list_cons(
            ev_ty(),
            app(
                "NobleAuthorityInterfaceSem.ProtectedEvent.invokeAuthority",
                vec![
                    c("NobleComposedNvmeAuthE2E.capAuthId"),
                    app(
                        "NobleComposedNvmeAuthE2E.mkNvmeAuthRequest",
                        vec![
                            init_field("rdi", init_b),
                            bvar(cap_slot_b),
                            bvar(cap_gen_b),
                            bvar(req_r_b),
                        ],
                    ),
                    permit.clone(),
                ],
            ),
            list_cons(
                ev_ty(),
                app(
                    "NobleAuthorityInterfaceSem.ProtectedEvent.commitProtectedSink",
                    vec![
                        c("NobleComposedNvmeAuthE2E.nvmeSinkId"),
                        bv64_add(init_field("rdi", init_b), bv64(8192)),
                        permit,
                    ],
                ),
                list_nil(ev_ty()),
            ),
        )
    };
    const ERR_EACCES_U64: u64 = 18_446_744_073_709_551_586; // -30i64 as u64 (0xffffffffffffffe2#64)
    const ERR_EINVAL_U64: u64 = 18_446_744_073_709_551_614; // -2i64 as u64 (0xfffffffffffffffe#64)

    // 11 exact leading forall binders (budget 1536).
    let leading_foralls = vec![
        ExpectedBinderSpec::ExactExpr(c("X86_64MemSem.MemAbiInitState")),
        ExpectedBinderSpec::ExactExpr(list_ty(c("NobleMemSem.MemRange"))),
        ExpectedBinderSpec::ExactExpr(c("Nat")),
        ExpectedBinderSpec::ExactExpr(c("NobleMemSem.Mem")),
        ExpectedBinderSpec::ExactExpr(c("X86_64RegAllocLinkedSem.RAHavoc")),
        ExpectedBinderSpec::ExactExpr(eq_e(bv64_ty(), init_field("rdx", 4), bv64(3))),
        ExpectedBinderSpec::ExactExpr(eq_e(
            c("Nat"),
            app(
                "HMod.hMod",
                vec![
                    c("Nat"),
                    c("Nat"),
                    c("Nat"),
                    app("instHMod", vec![c("Nat"), c("Nat.instMod")]),
                    app("BitVec.toNat", vec![nat(64), init_field("rsp0", 5)]),
                    nat(16),
                ],
            ),
            nat(8),
        )),
        ExpectedBinderSpec::ExactExpr(app(
            "LE.le",
            vec![
                c("Nat"),
                c("instLENat"),
                nat(COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64),
                bvar(4),
            ],
        )),
        ExpectedBinderSpec::ExactExpr(app(
            "X86_64CallLinkSem.StackMemDisjoint",
            vec![
                init_field("rsp0", 7),
                bvar(5),
                init_field("readable", 7),
                bvar(6),
            ],
        )),
        ExpectedBinderSpec::ExactExpr(app(
            "X86_64StoreWorldSem.SWEntryPreSat",
            vec![
                c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthEntryPre"),
                bvar(8),
                bvar(7),
            ],
        )),
        ExpectedBinderSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.RootWorldIoDisjoint",
            vec![init_field("rdi", 9), init_field("rsi", 9)],
        )),
    ];

    // 14 exact let-bindings (auditing `consumerCandNvmeHash`, `consumerCandNvmeProg` AST via
    // `DefApp`, `consumerCandNvmeBytesChunks`, `cand_child_stack`, and `consumerCandLinkedImageChunks`!).
    let expected_lets = vec![
        // Let[0] candCallee := mkCandNvmeCallee consumerCandNvmeHash consumerCandNvmeProg consumerCandNvmeBytesChunks ... (candNvmeStack_lt_2_20 consumerCandNvmeProg <cand_child_stack> _ _)
        ExpectedLetSpec::ExactExpr(app(
            "NobleNvmeQueueReflectiveSem.mkCandNvmeCallee",
            vec![
                ExpectedExprSpec::DefApp {
                    def_name: "consumerCandNvmeHash".to_string(),
                    args: Vec::new(),
                    expected_lams: 0,
                    expected_body: Box::new(ExpectedExprSpec::StrLit(
                        cand_nvme_import_id_hex.to_string(),
                    )),
                },
                ExpectedExprSpec::DefApp {
                    def_name: "consumerCandNvmeProg".to_string(),
                    args: Vec::new(),
                    expected_lams: 0,
                    expected_body: Box::new(build_store_world_prog_expr_spec(cand_nvme_prog)),
                },
                c("consumerCandNvmeBytesChunks"),
                ExpectedExprSpec::ProofOrInstanceWildcard,
                ExpectedExprSpec::ProofOrInstanceWildcard,
                ExpectedExprSpec::ProofOrInstanceWildcard,
                app(
                    "NobleNvmeQueueReflectiveSem.candNvmeStack_lt_2_20",
                    vec![
                        c("consumerCandNvmeProg"),
                        nat(cand_child_stack),
                        ExpectedExprSpec::ProofOrInstanceWildcard,
                        ExpectedExprSpec::ProofOrInstanceWildcard,
                    ],
                ),
            ],
        )),
        // Let[1] callees := mkParametricCallees candCallee
        ExpectedLetSpec::ExactExpr(app(
            "NobleNvmeQueueReflectiveSem.mkParametricCallees",
            vec![bvar(0)],
        )),
        // Let[2] linkedBytes := consumerCandLinkedImageChunks.flatten
        ExpectedLetSpec::ExactExpr(app(
            "List.flatten",
            vec![c("UInt8"), c("consumerCandLinkedImageChunks")],
        )),
        // Let[3] candNvmeBytes := consumerCandNvmeBytesChunks.flatten
        ExpectedLetSpec::ExactExpr(app(
            "List.flatten",
            vec![c("UInt8"), c("consumerCandNvmeBytesChunks")],
        )),
        // Let[4] cfg := realNvmeAuthCfg init.rdi
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.realNvmeAuthCfg",
            vec![init_field("rdi", 14)],
        )),
        // Let[5..8] subOp/opcode/capSlot/capGen
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 15),
            bv64_add(init_field("rsi", 15), bv64(24)),
        )),
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 16),
            bv64_add(init_field("rsi", 16), bv64(32)),
        )),
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 17),
            bv64_add(init_field("rsi", 17), bv64(0)),
        )),
        ExpectedLetSpec::ExactExpr(read_u64(
            init_field("mem0", 18),
            bv64_add(init_field("rsi", 18), bv64(8)),
        )),
        // Let[9] reqR := requiredNvmeRight subOp opcode
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.requiredNvmeRight",
            vec![bvar(3), bvar(2)],
        )),
        // Let[10] mPre := memPreCheckEvent3 init.mem0 init.rsi
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.memPreCheckEvent3",
            vec![init_field("mem0", 20), init_field("rsi", 20)],
        )),
        // Let[11] checkOk := (evalStoreWorldProg childProg_1 [] (rdi+0) rsi 2 0 mPre).1 == 0
        ExpectedLetSpec::ExactExpr(app(
            "BEq.beq",
            vec![
                bv64_ty(),
                app(
                    "instBEqOfDecidableEq",
                    vec![bv64_ty(), app("instDecidableEqBitVec", vec![nat(64)])],
                ),
                eval_child(
                    "NobleComposedNvmeAuthE2E.childProg_1",
                    bv64_add(init_field("rdi", 21), bv64(0)),
                    init_field("rsi", 21),
                    bv64(2),
                    bv64(0),
                    bvar(0),
                ),
                bv64(0),
            ],
        )),
        // Let[12] policy := nvmeAuthPolicy init.rdi capGen reqR checkOk
        ExpectedLetSpec::ExactExpr(app(
            "NobleComposedNvmeAuthE2E.nvmeAuthPolicy",
            vec![init_field("rdi", 22), bvar(3), bvar(2), bvar(0)],
        )),
        // Let[13] s0 := mkInitialRAState init stackLimit stackMem0
        ExpectedLetSpec::ExactExpr(app(
            "X86_64RegAllocLinkedSem.mkInitialRAState",
            vec![bvar(23), bvar(21), bvar(20)],
        )),
    ];

    // 18 exact right-nested And conjuncts (including DefApp audit of `consumerCandRootProg`,
    // dynamic `root_peak_stack <= 1536`, invalid `subOp != 1/2 -> -2`, and `nvmeV2IsNonMutating`
    // zero-write-log enforcement!).
    let conjuncts = vec![
        // Conj[0]: candNvmeBytes.length ≤ 4096
        ExpectedConjunctSpec::ExactExpr(app(
            "LE.le",
            vec![
                c("Nat"),
                c("instLENat"),
                app("List.length", vec![c("UInt8"), bvar(10)]),
                nat(COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES as u64),
            ],
        )),
        // Conj[1]: linkedBytes.length = 10368 + candNvmeBytes.length
        ExpectedConjunctSpec::ExactExpr(eq_e(
            c("Nat"),
            app("List.length", vec![c("UInt8"), bvar(11)]),
            nat_add(
                nat(COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64),
                app("List.length", vec![c("UInt8"), bvar(10)]),
            ),
        )),
        // Conj[2]: hasBytesAt linkedBytes 2966 (List.replicate (2976 - 2966) 0xcc)
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(2966),
                app(
                    "List.replicate",
                    vec![c("UInt8"), nat_sub(nat(2976), nat(2966)), u8lit(0xcc)],
                ),
            ],
        )),
        // Conj[3]: hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(2976),
                app(
                    "List.flatten",
                    vec![c("UInt8"), c("NobleComposedNvmeAuthE2E.childBytesChunks_0")],
                ),
            ],
        )),
        // Conj[4]: hasBytesAt linkedBytes 3545 (List.replicate 7 0xcc)
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(3545),
                app("List.replicate", vec![c("UInt8"), nat(7), u8lit(0xcc)]),
            ],
        )),
        // Conj[5]: hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(3552),
                app(
                    "List.flatten",
                    vec![c("UInt8"), c("NobleComposedNvmeAuthE2E.childBytesChunks_1")],
                ),
            ],
        )),
        // Conj[6]: hasBytesAt linkedBytes 6279 (List.replicate 9 0xcc)
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(6279),
                app("List.replicate", vec![c("UInt8"), nat(9), u8lit(0xcc)]),
            ],
        )),
        // Conj[7]: hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(6288),
                app(
                    "List.flatten",
                    vec![c("UInt8"), c("NobleComposedNvmeAuthE2E.childBytesChunks_2")],
                ),
            ],
        )),
        // Conj[8]: hasBytesAt linkedBytes 10360 (List.replicate 8 0xcc)
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![
                bvar(11),
                nat(10360),
                app("List.replicate", vec![c("UInt8"), nat(8), u8lit(0xcc)]),
            ],
        )),
        // Conj[9]: hasBytesAt linkedBytes 10368 candNvmeBytes
        ExpectedConjunctSpec::ExactExpr(app(
            "X86_64CallLinkSem.hasBytesAt",
            vec![bvar(11), nat(10368), bvar(10)],
        )),
        // Conj[10]: raStaticStackBound osStepRootNvmeAuthPlan consumerCandRootProg (callees.map toLinkEntry) = <root_peak_stack>
        ExpectedConjunctSpec::ExactExpr(eq_e(
            c("Nat"),
            app(
                "X86_64RegAllocLinkedSem.raStaticStackBound",
                vec![
                    c("NobleComposedNvmeAuthE2E.osStepRootNvmeAuthPlan"),
                    ExpectedExprSpec::DefApp {
                        def_name: "consumerCandRootProg".to_string(),
                        args: Vec::new(),
                        expected_lams: 0,
                        expected_body: Box::new(build_store_world_prog_expr_spec(cand_root_prog)),
                    },
                    app(
                        "List.map",
                        vec![
                            c("X86_64RegAllocLinkedSem.RALinkedCallee"),
                            c("X86_64CallLinkSem.LinkEntry"),
                            c("X86_64RegAllocLinkedSem.RALinkedCallee.toLinkEntry"),
                            bvar(12),
                        ],
                    ),
                ],
            ),
            nat(root_peak_stack),
        )),
        // Conj[11]: <root_peak_stack> ≤ 1536
        ExpectedConjunctSpec::ExactExpr(app(
            "LE.le",
            vec![
                c("Nat"),
                c("instLENat"),
                nat(root_peak_stack),
                nat(COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64),
            ],
        )),
        // Conj[12]: Universal logged trace authorization
        ExpectedConjunctSpec::ExactExpr(forall_e(
            c("Nat"),
            forall_e(
                list_ty(ev_ty()),
                forall_e(
                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                    forall_e(
                        exec_with_events(12, 27, 26, 23, 2, bvar(1), 3, 0),
                        and_e(
                            app(
                                "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                vec![bvar(5), bvar(2)],
                            ),
                            app(
                                "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                vec![bvar(2)],
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[13]: Unlogged ExecRALinked lifts to authorized logged trace
        ExpectedConjunctSpec::ExactExpr(forall_e(
            c("Nat"),
            forall_e(
                c("X86_64RegAllocLinkedSem.RALinkedState"),
                forall_e(
                    app(
                        "X86_64RegAllocLinkedSem.ExecRALinked",
                        vec![
                            bvar(13),
                            bvar(14),
                            init_field("readable", 26),
                            bvar(25),
                            bvar(22),
                            bvar(1),
                            bvar(2),
                            bvar(0),
                        ],
                    ),
                    exists_e(
                        list_ty(ev_ty()),
                        and_e(
                            exec_with_events(13, 28, 27, 24, 3, bvar(0), 4, 2),
                            and_e(
                                app(
                                    "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                    vec![bvar(5), bvar(0)],
                                ),
                                app(
                                    "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                    vec![bvar(0)],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[14]: Unbooted branch (booted = 0#64) -> -30, 0 calls, NVMe unchanged
        ExpectedConjunctSpec::ExactExpr(forall_e(
            eq_e(bv64_ty(), booted_word(24), bv64(0)),
            and_e(
                exists_e(
                    c("Nat"),
                    exists_e(
                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                        and_e(
                            exec_with_events(12, 27, 26, 23, 1, list_nil(ev_ty()), 3, 0),
                            and_e(
                                eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                and_e(
                                    eq_e(c("Nat"), ra_call_count(0), nat(0)),
                                    and_e(
                                        eq_e(bv64_ty(), ra_rax(0), bv64(ERR_EACCES_U64)),
                                        nvme_unchanged(0, 27),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                forall_e(
                    c("Nat"),
                    forall_e(
                        list_ty(ev_ty()),
                        forall_e(
                            c("X86_64RegAllocLinkedSem.RALinkedState"),
                            forall_e(
                                exec_with_events(13, 28, 27, 24, 2, bvar(1), 4, 0),
                                and_e(
                                    eq_e(list_ty(ev_ty()), bvar(2), list_nil(ev_ty())),
                                    and_e(
                                        eq_e(c("Nat"), ra_call_count(1), nat(0)),
                                        and_e(
                                            nvme_unchanged(1, 29),
                                            forall_e(
                                                eq_e(c("Bool"), ra_halted(1), c("Bool.true")),
                                                eq_e(bv64_ty(), ra_rax(2), bv64(ERR_EACCES_U64)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[15]: Booted invalid subOp (subOp ≠ 1#64 → subOp ≠ 2#64) -> -2, 0 calls, NVMe unchanged
        ExpectedConjunctSpec::ExactExpr(forall_e(
            ne_e(bv64_ty(), booted_word(24), bv64(0)),
            forall_e(
                ne_e(bv64_ty(), bvar(9), bv64(1)),
                forall_e(
                    ne_e(bv64_ty(), bvar(10), bv64(2)),
                    and_e(
                        exists_e(
                            c("Nat"),
                            exists_e(
                                c("X86_64RegAllocLinkedSem.RALinkedState"),
                                and_e(
                                    exec_with_events(14, 29, 28, 25, 1, list_nil(ev_ty()), 5, 0),
                                    and_e(
                                        eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                        and_e(
                                            eq_e(c("Nat"), ra_call_count(0), nat(0)),
                                            and_e(
                                                eq_e(bv64_ty(), ra_rax(0), bv64(ERR_EINVAL_U64)),
                                                nvme_unchanged(0, 29),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        forall_e(
                            c("Nat"),
                            forall_e(
                                list_ty(ev_ty()),
                                forall_e(
                                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                                    forall_e(
                                        exec_with_events(15, 30, 29, 26, 2, bvar(1), 6, 0),
                                        and_e(
                                            eq_e(list_ty(ev_ty()), bvar(2), list_nil(ev_ty())),
                                            and_e(
                                                eq_e(c("Nat"), ra_call_count(1), nat(0)),
                                                and_e(
                                                    nvme_unchanged(1, 31),
                                                    forall_e(
                                                        eq_e(
                                                            c("Bool"),
                                                            ra_halted(1),
                                                            c("Bool.true"),
                                                        ),
                                                        eq_e(
                                                            bv64_ty(),
                                                            ra_rax(2),
                                                            bv64(ERR_EINVAL_U64),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[16]: Denied branch (booted ≠ 0, subOp ∈ {1,2}, ¬Event3CapAuthorized)
        ExpectedConjunctSpec::ExactExpr(forall_e(
            ne_e(bv64_ty(), booted_word(24), bv64(0)),
            forall_e(
                or_e(
                    eq_e(bv64_ty(), bvar(9), bv64(1)),
                    eq_e(bv64_ty(), bvar(9), bv64(2)),
                ),
                forall_e(
                    not_e(app(
                        "NobleComposedNvmeAuthE2E.Event3CapAuthorized",
                        vec![
                            init_field("mem0", 26),
                            init_field("rdi", 26),
                            init_field("rsi", 26),
                        ],
                    )),
                    and_e(
                        eq_e(
                            bv64_ty(),
                            eval_child(
                                "NobleComposedNvmeAuthE2E.childProg_1",
                                bv64_add(init_field("rdi", 27), bv64(0)),
                                init_field("rsi", 27),
                                bv64(2),
                                bv64(0),
                                bvar(6),
                            ),
                            bv64(ERR_EACCES_U64),
                        ),
                        and_e(
                            exists_e(
                                c("Nat"),
                                exists_e(
                                    c("X86_64RegAllocLinkedSem.RALinkedState"),
                                    and_e(
                                        exec_with_events(
                                            14,
                                            29,
                                            28,
                                            25,
                                            1,
                                            denied_trace(29, 11, 10, 9),
                                            5,
                                            0,
                                        ),
                                        and_e(
                                            eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                            and_e(
                                                eq_e(c("Nat"), ra_call_count(0), nat(1)),
                                                and_e(
                                                    eq_e(
                                                        bv64_ty(),
                                                        ra_rax(0),
                                                        bv64(ERR_EACCES_U64),
                                                    ),
                                                    nvme_unchanged(0, 29),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            forall_e(
                                c("Nat"),
                                forall_e(
                                    list_ty(ev_ty()),
                                    forall_e(
                                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                                        forall_e(
                                            exec_with_events(15, 30, 29, 26, 2, bvar(1), 6, 0),
                                            and_e(
                                                eq_e(
                                                    c("Nat"),
                                                    app(
                                                        "List.countP",
                                                        vec![
                                                            ev_ty(),
                                                            c("NobleComposedNvmeAuthE2E.isNvmeSinkEvent"),
                                                            bvar(2),
                                                        ],
                                                    ),
                                                    nat(0),
                                                ),
                                                and_e(
                                                    nvme_unchanged(1, 31),
                                                    forall_e(
                                                        eq_e(
                                                            c("Bool"),
                                                            ra_halted(1),
                                                            c("Bool.true"),
                                                        ),
                                                        and_e(
                                                            eq_e(
                                                                list_ty(ev_ty()),
                                                                bvar(3),
                                                                denied_trace(32, 14, 13, 12),
                                                            ),
                                                            and_e(
                                                                eq_e(
                                                                    c("Nat"),
                                                                    ra_call_count(2),
                                                                    nat(1),
                                                                ),
                                                                eq_e(
                                                                    bv64_ty(),
                                                                    ra_rax(2),
                                                                    bv64(ERR_EACCES_U64),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
        // Conj[17]: Authorized branch (booted ≠ 0, subOp ∈ {1,2}, Event3CapAuthorized — UNCONDITIONAL across all 64-bit cq_phase)
        ExpectedConjunctSpec::ExactExpr(forall_e(
            ne_e(bv64_ty(), booted_word(24), bv64(0)),
            forall_e(
                or_e(
                    eq_e(bv64_ty(), bvar(9), bv64(1)),
                    eq_e(bv64_ty(), bvar(9), bv64(2)),
                ),
                forall_e(
                    app(
                        "NobleComposedNvmeAuthE2E.Event3CapAuthorized",
                        vec![
                            init_field("mem0", 26),
                            init_field("rdi", 26),
                            init_field("rsi", 26),
                        ],
                    ),
                    and_e(
                        eq_e(
                            bv64_ty(),
                            eval_child(
                                "NobleComposedNvmeAuthE2E.childProg_1",
                                bv64_add(init_field("rdi", 27), bv64(0)),
                                init_field("rsi", 27),
                                bv64(2),
                                bv64(0),
                                bvar(6),
                            ),
                            bv64(0),
                        ),
                        and_e(
                            // Zero-write-log enforcement on non-mutating inputs (`nvmeV2IsNonMutating`)!
                            forall_e(
                                app(
                                    "NobleNvmeQueueReflectiveSem.nvmeV2IsNonMutating",
                                    vec![
                                        init_field("mem0", 27),
                                        bv64_add(init_field("rdi", 27), bv64(8192)),
                                        init_field("rsi", 27),
                                        bvar(11),
                                    ],
                                ),
                                eq_e(
                                    list_ty(write_ty()),
                                    app(
                                        "Prod.snd",
                                        vec![
                                            c("NobleMemSem.Mem"),
                                            list_ty(write_ty()),
                                            app(
                                                "Prod.snd",
                                                vec![
                                                    bv64_ty(),
                                                    app(
                                                        "Prod",
                                                        vec![
                                                            c("NobleMemSem.Mem"),
                                                            list_ty(write_ty()),
                                                        ],
                                                    ),
                                                    app(
                                                        "NobleNvmeQueueReflectiveSem.evalStoreWorldProgWithLog",
                                                        vec![
                                                            c("consumerCandNvmeProg"),
                                                            list_nil(c("X86_64CallLinkSem.LinkEntry")),
                                                            bv64_add(
                                                                init_field("rdi", 28),
                                                                bv64(8192),
                                                            ),
                                                            init_field("rsi", 28),
                                                            bvar(12),
                                                            bv64(0),
                                                            bvar(7),
                                                        ],
                                                    ),
                                                ],
                                            ),
                                        ],
                                    ),
                                    list_nil(write_ty()),
                                ),
                            ),
                            and_e(
                                exists_e(
                                    c("Nat"),
                                    exists_e(
                                        c("X86_64RegAllocLinkedSem.RALinkedState"),
                                        and_e(
                                            exec_with_events(
                                                14,
                                                29,
                                                28,
                                                25,
                                                1,
                                                authorized_trace(29, 11, 10, 9),
                                                5,
                                                0,
                                            ),
                                            and_e(
                                                eq_e(c("Bool"), ra_halted(0), c("Bool.true")),
                                                and_e(
                                                    eq_e(c("Nat"), ra_call_count(0), nat(2)),
                                                    and_e(
                                                        eq_e(
                                                            bv64_ty(),
                                                            ra_rax(0),
                                                            eval_child(
                                                                "consumerCandNvmeProg",
                                                                bv64_add(
                                                                    init_field("rdi", 29),
                                                                    bv64(8192),
                                                                ),
                                                                init_field("rsi", 29),
                                                                bvar(13),
                                                                bv64(0),
                                                                bvar(8),
                                                            ),
                                                        ),
                                                        and_e(
                                                            eq_e(
                                                                bv64_ty(),
                                                                ra_rax(0),
                                                                app(
                                                                    "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet",
                                                                    vec![
                                                                        init_field("mem0", 29),
                                                                        bv64_add(
                                                                            init_field(
                                                                                "rdi", 29,
                                                                            ),
                                                                            bv64(8192),
                                                                        ),
                                                                        init_field("rsi", 29),
                                                                        bvar(13),
                                                                    ],
                                                                ),
                                                            ),
                                                            and_e(
                                                                nvme_matches_spec(0, 29, 13),
                                                                and_e(
                                                                    io_out_matches_spec(
                                                                        0, 29, 13,
                                                                    ),
                                                                    and_e(
                                                                        eq_e(
                                                                            bv64_ty(),
                                                                            read_u64(
                                                                                ra_mem(0),
                                                                                bv64_add(
                                                                                    init_field(
                                                                                        "rsi",
                                                                                        29,
                                                                                    ),
                                                                                    bv64(120),
                                                                                ),
                                                                            ),
                                                                            ra_rax(0),
                                                                        ),
                                                                        and_e(
                                                                            app(
                                                                                "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                                                                vec![
                                                                                    app(
                                                                                        "NobleComposedNvmeAuthE2E.nvmeAuthPolicy",
                                                                                        vec![
                                                                                            init_field("rdi", 29),
                                                                                            bvar(10),
                                                                                            bvar(9),
                                                                                            c("Bool.true"),
                                                                                        ],
                                                                                    ),
                                                                                    authorized_trace(
                                                                                        29, 11,
                                                                                        10, 9,
                                                                                    ),
                                                                                ],
                                                                            ),
                                                                            app(
                                                                                "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                                                                vec![
                                                                                    authorized_trace(
                                                                                        29, 11,
                                                                                        10, 9,
                                                                                    ),
                                                                                ],
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                forall_e(
                                    c("Nat"),
                                    forall_e(
                                        list_ty(ev_ty()),
                                        forall_e(
                                            c("X86_64RegAllocLinkedSem.RALinkedState"),
                                            forall_e(
                                                exec_with_events(
                                                    15,
                                                    30,
                                                    29,
                                                    26,
                                                    2,
                                                    bvar(1),
                                                    6,
                                                    0,
                                                ),
                                                forall_e(
                                                    eq_e(
                                                        c("Bool"),
                                                        ra_halted(1),
                                                        c("Bool.true"),
                                                    ),
                                                    and_e(
                                                        eq_e(
                                                            list_ty(ev_ty()),
                                                            bvar(3),
                                                            authorized_trace(32, 14, 13, 12),
                                                        ),
                                                        and_e(
                                                            eq_e(
                                                                c("Nat"),
                                                                ra_call_count(2),
                                                                nat(2),
                                                            ),
                                                            and_e(
                                                                eq_e(
                                                                    bv64_ty(),
                                                                    ra_rax(2),
                                                                    eval_child(
                                                                        "consumerCandNvmeProg",
                                                                        bv64_add(
                                                                            init_field(
                                                                                "rdi", 32,
                                                                            ),
                                                                            bv64(8192),
                                                                        ),
                                                                        init_field("rsi", 32),
                                                                        bvar(16),
                                                                        bv64(0),
                                                                        bvar(11),
                                                                    ),
                                                                ),
                                                                and_e(
                                                                    eq_e(
                                                                        bv64_ty(),
                                                                        ra_rax(2),
                                                                        app(
                                                                            "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet",
                                                                            vec![
                                                                                init_field(
                                                                                    "mem0", 32,
                                                                                ),
                                                                                bv64_add(
                                                                                    init_field(
                                                                                        "rdi",
                                                                                        32,
                                                                                    ),
                                                                                    bv64(8192),
                                                                                ),
                                                                                init_field(
                                                                                    "rsi", 32,
                                                                                ),
                                                                                bvar(16),
                                                                            ],
                                                                        ),
                                                                    ),
                                                                    and_e(
                                                                        nvme_matches_spec(
                                                                            2, 32, 16,
                                                                        ),
                                                                        and_e(
                                                                            io_out_matches_spec(
                                                                                2, 32, 16,
                                                                            ),
                                                                            and_e(
                                                                                eq_e(
                                                                                    bv64_ty(),
                                                                                    read_u64(
                                                                                        ra_mem(
                                                                                            2,
                                                                                        ),
                                                                                        bv64_add(
                                                                                            init_field("rsi", 32),
                                                                                            bv64(120),
                                                                                        ),
                                                                                    ),
                                                                                    ra_rax(2),
                                                                                ),
                                                                                and_e(
                                                                                    app(
                                                                                        "NobleAuthorityInterfaceSem.EventTraceAuthorized",
                                                                                        vec![
                                                                                            app(
                                                                                                "NobleComposedNvmeAuthE2E.nvmeAuthPolicy",
                                                                                                vec![
                                                                                                    init_field("rdi", 32),
                                                                                                    bvar(13),
                                                                                                    bvar(12),
                                                                                                    c("Bool.true"),
                                                                                                ],
                                                                                            ),
                                                                                            bvar(3),
                                                                                        ],
                                                                                    ),
                                                                                    app(
                                                                                        "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck",
                                                                                        vec![
                                                                                            bvar(3),
                                                                                        ],
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )),
    ];

    ExpectedTheoremSpec::StructuredProp {
        name: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
        expected_leading_foralls: leading_foralls,
        expected_lets,
        expected_inner_foralls: 0,
        expected_exists_count: 0,
        expected_body_head: None,
        expected_conjuncts: conjuncts,
        required_consts_anywhere: vec![
            "NobleNvmeQueueReflectiveSem.mkCandNvmeCallee".to_string(),
            "NobleNvmeQueueReflectiveSem.mkParametricCallees".to_string(),
            "NobleNvmeQueueReflectiveSem.nvmeV2IsNonMutating".to_string(),
            "NobleNvmeQueueReflectiveSem.evalStoreWorldProgWithLog".to_string(),
            "consumerCandNvmeHash".to_string(),
            "consumerCandNvmeProg".to_string(),
            "consumerCandRootProg".to_string(),
            "consumerCandNvmeBytesChunks".to_string(),
            "consumerCandLinkedImageChunks".to_string(),
            "NobleComposedNvmeAuthE2E.childProg_1".to_string(),
            "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecRet".to_string(),
            "NobleComposedNvmeAuthE2E.nvmeV2FrozenSpecMem".to_string(),
            "X86_64RegAllocLinkedSem.raStaticStackBound".to_string(),
            "X86_64RegAllocLinkedSem.ExecRALinked".to_string(),
            "NobleRegAllocTraceSem.ExecRALinkedWithEvents".to_string(),
            "NobleAuthorityInterfaceSem.EventTraceAuthorized".to_string(),
            "NobleComposedNvmeAuthE2E.SinkPrecededByMatchingCheck".to_string(),
        ],
    }
}

fn build_leaf_soundness_theorem_spec(leaf: LeafKernel) -> ExpectedTheoremSpec {
    let thm = leaf.lean_theorem_ident().to_string();
    let bytes_ident = leaf.lean_bytes_ident().to_string();
    match leaf {
        LeafKernel::Fnv1aHashU8 => ExpectedTheoremSpec::ExactConstApp {
            name: thm,
            head_const: "X86_64Fnv1aSem.memAbiRefinesFnv1a".to_string(),
            arg_consts: vec![
                bytes_ident,
                "X86_64Fnv1aSem.fnv1aNobleProg".to_string(),
                "X86_64Fnv1aSem.fnv1aLinearFuel".to_string(),
            ],
        },
        LeafKernel::RespIndexLfAvx512 => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: vec![
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64MemSem.MemAbiInitState".to_string(),
                    required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec!["X86_64Avx2Sem.YmmReg".to_string()],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec!["X86_64Avx2Sem.KReg".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64RespIndexSem.respIndexPrecond".to_string(),
                    required_consts: vec!["X86_64RespIndexSem.respIndexPrecond".to_string()],
                },
            ],
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64RespIndexSem.execRespIndexAbi".to_string(),
                "X86_64RespIndexSem.specIndexByte".to_string(),
            ],
        },
        LeafKernel::BytesEqAvx512 => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: vec![
                ExpectedBinderSpec::AppHead {
                    head_const: "NobleMemSem.MemProgram".to_string(),
                    required_consts: vec!["NobleMemSem.MemProgram".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["X86_64MemEqSem.extractBytesEqProg".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Nat".to_string(),
                    required_consts: vec!["Nat".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "LT.lt".to_string(),
                    required_consts: vec!["LT.lt".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "List".to_string(),
                    required_consts: vec!["NobleMemSem.MemRange".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Nat".to_string(),
                    required_consts: vec!["Nat".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "LE.le".to_string(),
                    required_consts: vec!["X86_64MemEqSem.bytesEqLinearFuel".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64Avx2Sem.Avx2AbiInitState".to_string(),
                    required_consts: vec!["X86_64Avx2Sem.Avx2AbiInitState".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["Eq".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["Eq".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["Eq".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["NobleMemSem.noWrapB".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec!["NobleMemSem.noWrapB".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Membership.mem".to_string(),
                    required_consts: vec!["Membership.mem".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Membership.mem".to_string(),
                    required_consts: vec!["Membership.mem".to_string()],
                },
            ],
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64MemEqSem.execMemEqAbi".to_string(),
                "X86_64MemEqSem.specBytesEq".to_string(),
            ],
        },
        LeafKernel::Rfc1071CksumU8 => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: vec![
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64MemSem.MemAbiInitState".to_string(),
                    required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "BitVec".to_string(),
                    required_consts: vec!["BitVec".to_string()],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64CksumSem.rfc1071Precond".to_string(),
                    required_consts: vec!["X86_64CksumSem.rfc1071Precond".to_string()],
                },
            ],
            expected_lets: Vec::new(),
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64CksumSem.execCksumAbi".to_string(),
                "X86_64CksumSem.rfc1071NobleProg".to_string(),
                "NobleMemSem.memFramePreserved".to_string(),
            ],
        },
        LeafKernel::VirtioRxConsumeValidate => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: virtio_four_binders("X86_64VirtioDmaSem.virtioConsumePrecond"),
            expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![]); 13],
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64VirtioDmaSem.execVirtioDmaAbi".to_string(),
                "X86_64VirtioDmaSem.zeroDoubleFetch".to_string(),
                "X86_64VirtioDmaSem.dmaAcquireOrdered".to_string(),
                "NobleMemSem.memFramePreserved".to_string(),
            ],
        },
        LeafKernel::VirtioRxRecycleAvail => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: virtio_four_binders("X86_64VirtioDmaSem.virtioRecyclePrecond"),
            expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![]); 11],
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64VirtioDmaSem.execVirtioDmaAbi".to_string(),
                "NobleMemSem.memFramePreserved".to_string(),
            ],
        },
        LeafKernel::VirtioTxReclaimUsed => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: virtio_four_binders(
                "X86_64VirtioTxSem.virtioTxReclaimPrecond",
            ),
            expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![]); 11],
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64VirtioDmaSem.execVirtioDmaAbi".to_string(),
                "X86_64VirtioDmaSem.zeroDoubleFetch".to_string(),
                "X86_64VirtioDmaSem.dmaAcquireOrdered".to_string(),
                "NobleMemSem.memFramePreserved".to_string(),
            ],
        },
        LeafKernel::VirtioTxSubmitAvail => ExpectedTheoremSpec::StructuredProp {
            name: thm,
            expected_leading_foralls: virtio_four_binders(
                "X86_64VirtioTxSem.virtioTxSubmitPrecond",
            ),
            expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![]); 11],
            expected_inner_foralls: 0,
            expected_exists_count: 1,
            expected_body_head: None,
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: vec![
                bytes_ident,
                "X86_64VirtioDmaSem.execVirtioDmaAbi".to_string(),
                "NobleMemSem.memFramePreserved".to_string(),
            ],
        },
    }
}

fn virtio_four_binders(precond_const: &str) -> Vec<ExpectedBinderSpec> {
    vec![
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64MemSem.MemAbiInitState".to_string(),
            required_consts: vec!["X86_64MemSem.MemAbiInitState".to_string()],
        },
        ExpectedBinderSpec::Arrow {
            required_consts: vec!["Nat".to_string(), "BitVec".to_string(), "UInt8".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: "X86_64VirtioDmaSem.SingleCorePollModeHyp".to_string(),
            required_consts: vec!["X86_64VirtioDmaSem.SingleCorePollModeHyp".to_string()],
        },
        ExpectedBinderSpec::AppHead {
            head_const: precond_const.to_string(),
            required_consts: vec![precond_const.to_string()],
        },
    ]
}

/// Private-constructor proof witness that ALL release custody + dual-kernel + theorem-signature
/// + pure-axiom gates passed inside `ReleaseChecker::certify`.
///
/// - NO `Deserialize`
/// - NO `Default`
/// - NO public constructor (minted SOLELY by `ReleaseChecker::certify`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    semantics_blake3: String,
    stmt_blake3: String,
    lean_module: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    nanoda_declarations_checked: usize,
    con_ron_sha256: String,
    con_ron_passed: bool,
    con_ron_ms: u64,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    export_blake3: [u8; 32],
    export_format_version: String,
    exported_bytes: usize,
    lean_ms: u64,
    leanexport_ms: u64,
    nanoda_ms: u64,
    leanchecker_paranoid_ms: u64,
    axioms: Vec<String>,
    verified_theorems: Vec<String>,
    certified_max_stack_bytes: Option<u64>,
    base_olean_pins: BTreeMap<String, String>,
    compiled_module_olean: VerifiedOleanBytes,
    trust_model: &'static str,
}

impl ReleaseEvidence {
    pub fn subject(&self) -> &Subject {
        &self.subject
    }

    pub fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub fn claim_id(&self) -> &[u8; 32] {
        &self.claim_id
    }

    pub fn source_closure_blake3(&self) -> &[u8; 32] {
        &self.source_closure_blake3
    }

    pub fn base_closure_blake3(&self) -> &[u8; 32] {
        &self.base_closure_blake3
    }

    pub fn semantics_blake3(&self) -> &str {
        &self.semantics_blake3
    }

    pub fn stmt_blake3(&self) -> &str {
        &self.stmt_blake3
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_binary_sha256(&self) -> &str {
        &self.lean_binary_sha256
    }

    pub fn libleanshared_sha256(&self) -> &str {
        &self.libleanshared_sha256
    }

    pub fn leanexport_sha256(&self) -> &str {
        &self.leanexport_sha256
    }

    pub fn nanoda_sha256(&self) -> &str {
        &self.nanoda_sha256
    }

    pub fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }

    pub fn nanoda_declarations_checked(&self) -> usize {
        self.nanoda_declarations_checked
    }

    pub fn con_ron_sha256(&self) -> &str {
        &self.con_ron_sha256
    }

    pub fn con_ron_passed(&self) -> bool {
        self.con_ron_passed
    }

    pub fn con_ron_ms(&self) -> u64 {
        self.con_ron_ms
    }

    pub fn con_ron_declarations_checked(&self) -> usize {
        self.con_ron_declarations_checked
    }

    pub fn leanchecker_paranoid_sha256(&self) -> &str {
        &self.leanchecker_paranoid_sha256
    }

    pub fn export_blake3(&self) -> &[u8; 32] {
        &self.export_blake3
    }

    pub fn export_blake3_hex(&self) -> String {
        blake3::Hash::from_bytes(self.export_blake3)
            .to_hex()
            .to_string()
    }

    pub fn export_format_version(&self) -> &str {
        &self.export_format_version
    }

    pub fn exported_bytes(&self) -> usize {
        self.exported_bytes
    }

    pub fn lean_ms(&self) -> u64 {
        self.lean_ms
    }

    pub fn leanexport_ms(&self) -> u64 {
        self.leanexport_ms
    }

    pub fn nanoda_ms(&self) -> u64 {
        self.nanoda_ms
    }

    pub fn leanchecker_paranoid_ms(&self) -> u64 {
        self.leanchecker_paranoid_ms
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }

    pub fn verified_theorems(&self) -> &[String] {
        &self.verified_theorems
    }

    /// Exact list of theorem declaration names checked in `ExportDag` + `nanoda_bin` +
    /// `leanchecker-paranoid --fresh`.
    pub fn verified_theorem_names(&self) -> &[String] {
        &self.verified_theorems
    }

    /// Structurally verified static stack bound (`Some(bytes)`) directly bound in `BoundObligation`
    /// and checked against `ExportDag` theorem signatures (e.g., `StoreWorld`, `Linked`,
    /// `StoreWorldConnectedNvme`, `ComposedNvmeAuthE2E`, `StoreWorldRegallocLinked`), or `None`
    /// for obligations that do not check a numeric stack-bound literal in `ExportDag`.
    pub fn certified_max_stack_bytes(&self) -> Option<u64> {
        self.certified_max_stack_bytes
    }

    /// Return the checked connected source-to-bytes composition theorem name ONLY when this
    /// `ReleaseEvidence` certified a connected E2E obligation AND that exact theorem name is
    /// present in `verified_theorem_names()`.
    ///
    /// Generic byte-refinement subjects (`Leaf`, `Linked`, `StoreWorld`, `StoreWorldRegalloc`)
    /// ALWAYS return `None` — preventing generic byte-refinement evidence from minting connected
    /// release authority.
    pub fn connected_composition_theorem(&self) -> Option<&str> {
        match &self.subject {
            Subject::StoreWorldConnectedNvme {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem,
            }
            | Subject::GpuConnectedE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem,
            }
            | Subject::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem,
                callee_count: _,
            }
            | Subject::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem,
                callee_count: _,
            } => self
                .verified_theorems
                .iter()
                .find(|t| t.as_str() == connected_theorem.as_str())
                .map(String::as_str),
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
            | Subject::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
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
            } => None,
        }
    }

    /// Evidence-derived source observation model (NEVER copied from caller profile requirements).
    pub const fn source_observation_model(&self) -> Option<&'static str> {
        match &self.subject {
            Subject::StoreWorldConnectedNvme {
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
            | Subject::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            }
            | Subject::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            }
            | Subject::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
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
            } => Some("noble-storeworld-ssa"),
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
            } => Some("noble-scalar-ssa"),
            Subject::TransitionSpec {
                spec_name: _,
                spec_blake3: _,
                stmt_blake3: _,
            } => None,
        }
    }

    /// Evidence-derived target observation model (NEVER copied from caller profile requirements).
    pub const fn target_observation_model(&self) -> Option<&'static str> {
        match &self.subject {
            Subject::StoreWorldConnectedNvme {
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
            | Subject::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            }
            | Subject::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            } => Some("x86_64-sysv-pvh"),
            Subject::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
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
            | Subject::Leaf {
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
            } => Some("x86_64-sysv-abi"),
            Subject::TransitionSpec {
                spec_name: _,
                spec_blake3: _,
                stmt_blake3: _,
            } => None,
        }
    }

    /// Evidence-derived disclosed residual assumptions for connected E2E obligations.
    pub const fn derived_assumptions(&self) -> Option<&'static [&'static str]> {
        match &self.subject {
            Subject::StoreWorldConnectedNvme {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            } => Some(&CONNECTED_NVME_E2E_ASSUMPTIONS),
            Subject::GpuConnectedE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
            } => Some(&CONNECTED_GPU_E2E_ASSUMPTIONS),
            Subject::ComposedNvmeAuthE2E {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                connected_theorem: _,
                callee_count: _,
            } => Some(&COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS),
            Subject::ComposedNvmeAuthParametric {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
                cand_nvme_ssa_blake3: _,
                cand_nvme_import_id: _,
                cand_nvme_bytes_blake3: _,
                cand_nvme_stack_bytes: _,
                root_peak_stack_bytes: _,
                connected_theorem: _,
                callee_count: _,
            } => Some(&COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS),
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
            | Subject::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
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
            } => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn for_unit_test_with_subject(
        subject: Subject,
        verified_theorems: Vec<String>,
    ) -> Self {
        Self::for_unit_test_with_subject_closure_and_stack(
            subject,
            verified_theorems,
            [0x5Au8; 32],
            None,
        )
    }

    #[cfg(test)]
    pub(crate) fn for_unit_test_with_subject_closure_and_stack(
        subject: Subject,
        verified_theorems: Vec<String>,
        source_closure_blake3: [u8; 32],
        certified_max_stack_bytes: Option<u64>,
    ) -> Self {
        let tc = PinnedToolchain::pinned_for_test();
        let artifact_blake3 = subject.artifact_blake3();
        let claim_id = subject.claim_id(&source_closure_blake3);
        let dummy_olean = vec![0u8; 16];
        let dummy_olean_b3 = blake3::hash(&dummy_olean).to_hex().to_string();
        Self {
            subject,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3: [0x6Bu8; 32],
            semantics_blake3: "aa".repeat(32),
            stmt_blake3: "bb".repeat(32),
            lean_module: "UnitTestReleaseModule".to_string(),
            lean_binary_sha256: tc.lean_binary_sha256().to_string(),
            libleanshared_sha256: tc.libleanshared_sha256().to_string(),
            leanexport_sha256: tc.leanexport_sha256().to_string(),
            nanoda_sha256: tc.nanoda_sha256().to_string(),
            nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            nanoda_declarations_checked: 42,
            con_ron_sha256: tc.con_ron_sha256().to_string(),
            con_ron_passed: true,
            con_ron_ms: 5,
            con_ron_declarations_checked: 37,
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().to_string(),
            export_blake3: [0x7Cu8; 32],
            export_format_version: "3.1.0".to_string(),
            exported_bytes: 1024,
            lean_ms: 10,
            leanexport_ms: 5,
            nanoda_ms: 5,
            leanchecker_paranoid_ms: 5,
            axioms: vec!["propext".to_string()],
            verified_theorems,
            certified_max_stack_bytes,
            base_olean_pins: BTreeMap::new(),
            compiled_module_olean: VerifiedOleanBytes::from_authenticated_bytes(
                dummy_olean,
                &dummy_olean_b3,
                "E_TEST_OLEAN",
                "unit test olean",
            )
            .expect("authenticated dummy olean"),
            trust_model: RELEASE_TRUST_MODEL,
        }
    }

    pub fn base_olean_pins(&self) -> &BTreeMap<String, String> {
        &self.base_olean_pins
    }

    pub fn compiled_module_olean(&self) -> &VerifiedOleanBytes {
        &self.compiled_module_olean
    }

    pub const fn trust_model(&self) -> &'static str {
        self.trust_model
    }
}

/// Distinct diagnostic outcome for unpinned / dev / single-kernel runs.
///
/// Structurally unconvertible into `ReleaseEvidence` or `ReleaseReceipt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DevDiagnostic {
    pub trust_model: String,
    pub reason: String,
    pub subject_kind: &'static str,
    pub lean_binary_sha256: String,
}

impl DevDiagnostic {
    pub fn new(
        trust_model: impl Into<String>,
        reason: impl Into<String>,
        subject_kind: &'static str,
        lean_binary_sha256: impl Into<String>,
    ) -> Self {
        Self {
            trust_model: trust_model.into(),
            reason: reason.into(),
            subject_kind,
            lean_binary_sha256: lean_binary_sha256.into(),
        }
    }
}

/// Ephemeral private sandbox owned exclusively by `ReleaseChecker::certify`.
struct CheckerSandbox {
    root: PathBuf,
    src_snapshot: PathBuf,
    base_build_work: PathBuf,
    staged_base: PathBuf,
    runner_work: PathBuf,
}

impl CheckerSandbox {
    fn create(tag: &str) -> Result<Self, ReleaseDenial> {
        let pid = std::process::id();
        let seq = CHECKER_SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("noble_pcc_release_checker_{tag}_{pid}_{seq}"));
        let mut b = fs::DirBuilder::new();
        b.recursive(false);
        #[cfg(unix)]
        b.mode(0o700);
        b.create(&root).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed creating checker sandbox `{}`: {e}", root.display()),
            )
        })?;
        Ok(Self {
            src_snapshot: root.join("src_snapshot"),
            base_build_work: root.join("base_build"),
            staged_base: root.join("staged_base"),
            runner_work: root.join("runner"),
            root,
        })
    }
}

fn restore_writable_recursive(dir: &Path) {
    #[cfg(unix)]
    {
        let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    restore_writable_recursive(&p);
                } else {
                    let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o600));
                }
            }
        }
    }
    #[cfg(not(unix))]
    let _ = dir;
}

impl Drop for CheckerSandbox {
    fn drop(&mut self) {
        restore_writable_recursive(&self.root);
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Single release-verification authority (`ReleaseChecker`).
///
/// Holds a cryptographically pinned `PinnedToolchain` and certifies a single `BoundObligation<'_>`
/// privately end-to-end with ZERO detached subject/module pairing and ZERO external side effects.
#[derive(Clone, Debug)]
pub struct ReleaseChecker {
    toolchain: PinnedToolchain,
    timeout_ms: u64,
    warm_cache_dir: Option<PathBuf>,
}

impl ReleaseChecker {
    pub fn new(
        toolchain: PinnedToolchain,
        timeout_ms: u64,
        warm_cache_dir: Option<PathBuf>,
    ) -> Self {
        Self {
            toolchain,
            timeout_ms,
            warm_cache_dir,
        }
    }

    /// Single-input release certification authority.
    ///
    /// Executes sealed custody -> private Lean 4.35 -> `#print axioms` -> `leanexport` ->
    /// theorem-type & artifact-bytes AST verification -> `nanoda_bin` (8 MiB) ->
    /// `leanchecker-paranoid --fresh` -> `ReleaseEvidence`.
    pub(crate) fn certify(
        &self,
        input: BoundObligation<'_>,
    ) -> Result<ReleaseEvidence, ReleaseDenial> {
        self.certify_with_superset(input, None)
    }

    fn certify_with_superset(
        &self,
        input: BoundObligation<'_>,
        precompiled_superset: Option<&AdmittedBaseClosure>,
    ) -> Result<ReleaseEvidence, ReleaseDenial> {
        let BoundObligation {
            approved_closure,
            proof_dir,
            subject,
            mod_name,
            lean_source,
            stmt_blake3,
            expected_theorems,
            expected_byte_defs,
            print_axioms_targets,
            extra_staged_callees,
            certified_max_stack_bytes,
            failure_family,
            paranoid_min_timeout_ms,
        } = input;

        let sandbox = CheckerSandbox::create(subject.kind_tag())?;

        // 1. Materialize approved Lean semantics source closure (pinned by compiled-in BLAKE3!).
        let source_snapshot = SourceSnapshot::materialize_approved_closure(
            &sandbox.src_snapshot,
            approved_closure,
            proof_dir,
        )?;

        // 2. Obtain `AdmittedBaseClosure`:
        //    - From an already-cold-compiled private superset `AdmittedBaseClosure` (batch mode),
        //    - Or warm cache ONLY via compiled-in `ReleaseBasePin`,
        //    - Otherwise private cold compilation from `source_snapshot`.
        let ordered_modules = approved_closure.ordered_modules();
        let base_closure = if let Some(superset) = precompiled_superset {
            superset.stage_subset_from_admitted(&source_snapshot, &sandbox.staged_base)?
        } else {
            match self.warm_cache_dir.as_deref() {
                Some(cache_dir)
                    if ordered_modules.iter().any(|m| {
                        fs::symlink_metadata(cache_dir.join(format!("{m}.olean"))).is_ok()
                    }) =>
                {
                    let pin = ReleaseBasePin::for_approved_closure(approved_closure).ok_or_else(
                        || {
                            ReleaseDenial::new(
                                "E_RELEASE_BASE_UNAUTHENTICATED",
                                "no compiled-in ReleaseBasePin available for warm cache admission",
                            )
                        },
                    )?;
                    AdmittedBaseClosure::stage_from_release_pin(
                        &self.toolchain,
                        &source_snapshot,
                        &sandbox.staged_base,
                        cache_dir,
                        pin,
                    )?
                }
                _ => AdmittedBaseClosure::compile_from_snapshot(
                    &self.toolchain,
                    &source_snapshot,
                    &sandbox.base_build_work,
                    &sandbox.staged_base,
                    ordered_modules,
                    self.timeout_ms.max(360_000),
                )?,
            }
        };

        // 3. Execute private dual-kernel runner (`lean` -> `#print axioms` -> `leanexport` ->
        //    theorem-type & artifact-bytes AST verification -> `nanoda_bin` 8 MiB ->
        //    `leanchecker-paranoid --fresh`).
        let (obs, compiled_module_olean) = run_private_dual_kernel_check(ReleaseRunRequest {
            toolchain: &self.toolchain,
            base_closure: &base_closure,
            work_root: &sandbox.runner_work,
            mod_name: &mod_name,
            lean_source: &lean_source,
            extra_staged_callees: &extra_staged_callees,
            expected_theorems: &expected_theorems,
            expected_byte_defs: &expected_byte_defs,
            print_axioms_targets: &print_axioms_targets,
            failure_family,
            timeout_ms: self.timeout_ms,
            paranoid_min_timeout_ms,
        })?;

        // 4. Evaluate private release gate and mint `ReleaseEvidence`.
        mint_release_evidence(MintEvidenceInput {
            toolchain: &self.toolchain,
            source_snapshot: &source_snapshot,
            base_closure: &base_closure,
            subject,
            lean_module: mod_name,
            stmt_blake3,
            certified_max_stack_bytes,
            obs,
            compiled_module_olean,
        })
    }

    /// Certify a batch of [`BoundObligation`]s sequentially, cold-compiling a shared superset
    /// [`ApprovedSourceClosure`] ONCE inside a private `0o700` [`CheckerSandbox`] when
    /// `warm_cache_dir` is `None`.
    ///
    /// Every individual obligation STILL seals its own private `0o500` subset `staged_base/`
    /// verified against the cold-compiled superset `AdmittedBaseClosure` + runs full triple-kernel
    /// checking (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).
    /// When `warm_cache_dir` is `Some(_)`, each obligation delegates directly to `self.certify` so
    /// partial or tampered external `--olean-dir` caches still fail closed against `ReleaseBasePin`.
    pub(crate) fn certify_batch_sharing_cold_base(
        &self,
        superset_closure: ApprovedSourceClosure,
        proof_dir: &Path,
        obligations: Vec<BoundObligation<'_>>,
    ) -> Result<Vec<ReleaseEvidence>, ReleaseDenial> {
        if self.warm_cache_dir.is_some() || obligations.len() <= 1 {
            let mut out = Vec::with_capacity(obligations.len());
            for ob in obligations {
                out.push(self.certify(ob)?);
            }
            return Ok(out);
        }

        let shared_sandbox = CheckerSandbox::create("batch_cold_base")?;
        let source_snapshot = SourceSnapshot::materialize_approved_closure(
            &shared_sandbox.src_snapshot,
            superset_closure,
            proof_dir,
        )?;
        let shared_base = AdmittedBaseClosure::compile_from_snapshot(
            &self.toolchain,
            &source_snapshot,
            &shared_sandbox.base_build_work,
            &shared_sandbox.staged_base,
            superset_closure.ordered_modules(),
            self.timeout_ms.max(360_000),
        )?;
        let mut out = Vec::with_capacity(obligations.len());
        for ob in obligations {
            out.push(self.certify_with_superset(ob, Some(&shared_base))?);
        }
        Ok(out)
    }
}

struct MintEvidenceInput<'a> {
    toolchain: &'a PinnedToolchain,
    source_snapshot: &'a SourceSnapshot,
    base_closure: &'a AdmittedBaseClosure,
    subject: Subject,
    lean_module: String,
    stmt_blake3: String,
    certified_max_stack_bytes: Option<u64>,
    obs: DualKernelObservation,
    compiled_module_olean: VerifiedOleanBytes,
}

/// Strictly private release evidence minter. Exhaustively checks EVERY field of
/// `DualKernelObservation` with ZERO `..` wildcards.
fn mint_release_evidence(input: MintEvidenceInput<'_>) -> Result<ReleaseEvidence, ReleaseDenial> {
    let MintEvidenceInput {
        toolchain,
        source_snapshot,
        base_closure,
        subject,
        lean_module,
        stmt_blake3,
        certified_max_stack_bytes,
        obs,
        compiled_module_olean,
    } = input;
    let DualKernelObservation {
        lean_exit_ok,
        lean_ms,
        nanoda_passed,
        nanoda_ms,
        nanoda_stack_size_bytes,
        nanoda_declarations_checked,
        con_ron_passed,
        con_ron_ms,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed,
        leanchecker_paranoid_ms,
        leanexport_ms,
        exported_bytes,
        export_format_version,
        export_blake3,
        axioms,
        verified_theorems,
    } = obs;

    if source_snapshot.source_closure_blake3() != base_closure.source_closure_blake3() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CLOSURE_MISMATCH",
            "AdmittedBaseClosure source_closure_blake3 disagrees with SourceSnapshot",
        ));
    }
    if !lean_exit_ok {
        return Err(ReleaseDenial::new(
            "E_RELEASE_LEAN_FAILED",
            "Lean 4.35 kernel check did not succeed",
        ));
    }
    if !nanoda_passed || nanoda_declarations_checked == 0 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_NANODA_FAILED",
            "independent nanoda_bin kernel check did not pass with >0 checked declarations",
        ));
    }
    if nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES
        || toolchain.nanoda_stack_bytes() != RELEASE_NANODA_STACK_BYTES
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_STACK_LIMIT_INVALID",
            format!(
                "nanoda_bin stack_size_bytes ({nanoda_stack_size_bytes}) must equal strict 8 MiB ({RELEASE_NANODA_STACK_BYTES})"
            ),
        ));
    }
    if !con_ron_passed || con_ron_declarations_checked == 0 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            "independent con-ron --verified kernel check did not pass with >0 checked declarations",
        ));
    }
    if !leanchecker_paranoid_passed {
        return Err(ReleaseDenial::new(
            "E_RELEASE_PARANOID_FAILED",
            "independent leanchecker-paranoid --fresh check did not pass",
        ));
    }
    if verified_theorems.is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_THEOREM_MISSING",
            "triple-kernel observation recorded zero verified target theorems",
        ));
    }

    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for ax in &axioms {
        if !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_FORBIDDEN_AXIOM",
                format!("unpermitted axiom `{ax}` in release evidence"),
            ));
        }
        seen.insert(ax.as_str());
    }
    let canonical_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| seen.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    match &subject {
        Subject::Linked {
            fn_name: _,
            ssa_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
            callee_count: _,
        }
        | Subject::StoreWorld {
            fn_name: _,
            ssa_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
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
        | Subject::ComposedNvmeAuthE2E {
            fn_name: _,
            ssa_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
            connected_theorem: _,
            callee_count: _,
        }
        | Subject::StoreWorldRegallocLinked {
            fn_name: _,
            ssa_blake3: _,
            alloc_map_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
            callee_count: _,
        } => {
            if !matches!(certified_max_stack_bytes, Some(b) if b > 0 && b % 8 == 0) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_STACK_BOUND_INVALID",
                    format!(
                        "subject `{}` requires valid 8-byte-aligned certified_max_stack_bytes, got {:?}",
                        subject.kind_tag(),
                        certified_max_stack_bytes
                    ),
                ));
            }
        }
        Subject::ComposedNvmeAuthParametric {
            fn_name: _,
            ssa_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
            cand_nvme_ssa_blake3: _,
            cand_nvme_import_id: _,
            cand_nvme_bytes_blake3: _,
            cand_nvme_stack_bytes,
            root_peak_stack_bytes,
            connected_theorem: _,
            callee_count: _,
        } => {
            let expected_peak =
                COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES as u64
                    + (COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES as u64)
                        .max(*cand_nvme_stack_bytes);
            if *cand_nvme_stack_bytes == 0
                || *cand_nvme_stack_bytes % 8 != 0
                || *cand_nvme_stack_bytes > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES as u64
                || *root_peak_stack_bytes != expected_peak
                || *root_peak_stack_bytes > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64
                || certified_max_stack_bytes != Some(*root_peak_stack_bytes)
            {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_STACK_BOUND_INVALID",
                    format!(
                        "subject `composed_nvme_auth_parametric` stack invariant violated (cand_stack={cand_nvme_stack_bytes}, root_peak={root_peak_stack_bytes}, expected_peak={expected_peak}, certified={certified_max_stack_bytes:?})"
                    ),
                ));
            }
        }
        Subject::Leaf {
            fn_name: _,
            ssa_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
        }
        | Subject::StoreWorldRegalloc {
            fn_name: _,
            ssa_blake3: _,
            alloc_map_blake3: _,
            elf_text_blake3: _,
            stmt_blake3: _,
        }
        | Subject::TransitionSpec {
            spec_name: _,
            spec_blake3: _,
            stmt_blake3: _,
        } => {}
    }

    let artifact_blake3 = subject.artifact_blake3();
    let claim_id = subject.claim_id(source_snapshot.source_closure_blake3());

    Ok(ReleaseEvidence {
        subject,
        artifact_blake3,
        claim_id,
        source_closure_blake3: *source_snapshot.source_closure_blake3(),
        base_closure_blake3: *base_closure.base_closure_blake3(),
        semantics_blake3: source_snapshot
            .approved_closure()
            .pinned_family_semantics_blake3()
            .to_string(),
        stmt_blake3,
        lean_module,
        lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
        libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
        leanexport_sha256: toolchain.leanexport_sha256().to_string(),
        nanoda_sha256: toolchain.nanoda_sha256().to_string(),
        nanoda_stack_size_bytes,
        nanoda_declarations_checked,
        con_ron_sha256: toolchain.con_ron_sha256().to_string(),
        con_ron_passed,
        con_ron_ms,
        con_ron_declarations_checked,
        leanchecker_paranoid_sha256: toolchain.leanchecker_paranoid_sha256().to_string(),
        export_blake3,
        export_format_version,
        exported_bytes,
        lean_ms,
        leanexport_ms,
        nanoda_ms,
        leanchecker_paranoid_ms,
        axioms: canonical_axioms,
        verified_theorems,
        certified_max_stack_bytes,
        base_olean_pins: base_closure.module_digests_hex(),
        compiled_module_olean,
        trust_model: RELEASE_TRUST_MODEL,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    use noble_ssa::nssa_call_ir::{hex_to_bytes, FNV1A_TEXT_HEX};

    use crate::pcc_elf::{apply_scrubbed_lean_env_with_paths, LeanTrustOptions};
    use crate::pcc_leaf::{run_verify_leaf_pcc, LeafElfTarget, LeafKernel, VerifyLeafPccArgs};
    use crate::pcc_store_world::{
        run_verify_store_world_pcc, StoreWorldProgram, StoreWorldVerifySpec, StoreWorldWitness,
        VerifyStoreWorldPccArgs, STORE_WORLD_WITNESS_SCHEMA,
    };
    use crate::release::custody::{
        AdmittedBaseClosure, ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
        SourceSnapshot,
    };
    use crate::release::receipt::{
        FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
    };
    use crate::release::runner::{
        classify_con_ron_outcome, inspect_and_verify_export_ndjson, parse_con_ron_verified_count,
        run_pinned_cmd_bounded, ExpectedBinderSpec, ExpectedByteDefSpec, ExpectedConjunctSpec,
        ExpectedTheoremSpec, SubprocessOutcome,
    };

    fn repo_proof_dir() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs")
    }

    fn make_test_tmp(tag: &str) -> PathBuf {
        let seq = CHECKER_SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble_release_test_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create test tmp");
        dir
    }

    fn cleanup_dir(dir: &Path) {
        #[cfg(unix)]
        {
            fn make_writable(p: &Path) {
                if let Ok(md) = fs::symlink_metadata(p) {
                    if md.file_type().is_symlink() {
                        return;
                    }
                    if md.is_dir() {
                        let _ = fs::set_permissions(p, fs::Permissions::from_mode(0o700));
                        if let Ok(rd) = fs::read_dir(p) {
                            for e in rd.flatten() {
                                make_writable(&e.path());
                            }
                        }
                    } else {
                        let _ = fs::set_permissions(p, fs::Permissions::from_mode(0o600));
                    }
                }
            }
            make_writable(dir);
        }
        let _ = fs::remove_dir_all(dir);
    }

    /// Compile a tiny standalone Lean 4.35 module and export its exact `leanexport` NDJSON bytes.
    fn compile_and_export_standalone_lean(
        tc: &PinnedToolchain,
        work_dir: &Path,
        mod_name: &str,
        lean_src: &str,
        targets: &[&str],
    ) -> Vec<u8> {
        let src_dir = work_dir.join("src");
        let out_dir = work_dir.join("out");
        let cwd_dir = work_dir.join("cwd");
        let home_dir = work_dir.join("home");
        let tmp_dir = work_dir.join("tmp");
        for d in [&src_dir, &out_dir, &cwd_dir, &home_dir, &tmp_dir] {
            fs::create_dir_all(d).expect("mkdir");
        }
        let lean_file = src_dir.join(format!("{mod_name}.lean"));
        let olean_file = out_dir.join(format!("{mod_name}.olean"));
        fs::write(&lean_file, lean_src).expect("write lean");

        let mut lean_cmd = Command::new(tc.lean_bin());
        lean_cmd
            .arg("-R")
            .arg(&src_dir)
            .arg("-o")
            .arg(&olean_file)
            .arg(&lean_file);
        let empty_paths: [&Path; 0] = [];
        apply_scrubbed_lean_env_with_paths(
            &mut lean_cmd,
            tc.lean_bin(),
            &cwd_dir,
            &home_dir,
            &tmp_dir,
            &empty_paths,
        );
        let lean_out = run_pinned_cmd_bounded(lean_cmd, 60_000, "test lean", 1 << 20, 1 << 20)
            .expect("lean invocation");
        assert!(
            lean_out.success,
            "standalone lean failed: {}",
            lean_out.stderr
        );

        let mut exp_cmd = Command::new(tc.leanexport_bin());
        exp_cmd.arg(mod_name).arg("--");
        for t in targets {
            exp_cmd.arg(t);
        }
        let paths = [out_dir.as_path()];
        apply_scrubbed_lean_env_with_paths(
            &mut exp_cmd,
            tc.lean_bin(),
            &cwd_dir,
            &home_dir,
            &tmp_dir,
            &paths,
        );
        let exp_out = run_pinned_cmd_bounded(
            exp_cmd,
            60_000,
            "test leanexport",
            32 * 1024 * 1024,
            1 << 20,
        )
        .expect("leanexport invocation");
        assert!(
            exp_out.success,
            "standalone leanexport failed: {}",
            exp_out.stderr
        );
        exp_out.stdout.into_bytes()
    }

    fn build_minimal_exec_elf(vaddr: u64, payload: &[u8]) -> Vec<u8> {
        let phoff = 64u64;
        let phentsize = 56u16;
        let phnum = 1u16;
        let payload_off = 0x1000usize;
        let mut buf = vec![0u8; payload_off + payload.len()];
        buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&2u16.to_le_bytes());
        buf[18..20].copy_from_slice(&62u16.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&vaddr.to_le_bytes());
        buf[32..40].copy_from_slice(&phoff.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
        buf[56..58].copy_from_slice(&phnum.to_le_bytes());
        let p = phoff as usize;
        buf[p..p + 4].copy_from_slice(&1u32.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        buf[p + 8..p + 16].copy_from_slice(&(payload_off as u64).to_le_bytes());
        buf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
        buf[p + 24..p + 32].copy_from_slice(&vaddr.to_le_bytes());
        buf[p + 32..p + 40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf[p + 40..p + 48].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf[p + 48..p + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[payload_off..payload_off + payload.len()].copy_from_slice(payload);
        buf
    }

    /// Kill Criterion (a): A completely valid, sorry-free Lean proof of the WRONG theorem/statement
    /// (same name, valid proof term, passes Lean & nanoda_bin!) MUST be denied fail-closed by the
    /// NDJSON theorem-type and byte-definition verifier!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn kill_a_valid_proof_of_wrong_theorem_denied_fail_closed() {
        let tc = PinnedToolchain::pinned_for_test();
        let root = make_test_tmp("kill_a");

        // 1. Valid proof of `True` and self-equality tautology under the expected theorem names,
        //    plus a fake validator, a weaker stack bound, a tampered byte list, and an evil axiom.
        let wrong_lean = r#"
def emittedBytes : List UInt8 := [0x01, 0x02, 0x03]
def emittedBytes_fnv1a_hash_u8 : List UInt8 := [0x01, 0x02, 0x03]
def emittedChunks : List (List UInt8) := [[0x01, 0x02], [0x03]]
def emittedJoined : List UInt8 := ([0x01, 0x02] : List UInt8) ++ [0x03]

-- (a1) Valid proof of `True` masquerading as `emittedBytes_eq_proved`!
theorem emittedBytes_eq_true : True := trivial

-- (a2) Valid proof of self-equality tautology `emittedBytes = emittedBytes`!
theorem emittedBytes_eq_tautology : emittedBytes = emittedBytes := rfl

-- (a3) Valid proof of exact `emittedBytes = emittedBytes_fnv1a_hash_u8` (positive control)!
theorem emittedBytes_eq_proved : emittedBytes = emittedBytes_fnv1a_hash_u8 := rfl

-- (a4) Fake validator vs real expected validator
def FakeVal (_a : Nat) (_b : Nat) : Bool := true
def RealVal (_a : Nat) (_b : Nat) : Bool := true
def argA : Nat := 1
def argB : Nat := 2
theorem wrong_validator_thm : FakeVal argA argB = true := rfl
theorem right_validator_thm : RealVal argA argB = true := rfl

-- (a5) StructuredProp with weaker stack bound (`1024 <= limit` vs expected `104 <= limit`)
theorem weak_stack_thm :
    ∀ (limit : Nat) (_h : 1024 ≤ limit),
      let x := 1
      ∃ (y : Nat), y = x ∧ 1024 ≤ limit := by
  intro limit h
  exact ⟨1, rfl, h⟩

theorem exact_stack_thm :
    ∀ (limit : Nat) (_h : 104 ≤ limit),
      let x := 1
      ∃ (y : Nat), y = x ∧ 104 ≤ limit := by
  intro limit h
  exact ⟨1, rfl, h⟩

-- (a6) Unauthorized custom axiom
axiom evilCustomAxiom : Prop
theorem uses_evil_axiom : evilCustomAxiom := by exact Classical.choice (by
  have : evilCustomAxiom := by exact sorry
  exact ⟨this⟩)
"#;
        // Compile the clean module (a1..a5) first, then the axiom module (a6) separately so
        // `leanexport` of the clean module doesn't pull `evilCustomAxiom`.
        let clean_src = wrong_lean
            .split("-- (a6)")
            .next()
            .expect("split clean src");
        let clean_ndjson = compile_and_export_standalone_lean(
            &tc,
            &root.join("clean"),
            "KillAClean",
            clean_src,
            &[
                "emittedBytes",
                "emittedChunks",
                "emittedJoined",
                "emittedBytes_eq_true",
                "emittedBytes_eq_tautology",
                "emittedBytes_eq_proved",
                "wrong_validator_thm",
                "right_validator_thm",
                "weak_stack_thm",
                "exact_stack_thm",
            ],
        );

        // (a1) Valid proof of `True` denied fail-closed!
        let err_true = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::ExactListUInt8Eq {
                name: "emittedBytes_eq_true".to_string(),
                lhs_const: "emittedBytes".to_string(),
                rhs_const: "emittedBytes_fnv1a_hash_u8".to_string(),
            }],
            &[],
        )
        .expect_err("valid proof of True MUST be denied fail-closed");
        assert_eq!(err_true.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH");

        // (a2) Valid proof of `emittedBytes = emittedBytes` tautology denied fail-closed!
        let err_taut = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::ExactListUInt8Eq {
                name: "emittedBytes_eq_tautology".to_string(),
                lhs_const: "emittedBytes".to_string(),
                rhs_const: "emittedBytes_fnv1a_hash_u8".to_string(),
            }],
            &[],
        )
        .expect_err("self-equality tautology MUST be denied fail-closed");
        assert_eq!(err_taut.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH");

        // (a3) Fake validator constant denied fail-closed!
        let err_val = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::ExactBoolAppEqTrue {
                name: "wrong_validator_thm".to_string(),
                validator_const: "RealVal".to_string(),
                arg_consts: vec!["argA".to_string(), "argB".to_string()],
            }],
            &[],
        )
        .expect_err("wrong validator constant MUST be denied fail-closed");
        assert_eq!(err_val.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH");

        // (a4) Wrong argument constant in ExactBoolAppEqTrue denied fail-closed!
        let err_arg = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::ExactBoolAppEqTrue {
                name: "right_validator_thm".to_string(),
                validator_const: "RealVal".to_string(),
                arg_consts: vec!["argA".to_string(), "argA".to_string()],
            }],
            &[],
        )
        .expect_err("swapped argument constant MUST be denied fail-closed");
        assert_eq!(err_arg.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH");

        // (a5) Tampered artifact bytes in `emittedBytes` def denied fail-closed!
        let err_bytes = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::ExactListUInt8Eq {
                name: "emittedBytes_eq_proved".to_string(),
                lhs_const: "emittedBytes".to_string(),
                rhs_const: "emittedBytes_fnv1a_hash_u8".to_string(),
            }],
            &[ExpectedByteDefSpec {
                def_name: "emittedBytes".to_string(),
                is_chunked_list: false,
                expected_bytes: vec![0x01, 0x02, 0xFF],
            }],
        )
        .expect_err("tampered exported artifact bytes MUST be denied fail-closed");
        assert_eq!(err_bytes.code, "E_RELEASE_EXPORT_BYTES_MISMATCH");

        // (a6) Weaker `static_stack` Nat bound (`1024` vs `104`) denied fail-closed!
        let err_stack = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[ExpectedTheoremSpec::StructuredProp {
                name: "weak_stack_thm".to_string(),
                expected_leading_foralls: vec![
                    ExpectedBinderSpec::AppHead {
                        head_const: "Nat".to_string(),
                        required_consts: vec![],
                    },
                    ExpectedBinderSpec::NatLeLowerBound {
                        expected_lhs_nat: 104,
                    },
                ],
                expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![])],
                expected_inner_foralls: 0,
                expected_exists_count: 1,
                expected_body_head: None,
                expected_conjuncts: vec![
                    ExpectedConjunctSpec::AppHead {
                        head_const: "Eq".to_string(),
                        required_consts: vec![],
                    },
                    ExpectedConjunctSpec::AppHead {
                        head_const: "LE.le".to_string(),
                        required_consts: vec![],
                    },
                ],
                required_consts_anywhere: vec![],
            }],
            &[],
        )
        .expect_err("wrong stack bound literal MUST be denied fail-closed");
        assert_eq!(err_stack.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH");

        // (a7) Unauthorized custom axiom denied fail-closed!
        let evil_src_valid = r#"
axiom evilCustomAxiom : Prop -> Prop
axiom evilWitness : evilCustomAxiom True
theorem uses_evil_axiom : evilCustomAxiom True := evilWitness
"#;
        let evil_ndjson = compile_and_export_standalone_lean(
            &tc,
            &root.join("evil"),
            "KillAEvil",
            evil_src_valid,
            &["uses_evil_axiom"],
        );
        let err_ax = inspect_and_verify_export_ndjson(
            &evil_ndjson,
            &[ExpectedTheoremSpec::ExactConstApp {
                name: "uses_evil_axiom".to_string(),
                head_const: "evilCustomAxiom".to_string(),
                arg_consts: vec!["True".to_string()],
            }],
            &[],
        )
        .expect_err("unauthorized custom axiom MUST be denied fail-closed");
        assert_eq!(err_ax.code, "E_RELEASE_FORBIDDEN_AXIOM");

        // (a8) Positive control: exact matching theorems + flat, chunked, and `++`-joined byte defs!
        let summary = inspect_and_verify_export_ndjson(
            &clean_ndjson,
            &[
                ExpectedTheoremSpec::ExactListUInt8Eq {
                    name: "emittedBytes_eq_proved".to_string(),
                    lhs_const: "emittedBytes".to_string(),
                    rhs_const: "emittedBytes_fnv1a_hash_u8".to_string(),
                },
                ExpectedTheoremSpec::ExactBoolAppEqTrue {
                    name: "right_validator_thm".to_string(),
                    validator_const: "RealVal".to_string(),
                    arg_consts: vec!["argA".to_string(), "argB".to_string()],
                },
                ExpectedTheoremSpec::StructuredProp {
                    name: "exact_stack_thm".to_string(),
                    expected_leading_foralls: vec![
                        ExpectedBinderSpec::AppHead {
                            head_const: "Nat".to_string(),
                            required_consts: vec![],
                        },
                        ExpectedBinderSpec::NatLeLowerBound {
                            expected_lhs_nat: 104,
                        },
                    ],
                    expected_lets: vec![ExpectedLetSpec::RequiredConsts(vec![])],
                    expected_inner_foralls: 0,
                    expected_exists_count: 1,
                    expected_body_head: None,
                    expected_conjuncts: vec![
                        ExpectedConjunctSpec::AppHead {
                            head_const: "Eq".to_string(),
                            required_consts: vec![],
                        },
                        ExpectedConjunctSpec::AppHead {
                            head_const: "LE.le".to_string(),
                            required_consts: vec![],
                        },
                    ],
                    required_consts_anywhere: vec![],
                },
            ],
            &[
                ExpectedByteDefSpec {
                    def_name: "emittedBytes".to_string(),
                    is_chunked_list: false,
                    expected_bytes: vec![0x01, 0x02, 0x03],
                },
                ExpectedByteDefSpec {
                    def_name: "emittedChunks".to_string(),
                    is_chunked_list: true,
                    expected_bytes: vec![0x01, 0x02, 0x03],
                },
                ExpectedByteDefSpec {
                    def_name: "emittedJoined".to_string(),
                    is_chunked_list: false,
                    expected_bytes: vec![0x01, 0x02, 0x03],
                },
            ],
        )
        .expect("exact matching theorems and byte defs must pass");
        assert_eq!(summary.verified_theorems.len(), 3);
        assert!(summary.axioms.is_empty());

        cleanup_dir(&root);
    }

    /// Kill Criterion (b): Wrong source closure, symlinked source, tampered cache `.olean`,
    /// symlinked cache `.olean`, dirty staging dir, CLI `--expected-olean-blake3` override,
    /// unpinned toolchain flags, and bounded subprocess output truncation/timeout MUST ALL deny
    /// fail-closed!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn kill_b_sealed_custody_rejects_tampered_source_tampered_cache_cli_override_and_dirty_stage() {
        let root = make_test_tmp("kill_b");
        let proof_dir = repo_proof_dir();
        let tc = PinnedToolchain::pinned_for_test();

        // 1. Copy real `Leaf(Fnv1aHashU8)` proof sources and mutate 1 byte -> denied!
        let bad_proof_dir = root.join("bad_proofs");
        fs::create_dir_all(&bad_proof_dir).expect("mkdir bad_proofs");
        for m in ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8).ordered_modules() {
            let src = fs::read(proof_dir.join(format!("{m}.lean"))).expect("read proof");
            fs::write(bad_proof_dir.join(format!("{m}.lean")), src).expect("copy proof");
        }
        let mut mutated = fs::read(bad_proof_dir.join("X86_64Fnv1aSem.lean")).expect("read");
        mutated.extend_from_slice(b"\n-- tampered\n");
        fs::write(bad_proof_dir.join("X86_64Fnv1aSem.lean"), mutated).expect("write tampered");

        let err_src = SourceSnapshot::materialize_approved_closure(
            &root.join("snap_bad"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &bad_proof_dir,
        )
        .expect_err("tampered Lean semantics closure MUST fail closed");
        assert_eq!(err_src.code, "E_RELEASE_UNAPPROVED_SOURCE_CLOSURE");

        // 2. Real approved closure succeeds and matches compiled-in pin!
        let good_snap = SourceSnapshot::materialize_approved_closure(
            &root.join("snap_good"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &proof_dir,
        )
        .expect("real proof_dir must materialize approved Leaf(Fnv1aHashU8) closure");

        // 3. Symlinked `.lean` inside proof dir -> denied fail-closed!
        #[cfg(unix)]
        {
            let sym_proof_dir = root.join("sym_proofs");
            fs::create_dir_all(&sym_proof_dir).expect("mkdir sym_proofs");
            for m in ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8).ordered_modules() {
                std::os::unix::fs::symlink(
                    proof_dir.join(format!("{m}.lean")),
                    sym_proof_dir.join(format!("{m}.lean")),
                )
                .expect("symlink");
            }
            let err_sym = SourceSnapshot::materialize_approved_closure(
                &root.join("snap_sym"),
                ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
                &sym_proof_dir,
            )
            .expect_err("symlinked source file MUST fail closed");
            assert_eq!(err_sym.code, "E_RELEASE_SYMLINK_FORBIDDEN");
        }

        // 4. Tampered `.olean` in warm cache dir -> `stage_from_release_pin` denies fail-closed!
        let bad_cache = root.join("bad_cache");
        fs::create_dir_all(&bad_cache).expect("mkdir bad_cache");
        let pin = ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::Leaf(
            LeafKernel::Fnv1aHashU8,
        ))
        .expect("compiled-in ReleaseBasePin");
        for (m, _) in pin.module_olean_blake3s() {
            fs::write(bad_cache.join(format!("{m}.olean")), b"TAMPERED_OLEAN_BYTES")
                .expect("write tampered olean");
        }
        let err_cache = AdmittedBaseClosure::stage_from_release_pin(
            &tc,
            &good_snap,
            &root.join("stage_tampered"),
            &bad_cache,
            pin,
        )
        .expect_err("tampered warm-cache .olean MUST fail closed");
        assert_eq!(err_cache.code, "E_RELEASE_BASE_TAMPERED");

        // 5. Non-empty staging dir -> denied fail-closed with `E_RELEASE_STAGING_NOT_EMPTY`!
        let dirty_stage = root.join("dirty_stage");
        fs::create_dir_all(&dirty_stage).expect("mkdir dirty_stage");
        fs::write(dirty_stage.join("rogue.olean"), b"ROGUE").expect("write rogue");
        let err_dirty = AdmittedBaseClosure::stage_from_release_pin(
            &tc,
            &good_snap,
            &dirty_stage,
            &bad_cache,
            pin,
        )
        .expect_err("pre-populated staging dir MUST fail closed");
        assert_eq!(err_dirty.code, "E_RELEASE_STAGING_NOT_EMPTY");

        // 6. CLI `--expected-olean-blake3` override (wrong hash OR unapproved module) denied!
        let mut bad_cli_hash = BTreeMap::new();
        bad_cli_hash.insert("X86_64Fnv1aSem".to_string(), "0".repeat(64));
        assert_eq!(
            pin.reject_conflicting_cli_pins(&bad_cli_hash)
                .expect_err("conflicting CLI hash must fail closed")
                .code,
            "E_RELEASE_BASE_TAMPERED"
        );
        let mut unknown_cli_mod = BTreeMap::new();
        unknown_cli_mod.insert("RogueModule".to_string(), "a".repeat(64));
        assert_eq!(
            pin.reject_conflicting_cli_pins(&unknown_cli_mod)
                .expect_err("unknown CLI module must fail closed")
                .code,
            "E_RELEASE_BASE_TAMPERED"
        );

        // 7. Unpinned toolchain options cannot mint `PinnedToolchain`!
        let unpinned_cases = [
            LeanTrustOptions {
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
            LeanTrustOptions {
                allow_unpinned_semantics: true,
                ..LeanTrustOptions::default()
            },
            LeanTrustOptions {
                allow_unpinned_base_cache: true,
                ..LeanTrustOptions::default()
            },
            LeanTrustOptions {
                expected_lean_sha256: Some(PINNED_LEAN_435_BINARY_SHA256.to_string()),
                ..LeanTrustOptions::default()
            },
            LeanTrustOptions {
                expected_libleanshared_sha256: Some(
                    crate::pcc_elf::PINNED_LIBLEANSHARED_435_SHA256.to_string(),
                ),
                ..LeanTrustOptions::default()
            },
        ];
        for trust in &unpinned_cases {
            let err_tc = PinnedToolchain::verify(tc.lean_bin(), trust)
                .expect_err("unpinned/override trust options MUST fail closed");
            assert_eq!(err_tc.code, "E_RELEASE_UNPINNED_TOOLCHAIN");
        }
        assert!(matches!(
            PinnedToolchain::classify(tc.lean_bin(), &unpinned_cases[0]).expect("classify"),
            CustodyMode::DevUnpinned {
                reason: _,
                lean_bin: _,
                lean_binary_sha256: _,
            }
        ));
        // Wrong libleanshared SHA override fails closed even under `classify`!
        let wrong_lib_trust = LeanTrustOptions {
            expected_libleanshared_sha256: Some("0".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            PinnedToolchain::classify(tc.lean_bin(), &wrong_lib_trust)
                .expect_err("wrong libleanshared SHA must fail closed")
                .code,
            "E_RELEASE_TOOLCHAIN_VERIFY_FAILED"
        );

        // 8. Bounded subprocess capture fails closed on truncation and timeout!
        let mut trunc_cmd = Command::new("/bin/sh");
        trunc_cmd.args(["-c", "head -c 4096 /dev/zero"]);
        let err_trunc = run_pinned_cmd_bounded(trunc_cmd, 5_000, "trunc_test", 128, 128)
            .expect_err("output exceeding cap MUST fail closed");
        assert_eq!(err_trunc.code, "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED");

        let mut timeout_cmd = Command::new("/bin/sh");
        timeout_cmd.args(["-c", "sleep 2"]);
        let err_timeout = run_pinned_cmd_bounded(timeout_cmd, 50, "timeout_test", 1024, 1024)
            .expect_err("timed-out subprocess MUST fail closed");
        assert_eq!(err_timeout.code, "E_RELEASE_SUBPROCESS_TIMEOUT");

        // 9. End-to-end verifier failure leaves ZERO published manifest/receipt on disk
        //    (covering BOTH `pcc_leaf --write-leaf-manifest/--out` AND `pcc_store_world
        //    --write-builtin-manifest`, Astra catch on `pcc_store_world.rs:7596-7632`!)
        let fnv1a_bytes = hex_to_bytes(FNV1A_TEXT_HEX).expect("fnv1a bytes");
        let leaf_elf = root.join("fnv1a.elf");
        fs::write(&leaf_elf, build_minimal_exec_elf(0x0020_0000, &fnv1a_bytes))
            .expect("write leaf elf");
        let leaf_manifest_out = root.join("leaf-manifest.json");
        let leaf_receipt_out = root.join("leaf-receipt.json");
        let err_leaf_run = run_verify_leaf_pcc(&VerifyLeafPccArgs {
            leaf: LeafKernel::Fnv1aHashU8,
            elf_path: leaf_elf,
            target: LeafElfTarget::Vaddr(0x0020_0000),
            proof_dir: proof_dir.clone(),
            lean_bin: tc.lean_bin().to_path_buf(),
            olean_dir: Some(bad_cache.clone()),
            out_path: Some(leaf_receipt_out.clone()),
            timeout_ms: 60_000,
            independent_kernel: true,
            trust: LeanTrustOptions::default(),
            write_leaf_manifest: Some(leaf_manifest_out.clone()),
            expected_leaf_manifest_blake3: Some("absent".to_string()),
        })
        .expect_err("tampered warm cache MUST deny verify-leaf-pcc");
        assert_eq!(err_leaf_run.code, "E_RELEASE_BASE_TAMPERED");
        assert!(
            !leaf_manifest_out.exists(),
            "failed verify-leaf-pcc MUST leave zero leaf manifest on disk"
        );
        assert!(
            !leaf_receipt_out.exists(),
            "failed verify-leaf-pcc MUST leave zero receipt file on disk"
        );

        // StoreWorld built-in manifest (`pcc_store_world.rs` Astra catch!):
        let sw_bad_cache = root.join("sw_bad_cache");
        fs::create_dir_all(&sw_bad_cache).expect("mkdir sw_bad_cache");
        for m in ApprovedSourceClosure::StoreWorld.ordered_modules() {
            fs::write(sw_bad_cache.join(format!("{m}.olean")), b"TAMPERED_SW_OLEAN")
                .expect("write tampered sw olean");
        }
        let sw_bytes = vec![0x90u8; 32];
        let sw_elf = root.join("sw.elf");
        fs::write(&sw_elf, build_minimal_exec_elf(0x0020_0000, &sw_bytes)).expect("write sw elf");
        let sw_witness_path = root.join("sw.witness.json");
        let sw_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            caller_len: sw_bytes.len(),
            linked_text_len: sw_bytes.len(),
            frame_bytes: StoreWorldProgram::WireEchoBe.expected_frame_bytes(),
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            callees: vec![],
            ssa_blake3: None,
        };
        fs::write(
            &sw_witness_path,
            serde_json::to_vec(&sw_witness).expect("ser sw witness"),
        )
        .expect("write sw witness");
        let sw_manifest_out = root.join("sw-builtin-manifest.json");
        let err_sw_run = run_verify_store_world_pcc(&VerifyStoreWorldPccArgs {
            spec: StoreWorldVerifySpec::Builtin(StoreWorldProgram::WireEchoBe),
            elf_path: sw_elf,
            witness_path: sw_witness_path,
            elf_symbol: None,
            vaddr: Some(0x0020_0000),
            proof_dir: proof_dir.clone(),
            lean_bin: tc.lean_bin().to_path_buf(),
            olean_dir: Some(sw_bad_cache),
            certified_base_cache: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            write_builtin_manifest: Some(sw_manifest_out.clone()),
            expected_builtin_sw_manifest_blake3: Some("absent".to_string()),
            timeout_ms: 60_000,
            independent_kernel: true,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("tampered StoreWorld warm cache MUST deny verify-store-world-pcc");
        assert_eq!(err_sw_run.code, "E_RELEASE_BASE_TAMPERED");
        assert!(
            !sw_manifest_out.exists(),
            "failed verify-store-world-pcc MUST leave zero built-in manifest on disk"
        );

        cleanup_dir(&root);
    }

    /// Kill Criteria (c) + (d) + Live End-to-End `ReleaseChecker::certify`:
    /// - Cold-builds `Leaf(Fnv1aHashU8)` via `AdmittedBaseClosure::compile_from_snapshot` into a
    ///   private warm cache dir,
    /// - Runs REAL end-to-end `ReleaseChecker::certify` (Lean 4.35 -> `#print axioms` ->
    ///   `leanexport` -> NDJSON theorem-type & byte-def audit -> `nanoda_bin` 8 MiB ->
    ///   `leanchecker-paranoid --fresh`) matching compiled-in `ReleaseBasePin`,
    /// - Verifies `ReleaseReceipt::from_evidence` -> JSON -> `UntrustedReceipt::revalidate_against`
    ///   produces `FormatValidatedUnreplayed` (`is_live_replayed() == false`) and fails closed on
    ///   wrong artifact, wrong claim, tampered digest, downgraded trust, non-8MiB stack, forbidden
    ///   axiom, and wrong toolchain pin,
    /// - Proves `nanoda_bin` failure (`E_RELEASE_NANODA_FAILED`) and `leanchecker-paranoid` failure
    ///   (`E_RELEASE_PARANOID_FAILED`) deny evidence and leave ZERO published manifest/receipt on disk!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn kill_c_and_d_live_certify_nanoda_paranoid_denial_and_revalidation_distinction() {
        let root = make_test_tmp("kill_cd_live");
        let proof_dir = repo_proof_dir();
        let tc = PinnedToolchain::verify(
            PinnedToolchain::pinned_for_test().lean_bin(),
            &LeanTrustOptions::default(),
        )
        .expect("pinned Lean 4.35.0 toolchain must verify on host");

        // 1. Cold-compile `Leaf(Fnv1aHashU8)` once into a private warm cache directory and verify
        //    every cold-built `.olean` matches the compiled-in `ReleaseBasePin`!
        let snap = SourceSnapshot::materialize_approved_closure(
            &root.join("cold_snap"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &proof_dir,
        )
        .expect("materialize approved closure");
        let cold_base = AdmittedBaseClosure::compile_from_snapshot(
            &tc,
            &snap,
            &root.join("cold_work"),
            &root.join("cold_staged"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8).ordered_modules(),
            300_000,
        )
        .expect("cold compile Leaf(Fnv1aHashU8) closure");

        let warm_cache = root.join("warm_cache");
        fs::create_dir_all(&warm_cache).expect("mkdir warm_cache");
        for m in ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8).ordered_modules() {
            fs::copy(
                cold_base.staged_base_dir().join(format!("{m}.olean")),
                warm_cache.join(format!("{m}.olean")),
            )
            .expect("populate warm cache");
        }

        let fnv1a_bytes = hex_to_bytes(FNV1A_TEXT_HEX).expect("fnv1a bytes");

        // 2. LIVE full `ReleaseChecker::certify` PASS via warm cache (`ReleaseBasePin`)!
        let obligation = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &fnv1a_bytes,
            &proof_dir,
        )
        .expect("bind leaf obligation");
        let checker = ReleaseChecker::new(tc.clone(), 300_000, Some(warm_cache.clone()));
        let evidence = checker
            .certify(obligation)
            .expect("live ReleaseChecker::certify on canonical fnv1a_hash_u8 MUST pass");
        assert_eq!(evidence.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(evidence.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
        assert!(evidence.nanoda_declarations_checked() > 0);
        assert!(evidence.con_ron_passed());
        assert!(evidence.con_ron_declarations_checked() > 0);
        assert_eq!(evidence.con_ron_sha256(), tc.con_ron_sha256());
        assert_eq!(
            evidence.verified_theorems(),
            &[
                "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines".to_string(),
                "emittedBytes_eq_proved".to_string(),
            ]
        );

        // 3. Kill Criterion (d): `ReleaseReceipt` -> JSON -> `UntrustedReceipt::revalidate_against`
        //    yields `FormatValidatedUnreplayed` (`is_live_replayed() == false`), distinct from
        //    `ReleaseEvidence` and `ReleaseReceipt`!
        let receipt = ReleaseReceipt::from_evidence(&evidence);
        let receipt_json = serde_json::to_string(&receipt).expect("serialize ReleaseReceipt");
        let untrusted: UntrustedReceipt =
            serde_json::from_str(&receipt_json).expect("parse UntrustedReceipt");
        let policy = ReleasePolicy::pinned_435();

        let reval: FormatValidatedUnreplayed = untrusted
            .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
            .expect("genuine ReleaseReceipt must format-revalidate");
        assert!(!reval.is_live_replayed());
        assert_eq!(reval.artifact_blake3(), evidence.artifact_blake3());
        assert_eq!(reval.claim_id(), evidence.claim_id());
        assert_eq!(reval.receipt_blake3(), receipt.receipt_blake3());

        // Negative controls on `revalidate_against`:
        let wrong_art = [0xAAu8; 32];
        assert_eq!(
            untrusted
                .revalidate_against(&policy, wrong_art, *evidence.claim_id())
                .expect_err("wrong expected_artifact_blake3 must fail")
                .code,
            "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH"
        );
        let wrong_claim = [0xBBu8; 32];
        assert_eq!(
            untrusted
                .revalidate_against(&policy, *evidence.artifact_blake3(), wrong_claim)
                .expect_err("wrong expected_claim_id must fail")
                .code,
            "E_RELEASE_RECEIPT_CLAIM_MISMATCH"
        );

        // Tampered digest:
        let mut tampered_digest_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        tampered_digest_val["receipt_blake3"] = serde_json::Value::String("0".repeat(64));
        let tampered_digest: UntrustedReceipt =
            serde_json::from_value(tampered_digest_val).expect("parse");
        assert_eq!(
            tampered_digest
                .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
                .expect_err("tampered receipt digest must fail")
                .code,
            "E_RELEASE_RECEIPT_TAMPERED"
        );

        // Downgraded trust_model:
        let mut bad_trust_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        bad_trust_val["trust_model"] = serde_json::Value::String("unpinned-dev".to_string());
        let bad_trust: UntrustedReceipt = serde_json::from_value(bad_trust_val).expect("parse");
        assert_eq!(
            bad_trust
                .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
                .expect_err("downgraded trust_model must fail")
                .code,
            "E_RELEASE_RECEIPT_TRUST_MODEL"
        );

        // Non-8MiB nanoda stack:
        let mut bad_stack_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        bad_stack_val["nanoda_stack_size_bytes"] = serde_json::json!(16 * 1024 * 1024u64);
        let bad_stack: UntrustedReceipt = serde_json::from_value(bad_stack_val).expect("parse");
        assert_eq!(
            bad_stack
                .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
                .expect_err("non-8MiB stack must fail")
                .code,
            "E_RELEASE_RECEIPT_STACK_LIMIT"
        );

        // Forbidden axiom:
        let mut bad_ax_val: serde_json::Value = serde_json::from_str(&receipt_json).expect("val");
        bad_ax_val["axioms"] = serde_json::json!(["sorryAx"]);
        let bad_ax: UntrustedReceipt = serde_json::from_value(bad_ax_val).expect("parse");
        assert_eq!(
            bad_ax
                .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
                .expect_err("forbidden axiom must fail")
                .code,
            "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM"
        );

        // Wrong toolchain SHA:
        let mut bad_tc_val: serde_json::Value = serde_json::from_str(&receipt_json).expect("val");
        bad_tc_val["lean_binary_sha256"] = serde_json::Value::String("f".repeat(64));
        let bad_tc: UntrustedReceipt = serde_json::from_value(bad_tc_val).expect("parse");
        assert_eq!(
            bad_tc
                .revalidate_against(&policy, *evidence.artifact_blake3(), *evidence.claim_id())
                .expect_err("wrong toolchain SHA must fail")
                .code,
            "E_RELEASE_RECEIPT_TOOLCHAIN_PIN"
        );

        // 4. Kill Criterion (c): Failure of `nanoda_bin` denies certification & leaves ZERO files!
        let fail_script = root.join("fail_tool.sh");
        fs::write(&fail_script, "#!/bin/sh\nexit 1\n").expect("write fail script");
        #[cfg(unix)]
        fs::set_permissions(&fail_script, fs::Permissions::from_mode(0o700)).expect("chmod");

        let manifest_after_nanoda_fail = root.join("manifest_after_nanoda_fail.json");
        let tc_bad_nanoda = tc
            .clone()
            .with_test_tool_overrides(Some(fail_script.clone()), None, None);
        let checker_bad_nanoda =
            ReleaseChecker::new(tc_bad_nanoda, 120_000, Some(warm_cache.clone()));
        let ob_nanoda = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &fnv1a_bytes,
            &proof_dir,
        )
        .expect("bind");
        let err_nanoda = checker_bad_nanoda
            .certify(ob_nanoda)
            .expect_err("failing nanoda_bin MUST deny ReleaseEvidence");
        assert_eq!(err_nanoda.code, "E_RELEASE_NANODA_FAILED");
        assert!(!manifest_after_nanoda_fail.exists());

        // 4b. Kill Criterion (c-conron): Failure of `con-ron` (exit 1 -> E_RELEASE_CON_RON_REJECTED,
        //     exit 2 -> E_RELEASE_CON_RON_DECLINED, exit 3 -> E_RELEASE_CON_RON_FAILED) denies
        //     ReleaseEvidence!
        let exit2_script = root.join("decline_tool.sh");
        fs::write(&exit2_script, "#!/bin/sh\nexit 2\n").expect("write decline script");
        let exit3_script = root.join("err_tool.sh");
        fs::write(&exit3_script, "#!/bin/sh\nexit 3\n").expect("write err script");
        #[cfg(unix)]
        {
            fs::set_permissions(&exit2_script, fs::Permissions::from_mode(0o700)).expect("chmod");
            fs::set_permissions(&exit3_script, fs::Permissions::from_mode(0o700)).expect("chmod");
        }
        for (script, expected_code) in [
            (&fail_script, "E_RELEASE_CON_RON_REJECTED"),
            (&exit2_script, "E_RELEASE_CON_RON_DECLINED"),
            (&exit3_script, "E_RELEASE_CON_RON_FAILED"),
        ] {
            let tc_bad_conron = tc
                .clone()
                .with_test_tool_overrides(None, Some(script.clone()), None);
            let checker_bad_conron =
                ReleaseChecker::new(tc_bad_conron, 120_000, Some(warm_cache.clone()));
            let ob_conron = BoundObligation::for_leaf(
                LeafKernel::Fnv1aHashU8,
                "fnv1a_hash_u8",
                &fnv1a_bytes,
                &proof_dir,
            )
            .expect("bind");
            let err_conron = checker_bad_conron
                .certify(ob_conron)
                .expect_err("failing con-ron MUST deny ReleaseEvidence");
            assert_eq!(err_conron.code, expected_code);
        }

        // 5. Kill Criterion (c): Failure of `leanchecker-paranoid` denies certification & leaves ZERO files!
        let manifest_after_paranoid_fail = root.join("manifest_after_paranoid_fail.json");
        let tc_bad_paranoid = tc
            .clone()
            .with_test_tool_overrides(None, None, Some(fail_script.clone()));
        let checker_bad_paranoid =
            ReleaseChecker::new(tc_bad_paranoid, 120_000, Some(warm_cache.clone()));
        let ob_paranoid = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &fnv1a_bytes,
            &proof_dir,
        )
        .expect("bind");
        let err_paranoid = checker_bad_paranoid
            .certify(ob_paranoid)
            .expect_err("failing leanchecker-paranoid MUST deny ReleaseEvidence");
        assert_eq!(err_paranoid.code, "E_RELEASE_PARANOID_FAILED");
        assert!(!manifest_after_paranoid_fail.exists());

        // 5b. End-to-end `run_verify_leaf_pcc` with a 1-bit tampered ELF byte fails Lean inside
        //     `ReleaseChecker::certify` and leaves ZERO published leaf manifest or receipt on disk!
        let mut tampered_fnv1a = fnv1a_bytes.clone();
        tampered_fnv1a[0] ^= 0x01;
        let bad_elf = root.join("fnv1a_tampered.elf");
        fs::write(&bad_elf, build_minimal_exec_elf(0x0020_0000, &tampered_fnv1a))
            .expect("write tampered elf");
        let manifest_after_lean_fail = root.join("manifest_after_lean_fail.json");
        let receipt_after_lean_fail = root.join("receipt_after_lean_fail.json");
        let err_tampered_elf = run_verify_leaf_pcc(&VerifyLeafPccArgs {
            leaf: LeafKernel::Fnv1aHashU8,
            elf_path: bad_elf,
            target: LeafElfTarget::Vaddr(0x0020_0000),
            proof_dir: proof_dir.clone(),
            lean_bin: tc.lean_bin().to_path_buf(),
            olean_dir: Some(warm_cache.clone()),
            out_path: Some(receipt_after_lean_fail.clone()),
            write_leaf_manifest: Some(manifest_after_lean_fail.clone()),
            expected_leaf_manifest_blake3: Some("absent".to_string()),
            independent_kernel: true,
            timeout_ms: 120_000,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("1-bit tampered ELF MUST fail inside ReleaseChecker::certify");
        assert_eq!(err_tampered_elf.code, "E_PCC_LEAF_BYTES_MISMATCH");
        assert!(
            !manifest_after_lean_fail.exists(),
            "failed leaf certification MUST leave zero leaf manifest on disk"
        );
        assert!(
            !receipt_after_lean_fail.exists(),
            "failed leaf certification MUST leave zero receipt on disk"
        );

        // 6. Live tampered warm cache `.olean` denied fail-closed inside `ReleaseChecker::certify`!
        let warm_fnv1a = warm_cache.join("X86_64Fnv1aSem.olean");
        let mut olean_bytes = fs::read(&warm_fnv1a).expect("read warm olean");
        olean_bytes[0] ^= 0xFF;
        #[cfg(unix)]
        fs::set_permissions(&warm_fnv1a, fs::Permissions::from_mode(0o600)).expect("chmod");
        fs::write(&warm_fnv1a, olean_bytes).expect("write tampered warm olean");
        let ob_tampered_cache = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &fnv1a_bytes,
            &proof_dir,
        )
        .expect("bind");
        let err_tampered_cache = checker
            .certify(ob_tampered_cache)
            .expect_err("1-bit tampered warm cache .olean MUST fail closed");
        assert_eq!(err_tampered_cache.code, "E_RELEASE_BASE_TAMPERED");

        cleanup_dir(&root);
    }

    /// Kill Criterion (e) — Astra Audit #4 Blocker #2:
    /// Valid, sorry-free Lean theorems containing bogus `Eq` tautologies (`post.rax = post.rax`,
    /// `init.rbx0 = init.rbx0`, `post.rbx = post.rbx`, `∀ addr, post.mem addr = post.mem addr`,
    /// `post.rsp = init.rsp0 + 16#64`, or `0 ≤ 856`) ALL have `Eq` / `LE.le` heads and valid
    /// proofs, yet MUST be REJECTED fail-closed by `ExportDag` (`E_RELEASE_THEOREM_TYPE_MISMATCH`)
    /// under the exact production `common_post_state_conjuncts` spec!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn kill_e_bogus_eq_tautology_theorems_rejected_by_export_dag() {
        let tc = PinnedToolchain::pinned_for_test();
        let root = make_test_tmp("kill_e_eq_taut");

        let lean_src = r#"
namespace NobleMemSem
abbrev Mem := BitVec 64 → UInt8
abbrev MemRange := BitVec 64 × BitVec 64
def memFramePreserved (_m0 _m1 : Mem) (_w : List MemRange) : Prop := True
end NobleMemSem

namespace X86_64Avx2Sem
inductive YmmReg where | y0
abbrev Ymm := BitVec 256
inductive KReg where | k0
end X86_64Avx2Sem

namespace X86_64MemSem
structure MemAbiInitState where
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  rcx : BitVec 64
  rax0 : BitVec 64
  rbx0 : BitVec 64
  rbp0 : BitVec 64
  r12_0 : BitVec 64
  r13_0 : BitVec 64
  r14_0 : BitVec 64
  r15_0 : BitVec 64
  rsp0 : BitVec 64
  retAddr : BitVec 64
  mem0 : NobleMemSem.Mem
  readable : List NobleMemSem.MemRange
end X86_64MemSem

namespace X86_64CallLinkSem
structure CallLinkState where
  rax : BitVec 64
  rbx : BitVec 64
  rbp : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64
  rsp : BitVec 64
  retPc : BitVec 64
  mem : NobleMemSem.Mem
  halted : Bool
  maxStackUsed : Nat
def StackMemDisjoint (_rsp : BitVec 64) (_lim : Nat) (_r _w : List NobleMemSem.MemRange) : Prop := True
def CallerSavedHavoc := Nat
end X86_64CallLinkSem

open NobleMemSem X86_64Avx2Sem X86_64MemSem X86_64CallLinkSem

def mockPre (_init : MemAbiInitState) (_w : List MemRange) : Prop := True
def mkPost (init : MemAbiInitState) (spec : BitVec 64 × Mem) (rspOff : BitVec 64) : CallLinkState :=
  { rax := spec.1, rbx := init.rbx0, rbp := init.rbp0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    rsp := init.rsp0 + rspOff, retPc := init.retAddr, mem := spec.2,
    halted := true, maxStackUsed := 856 }

-- Positive control: exact genuine post-state conjuncts matching `common_post_state_conjuncts(856, false)`
theorem genuine_post_state
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #1: `post.rax = post.rax` tautology!
theorem bogus_rax_tautology
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = post.rax ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #2: `init.rbx0 = init.rbx0` tautology!
theorem bogus_rbx_init_tautology
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        init.rbx0 = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #3: `post.rbx = post.rbx` tautology!
theorem bogus_rbx_post_tautology
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = post.rbx ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #4: `∀ addr, post.mem addr = post.mem addr` tautology!
theorem bogus_mem_tautology
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = post.mem addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #5: `post.rsp = init.rsp0 + 16#64` (wrong ABI return stack offset!)
theorem bogus_rsp_wrong_offset
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 16#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 16#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 856⟩

-- Bogus #6: `0 ≤ 856` instead of `post.maxStackUsed ≤ 856`!
theorem bogus_stack_lhs_zero
    (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 856 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (_hpre : mockPre init writable) :
    let _linkTable : Nat := 0
    let spec : BitVec 64 × Mem := (init.rax0, init.mem0)
    ∀ (_havoc : Nat → CallerSavedHavoc),
      ∃ (_steps : Nat) (post : CallLinkState),
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        0 ≤ 856 := by
  intro _linkTable spec _havoc
  exact ⟨0, mkPost init spec 8#64, rfl, rfl, fun _ => rfl, trivial,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le 856⟩
"#;

        let ndjson = compile_and_export_standalone_lean(
            &tc,
            &root.join("taut"),
            "KillEEqTautology",
            lean_src,
            &[
                "genuine_post_state",
                "bogus_rax_tautology",
                "bogus_rbx_init_tautology",
                "bogus_rbx_post_tautology",
                "bogus_mem_tautology",
                "bogus_rsp_wrong_offset",
                "bogus_stack_lhs_zero",
            ],
        );

        let make_spec = |thm_name: &str| ExpectedTheoremSpec::StructuredProp {
            name: thm_name.to_string(),
            expected_leading_foralls: vec![
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64MemSem.MemAbiInitState".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "List".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Nat".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "NobleMemSem.Mem".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "Eq".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::NatLeLowerBound {
                    expected_lhs_nat: 856,
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "X86_64CallLinkSem.StackMemDisjoint".to_string(),
                    required_consts: vec![],
                },
                ExpectedBinderSpec::AppHead {
                    head_const: "mockPre".to_string(),
                    required_consts: vec![],
                },
            ],
            expected_lets: vec![
                ExpectedLetSpec::RequiredConsts(vec![]),
                ExpectedLetSpec::RequiredConsts(vec![]),
            ],
            expected_inner_foralls: 1,
            expected_exists_count: 2,
            expected_body_head: None,
            expected_conjuncts: common_post_state_conjuncts(856, false),
            required_consts_anywhere: vec![],
        };

        // Positive control MUST pass under exact `common_post_state_conjuncts`!
        let ok = inspect_and_verify_export_ndjson(&ndjson, &[make_spec("genuine_post_state")], &[])
            .expect("genuine post-state theorem MUST pass exact Eq operand audit");
        assert_eq!(ok.verified_theorems, vec!["genuine_post_state".to_string()]);

        // EVERY bogus tautology / wrong-operand theorem MUST be rejected with E_RELEASE_THEOREM_TYPE_MISMATCH!
        for bogus in [
            "bogus_rax_tautology",
            "bogus_rbx_init_tautology",
            "bogus_rbx_post_tautology",
            "bogus_mem_tautology",
            "bogus_rsp_wrong_offset",
            "bogus_stack_lhs_zero",
        ] {
            let err = inspect_and_verify_export_ndjson(&ndjson, &[make_spec(bogus)], &[])
                .expect_err(&format!(
                    "bogus theorem `{bogus}` MUST be rejected fail-closed by ExportDag"
                ));
            assert_eq!(
                err.code, "E_RELEASE_THEOREM_TYPE_MISMATCH",
                "expected E_RELEASE_THEOREM_TYPE_MISMATCH for `{bogus}`, got {}: {}",
                err.code, err.message
            );
        }

        cleanup_dir(&root);
    }

    /// Strict unit negative controls for `parse_con_ron_verified_count`, `classify_con_ron_outcome`,
    /// and v2 `UntrustedReceipt::revalidate_against`.
    #[test]
    fn con_ron_parser_exit_codes_and_v2_receipt_revalidation_negative_controls() {
        use crate::pcc_elf::PINNED_CON_RON_435_SHA256;
        use crate::release::custody::LEGACY_DUAL_KERNEL_TRUST_MODEL;
        use crate::release::receipt::RELEASE_RECEIPT_SCHEMA;

        // 1. Strict `parse_con_ron_verified_count`: positive control + fail-closed negative controls!
        assert_eq!(
            parse_con_ron_verified_count("con-ron: accepted 42 declarations (--verified)\n", "")
                .expect("valid single verified verdict line must parse"),
            42
        );
        for (label, stdout, stderr) in [
            (
                "zero declarations",
                "con-ron: accepted 0 declarations (--verified)\n",
                "",
            ),
            (
                "leading zero count",
                "con-ron: accepted 01 declarations (--verified)\n",
                "",
            ),
            (
                "signed count",
                "con-ron: accepted +42 declarations (--verified)\n",
                "",
            ),
            (
                "trusted mode forbidden",
                "con-ron: accepted 42 declarations (--trusted)\n",
                "",
            ),
            (
                "duplicate verdict lines",
                "con-ron: accepted 42 declarations (--verified)\ncon-ron: accepted 42 declarations (--verified)\n",
                "",
            ),
            (
                "extra leading line",
                "con-ron: note\ncon-ron: accepted 42 declarations (--verified)\n",
                "",
            ),
            (
                "trailing blank line",
                "con-ron: accepted 42 declarations (--verified)\n\n",
                "",
            ),
            (
                "non-empty stderr diagnostic",
                "con-ron: accepted 42 declarations (--verified)\n",
                "con-ron: warning\n",
            ),
            (
                "whitespace-only stderr rejected fail-closed",
                "con-ron: accepted 42 declarations (--verified)\n",
                " \n",
            ),
            ("empty stdout", "", ""),
            ("malformed line", "accepted 42 declarations (--verified)\n", ""),
        ] {
            let err = parse_con_ron_verified_count(stdout, stderr)
                .expect_err(&format!("case `{label}` MUST fail closed"));
            assert_eq!(
                err.code, "E_RELEASE_CON_RON_FAILED",
                "case `{label}` returned wrong error code: {}",
                err.code
            );
        }

        // 2. Distinct fail-closed exit-code classification:
        //    exit 1 -> E_RELEASE_CON_RON_REJECTED
        //    exit 2 -> E_RELEASE_CON_RON_DECLINED
        //    exit 3 / other / signal -> E_RELEASE_CON_RON_FAILED
        let mk_out = |success: bool, exit_code: Option<i32>, stdout: &str, stderr: &str| {
            SubprocessOutcome {
                success,
                exit_code,
                elapsed_ms: 1,
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            }
        };
        assert_eq!(
            classify_con_ron_outcome(
                &mk_out(true, Some(0), "con-ron: accepted 17 declarations (--verified)\n", ""),
                "TestMod"
            )
            .expect("exit 0 verified"),
            17
        );
        assert_eq!(
            classify_con_ron_outcome(
                &mk_out(false, Some(1), "", "con-ron: rejected decl foo"),
                "TestMod"
            )
            .expect_err("exit 1")
            .code,
            "E_RELEASE_CON_RON_REJECTED"
        );
        assert_eq!(
            classify_con_ron_outcome(
                &mk_out(false, Some(2), "", "con-ron: declined inductive bar"),
                "TestMod"
            )
            .expect_err("exit 2")
            .code,
            "E_RELEASE_CON_RON_DECLINED"
        );
        assert_eq!(
            classify_con_ron_outcome(
                &mk_out(false, Some(3), "", "con-ron: malformed export"),
                "TestMod"
            )
            .expect_err("exit 3")
            .code,
            "E_RELEASE_CON_RON_FAILED"
        );
        assert_eq!(
            classify_con_ron_outcome(&mk_out(false, None, "", "killed"), "TestMod")
                .expect_err("signal termination")
                .code,
            "E_RELEASE_CON_RON_FAILED"
        );

        // 3. v2 `ReleaseReceipt` & `UntrustedReceipt::revalidate_against` negative controls!
        let ev = ReleaseEvidence::for_unit_test_with_subject(
            Subject::Leaf {
                fn_name: "fnv1a_hash_u8".to_string(),
                ssa_blake3: [0x11u8; 32],
                elf_text_blake3: [0x22u8; 32],
                stmt_blake3: [0x33u8; 32],
            },
            vec!["emittedBytes_eq_proved".to_string()],
        );
        let receipt = ReleaseReceipt::from_evidence(&ev);
        assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
        assert_eq!(receipt.schema(), "noble-pcc-release-receipt/v2");
        assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(receipt.con_ron_sha256(), PINNED_CON_RON_435_SHA256);
        assert!(receipt.con_ron_declarations_checked() > 0);

        let receipt_json = serde_json::to_string(&receipt).expect("serialize v2 receipt");
        let policy = ReleasePolicy::pinned_435();
        assert_eq!(policy.expected_con_ron_sha256, PINNED_CON_RON_435_SHA256);
        assert_eq!(policy.expected_trust_model, RELEASE_TRUST_MODEL);

        let untrusted: UntrustedReceipt =
            serde_json::from_str(&receipt_json).expect("parse v2 UntrustedReceipt");
        let reval = untrusted
            .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
            .expect("genuine v2 receipt must format-revalidate");
        assert!(!reval.is_live_replayed());
        assert_eq!(
            reval.con_ron_declarations_checked(),
            receipt.con_ron_declarations_checked()
        );

        // (a) v1 schema string rejected under v2 policy!
        let mut v1_schema_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        v1_schema_val["schema"] = serde_json::json!("noble-pcc-release-receipt/v1");
        let v1_schema_rec: UntrustedReceipt =
            serde_json::from_value(v1_schema_val).expect("parse");
        assert_eq!(
            v1_schema_rec
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect_err("v1 schema MUST be rejected under v2 policy")
                .code,
            "E_RELEASE_RECEIPT_SCHEMA"
        );

        // (b) Raw v1 JSON omitting `con_ron_*` fields rejected at deserialize (ZERO #[serde(default)]!)
        let mut missing_conron_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        let obj = missing_conron_val.as_object_mut().expect("object");
        obj.remove("con_ron_sha256");
        obj.remove("con_ron_declarations_checked");
        assert!(
            serde_json::from_value::<UntrustedReceipt>(missing_conron_val).is_err(),
            "UntrustedReceipt MUST fail closed when con_ron fields are absent"
        );

        // (c) Tampered `con_ron_sha256` rejected with E_RELEASE_RECEIPT_TOOLCHAIN_PIN!
        let mut bad_conron_sha_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        bad_conron_sha_val["con_ron_sha256"] = serde_json::json!("c".repeat(64));
        let bad_conron_sha: UntrustedReceipt =
            serde_json::from_value(bad_conron_sha_val).expect("parse");
        assert_eq!(
            bad_conron_sha
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect_err("tampered con_ron_sha256 MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_TOOLCHAIN_PIN"
        );

        // (d) `con_ron_declarations_checked == 0` rejected with E_RELEASE_RECEIPT_CON_RON_DECLS!
        let mut zero_decls_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        zero_decls_val["con_ron_declarations_checked"] = serde_json::json!(0usize);
        let zero_decls: UntrustedReceipt =
            serde_json::from_value(zero_decls_val).expect("parse");
        assert_eq!(
            zero_decls
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect_err("con_ron_declarations_checked == 0 MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_CON_RON_DECLS"
        );

        // (e) Tampering `con_ron_declarations_checked` to a different positive count breaks `receipt_blake3`!
        let mut bumped_decls_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        bumped_decls_val["con_ron_declarations_checked"] =
            serde_json::json!(receipt.con_ron_declarations_checked() + 1);
        let bumped_decls: UntrustedReceipt =
            serde_json::from_value(bumped_decls_val).expect("parse");
        assert_eq!(
            bumped_decls
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect_err("tampered con_ron_declarations_checked MUST fail digest verification")
                .code,
            "E_RELEASE_RECEIPT_TAMPERED"
        );

        // (f) Historical dual-kernel trust_model rejected under v2 triple-kernel policy!
        let mut dual_trust_val: serde_json::Value =
            serde_json::from_str(&receipt_json).expect("val");
        dual_trust_val["trust_model"] = serde_json::json!(LEGACY_DUAL_KERNEL_TRUST_MODEL);
        let dual_trust: UntrustedReceipt =
            serde_json::from_value(dual_trust_val).expect("parse");
        assert_eq!(
            dual_trust
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect_err("historical dual trust_model MUST be rejected under v2 policy")
                .code,
            "E_RELEASE_RECEIPT_TRUST_MODEL"
        );
    }

    fn parse_lean_hex_bytes_section(lean_src: &str, start_marker: &str) -> Vec<u8> {
        let start = lean_src
            .find(start_marker)
            .expect("find Lean byte chunks marker");
        let rest = &lean_src[start..];
        let mut bytes = Vec::new();
        let mut in_outer = false;
        let mut depth = 0i32;
        let chars = rest.as_bytes();
        let mut i = 0usize;
        while i < chars.len() {
            if chars[i] == b'[' {
                in_outer = true;
                depth += 1;
                i += 1;
                continue;
            }
            if chars[i] == b']' && in_outer {
                depth -= 1;
                if depth == 0 {
                    break;
                }
                i += 1;
                continue;
            }
            if in_outer && i + 3 < chars.len() && chars[i] == b'0' && chars[i + 1] == b'x' {
                let hex = std::str::from_utf8(&chars[i + 2..i + 4]).expect("utf8 hex");
                let b = u8::from_str_radix(hex, 16).expect("parse hex byte");
                bytes.push(b);
                i += 4;
                continue;
            }
            i += 1;
        }
        bytes
    }

    fn emit_slot_load_store_prologue(frame_bytes: u32) -> Vec<u8> {
        let mut out = Vec::with_capacity(40);
        out.push(0x53); // push rbx
        out.extend_from_slice(&[0x48, 0x81, 0xec]); // sub rsp, frame_bytes
        out.extend_from_slice(&frame_bytes.to_le_bytes());
        out.extend_from_slice(&[0x48, 0x89, 0xbc, 0x24, 0, 0, 0, 0]); // mov [rsp+0], rdi
        out.extend_from_slice(&[0x48, 0x89, 0xb4, 0x24, 8, 0, 0, 0]); // mov [rsp+8], rsi
        out.extend_from_slice(&[0x48, 0x89, 0x94, 0x24, 16, 0, 0, 0]); // mov [rsp+16], rdx
        out.extend_from_slice(&[0x48, 0x89, 0x8c, 0x24, 24, 0, 0, 0]); // mov [rsp+24], rcx
        out
    }

    fn emit_slot_epilogue(ret_slot: u32, frame_bytes: u32) -> Vec<u8> {
        let mut out = Vec::with_capacity(17);
        out.extend_from_slice(&[0x48, 0x8b, 0x84, 0x24]); // mov rax, [rsp + ret_slot*8]
        out.extend_from_slice(&(ret_slot * 8).to_le_bytes());
        out.extend_from_slice(&[0x48, 0x81, 0xc4]); // add rsp, frame_bytes
        out.extend_from_slice(&frame_bytes.to_le_bytes());
        out.push(0x5b); // pop rbx
        out.push(0xc3); // ret
        out
    }

    /// Live end-to-end triple-kernel `ReleaseChecker::certify` test across ALL FIVE families:
    /// 1. `Leaf` (`fnv1a_hash_u8`)
    /// 2. `Linked` (`linked_fnv1a_test` calling `fnv1a_hash_u8`)
    /// 3. `StoreWorld` (`sw_add_test`)
    /// 4. `StoreWorldConnectedNvme` (`os_nvme_queue.nssa` + exact 3,433 B `osNvmeQueueChunks`)
    /// 5. `StoreWorldRegalloc` (`regalloc_mask_test` 25 B register-allocated leaf)
    ///
    /// Confirms on EVERY family: `con_ron_declarations_checked > 0`,
    /// `nanoda_declarations_checked > 0`, `trust_model == RELEASE_TRUST_MODEL`,
    /// `schema == RELEASE_RECEIPT_SCHEMA`, and successful v2 `UntrustedReceipt::revalidate_against`.
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn live_triple_kernel_certify_all_five_families() {
        use noble_ssa::nssa_call_ir::{parse_nssa_call_fn, CalleeRegistry};
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

        use crate::pcc_elf::PINNED_CON_RON_435_SHA256;
        use crate::pcc_store_world_regalloc::{
            RegallocAllocMapInput, RegallocAllocSlotEntry, RegallocAllocSlotLoc,
            REGALLOC_ALLOC_MAP_SCHEMA,
        };
        use crate::release::receipt::RELEASE_RECEIPT_SCHEMA;

        let root = make_test_tmp("live_5_families");
        let proof_dir = repo_proof_dir();
        let tc = PinnedToolchain::verify(
            PinnedToolchain::pinned_for_test().lean_bin(),
            &LeanTrustOptions::default(),
        )
        .expect("pinned Lean 4.35.0 triple-kernel toolchain must verify on host");
        let policy = ReleasePolicy::pinned_435();

        // Populate a private warm cache dir with cold-compiled `.olean` closures ONCE so all 5
        // families run via compiled-in `ReleaseBasePin` without redundant base recompiles!
        // `StoreWorldConnectedNvme` (11 modules) and `StoreWorldRegalloc` (1 module) compile in
        // parallel, then `X86_64ContractSwapSem` compiles once atop the shared 9-module prefix;
        // every resulting `.olean` is cryptographically verified by `ReleaseBasePin` inside
        // `ReleaseChecker::certify`.
        let warm_cache = root.join("warm_cache");
        fs::create_dir_all(&warm_cache).expect("mkdir warm_cache");
        let (sw_nvme_built, regalloc_built) = std::thread::scope(|s| {
            let h_sw = s.spawn(|| {
                let snap = SourceSnapshot::materialize_approved_closure(
                    &root.join("snap_sw_nvme"),
                    ApprovedSourceClosure::StoreWorldConnectedNvme,
                    &proof_dir,
                )
                .expect("materialize StoreWorldConnectedNvme closure");
                AdmittedBaseClosure::compile_from_snapshot(
                    &tc,
                    &snap,
                    &root.join("work_sw_nvme"),
                    &root.join("staged_sw_nvme"),
                    ApprovedSourceClosure::StoreWorldConnectedNvme.ordered_modules(),
                    360_000,
                )
                .expect("cold compile StoreWorldConnectedNvme closure")
            });
            let h_ra = s.spawn(|| {
                let snap = SourceSnapshot::materialize_approved_closure(
                    &root.join("snap_regalloc"),
                    ApprovedSourceClosure::StoreWorldRegalloc,
                    &proof_dir,
                )
                .expect("materialize StoreWorldRegalloc closure");
                AdmittedBaseClosure::compile_from_snapshot(
                    &tc,
                    &snap,
                    &root.join("work_regalloc"),
                    &root.join("staged_regalloc"),
                    ApprovedSourceClosure::StoreWorldRegalloc.ordered_modules(),
                    360_000,
                )
                .expect("cold compile StoreWorldRegalloc closure")
            });
            (
                h_sw.join().expect("join sw_nvme base compile"),
                h_ra.join().expect("join regalloc base compile"),
            )
        });
        for m in ApprovedSourceClosure::StoreWorldConnectedNvme.ordered_modules() {
            fs::copy(
                sw_nvme_built.staged_base_dir().join(format!("{m}.olean")),
                warm_cache.join(format!("{m}.olean")),
            )
            .expect("copy sw_nvme olean into warm_cache");
        }
        for m in ApprovedSourceClosure::StoreWorldRegalloc.ordered_modules() {
            fs::copy(
                regalloc_built.staged_base_dir().join(format!("{m}.olean")),
                warm_cache.join(format!("{m}.olean")),
            )
            .expect("copy regalloc olean into warm_cache");
        }
        {
            let linked_snap = SourceSnapshot::materialize_approved_closure(
                &root.join("snap_linked"),
                ApprovedSourceClosure::Linked,
                &proof_dir,
            )
            .expect("materialize Linked closure");
            let swap_cwd = root.join("swap_cwd");
            let swap_home = root.join("swap_home");
            let swap_tmp = root.join("swap_tmp");
            for d in [&swap_cwd, &swap_home, &swap_tmp] {
                fs::create_dir_all(d).expect("mkdir swap dirs");
            }
            let swap_olean = warm_cache.join("X86_64ContractSwapSem.olean");
            let mut swap_cmd = Command::new(tc.lean_bin());
            swap_cmd
                .arg("-R")
                .arg(linked_snap.snapshot_dir())
                .arg("-o")
                .arg(&swap_olean)
                .arg(linked_snap.snapshot_dir().join("X86_64ContractSwapSem.lean"));
            let paths = [warm_cache.as_path()];
            apply_scrubbed_lean_env_with_paths(
                &mut swap_cmd,
                tc.lean_bin(),
                &swap_cwd,
                &swap_home,
                &swap_tmp,
                &paths,
            );
            let out = run_pinned_cmd_bounded(
                swap_cmd,
                360_000,
                "lean -o X86_64ContractSwapSem.olean",
                16 * 1024 * 1024,
                16 * 1024 * 1024,
            )
            .expect("spawn X86_64ContractSwapSem compile");
            assert!(
                out.success,
                "X86_64ContractSwapSem compile failed: {}\n{}",
                out.stdout, out.stderr
            );
        }

        let checker = ReleaseChecker::new(tc.clone(), 300_000, Some(warm_cache.clone()));
        let assert_triple_evidence = |label: &str, ev: &ReleaseEvidence| {
            eprintln!(
                "[triple-kernel PASS] {label}: nanoda_decls={} ({} ms), con_ron_decls={} ({} ms), paranoid={} ms, trust_model={}",
                ev.nanoda_declarations_checked(),
                ev.nanoda_ms(),
                ev.con_ron_declarations_checked(),
                ev.con_ron_ms(),
                ev.leanchecker_paranoid_ms(),
                ev.trust_model(),
            );
            assert_eq!(
                ev.trust_model(),
                RELEASE_TRUST_MODEL,
                "{label}: trust_model mismatch"
            );
            assert_eq!(
                ev.nanoda_stack_size_bytes(),
                RELEASE_NANODA_STACK_BYTES,
                "{label}: nanoda stack mismatch"
            );
            assert!(
                ev.nanoda_declarations_checked() > 0,
                "{label}: nanoda_declarations_checked must be > 0"
            );
            assert!(ev.con_ron_passed(), "{label}: con_ron_passed must be true");
            assert!(
                ev.con_ron_declarations_checked() > 0,
                "{label}: con_ron_declarations_checked must be > 0"
            );
            assert_eq!(
                ev.con_ron_sha256(),
                PINNED_CON_RON_435_SHA256,
                "{label}: con_ron_sha256 mismatch"
            );

            let receipt = ReleaseReceipt::from_evidence(ev);
            assert_eq!(
                receipt.schema(),
                RELEASE_RECEIPT_SCHEMA,
                "{label}: receipt schema must be v2"
            );
            assert_eq!(
                receipt.trust_model(),
                RELEASE_TRUST_MODEL,
                "{label}: receipt trust_model mismatch"
            );
            assert_eq!(
                receipt.con_ron_sha256(),
                PINNED_CON_RON_435_SHA256,
                "{label}: receipt con_ron_sha256 mismatch"
            );
            assert_eq!(
                receipt.con_ron_declarations_checked(),
                ev.con_ron_declarations_checked(),
                "{label}: receipt con_ron_declarations_checked mismatch"
            );

            let json = serde_json::to_string(&receipt).expect("serialize v2 receipt");
            let untrusted: UntrustedReceipt =
                serde_json::from_str(&json).expect("parse v2 UntrustedReceipt");
            let reval = untrusted
                .revalidate_against(&policy, *ev.artifact_blake3(), *ev.claim_id())
                .expect("v2 receipt revalidation must succeed");
            assert!(!reval.is_live_replayed());
            assert_eq!(
                reval.con_ron_declarations_checked(),
                ev.con_ron_declarations_checked()
            );
        };

        // ---- Bind all 5 families ----
        let fnv1a_bytes = hex_to_bytes(FNV1A_TEXT_HEX).expect("fnv1a bytes");
        let leaf_ob = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &fnv1a_bytes,
            &proof_dir,
        )
        .expect("bind leaf");

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let linked_parsed = parse_nssa_call_fn(
            "@pre readable_slice 0 1 1024\n\
             fn linked_fnv1a_test(buf.u8 %buf, %n: i64) -> i64 {\n\
               %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)\n\
               ret %h\n\
             }\n",
            &reg,
        )
        .expect("parse linked ssa");
        let mut linked_bytes = emit_slot_load_store_prologue(48);
        linked_bytes.extend_from_slice(&[0x48, 0x8b, 0xbc, 0x24, 0, 0, 0, 0]);
        linked_bytes.extend_from_slice(&[0x48, 0x8b, 0xb4, 0x24, 8, 0, 0, 0]);
        linked_bytes.push(0xe8);
        linked_bytes.extend_from_slice(&35i32.to_le_bytes());
        linked_bytes.extend_from_slice(&[0x48, 0x89, 0x84, 0x24, 32, 0, 0, 0]);
        linked_bytes.extend_from_slice(&emit_slot_epilogue(4, 48));
        let linked_caller_len = linked_bytes.len();
        assert_eq!(linked_caller_len, 86);
        linked_bytes.resize(96, 0xCC);
        linked_bytes.extend_from_slice(&fnv1a_bytes);
        let linked_ob = BoundObligation::for_linked(LinkedObligationInput {
            parsed: &linked_parsed,
            resolved_offsets: &[96],
            caller_len: linked_caller_len,
            linked_image_bytes: &linked_bytes,
            verified_callees_count: 1,
            caller_memory_effect: CalleeMemoryEffect::ReadOnly,
            caller_isa_required: IsaRequirement::BaselineX86_64,
            expected_static_stack_bytes: 64,
            export_lifted: false,
            admitted_callees: &[],
            proof_dir: &proof_dir,
        })
        .expect("bind linked");

        let sw_parsed = parse_store_world_ssa(
            "fn sw_add_test(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n\
               %r = i64.add %a, %b\n\
               ret %r\n\
             }\n",
            &reg,
        )
        .expect("parse store_world ssa");
        let mut sw_bytes = emit_slot_load_store_prologue(48);
        sw_bytes.extend_from_slice(&[0x48, 0x8b, 0x84, 0x24, 0, 0, 0, 0]);
        sw_bytes.extend_from_slice(&[0x48, 0x8b, 0x8c, 0x24, 8, 0, 0, 0]);
        sw_bytes.extend_from_slice(&[0x48, 0x01, 0xc8]);
        sw_bytes.extend_from_slice(&[0x48, 0x89, 0x84, 0x24, 32, 0, 0, 0]);
        sw_bytes.extend_from_slice(&emit_slot_epilogue(4, 48));
        let empty_sw_bindings = BTreeMap::new();
        let sw_ob = BoundObligation::for_store_world_ssa(StoreWorldSsaObligationInput {
            parsed: &sw_parsed,
            fn_name: "sw_add_test",
            caller_len: sw_bytes.len(),
            linked_image_bytes: &sw_bytes,
            verified_callees: &[],
            direct_sw_bindings: &empty_sw_bindings,
            sw_store: None,
            admitted_sw_oleans: &[],
            export_lifted: false,
            static_stack_bound_bytes: 56,
            proof_dir: &proof_dir,
        })
        .expect("bind store_world");

        let nvme_ssa_path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../kernels/os/os_nvme_queue.nssa");
        let nvme_ssa_src = fs::read_to_string(&nvme_ssa_path).expect("read os_nvme_queue.nssa");
        let nvme_parsed = parse_store_world_ssa(&nvme_ssa_src, &reg).expect("parse nvme ssa");
        let nvme_lean = fs::read_to_string(proof_dir.join("NobleNvmeConnectedE2E.lean"))
            .expect("read NobleNvmeConnectedE2E.lean");
        let nvme_bytes =
            parse_lean_hex_bytes_section(&nvme_lean, "def osNvmeQueueChunks : List (List UInt8) :=");
        assert_eq!(nvme_bytes.len(), 3433, "expected 3,433 B osNvmeQueueChunks");
        let nvme_ob = BoundObligation::for_store_world_connected_nvme(
            StoreWorldConnectedNvmeObligationInput {
                parsed: &nvme_parsed,
                fn_name: "os_nvme_queue_exec",
                extracted_bytes: &nvme_bytes,
                static_stack_bound_bytes: 856,
                proof_dir: &proof_dir,
            },
        )
        .expect("bind store_world_connected_nvme");

        let regalloc_parsed = parse_store_world_ssa(
            "fn regalloc_mask_test(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n\
               %c1f = const 31\n\
               %out = i64.and %a, %c1f\n\
               ret %out\n\
             }\n",
            &reg,
        )
        .expect("parse regalloc ssa");
        let alloc_map = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: regalloc_parsed.fn_name().to_string(),
            ssa_blake3: regalloc_parsed.ssa_blake3().to_string(),
            num_slots: regalloc_parsed.num_slots(),
            ret_slot: regalloc_parsed.ret_slot(),
            slot_locations: vec![
                RegallocAllocSlotEntry {
                    slot: 0,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: "r8".to_string(),
                    },
                },
                RegallocAllocSlotEntry {
                    slot: 1,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: "r9".to_string(),
                    },
                },
                RegallocAllocSlotEntry {
                    slot: 2,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: "r10".to_string(),
                    },
                },
                RegallocAllocSlotEntry {
                    slot: 3,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: "r11".to_string(),
                    },
                },
                RegallocAllocSlotEntry {
                    slot: 4,
                    location: RegallocAllocSlotLoc::Const { value: 31 },
                },
                RegallocAllocSlotEntry {
                    slot: 5,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: "rbx".to_string(),
                    },
                },
            ],
            callee_saved_pushed: vec!["rbx".to_string()],
            frame_bytes: 0,
            static_stack_bound_bytes: 8,
            reg_pool: ["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            regs_allocated: 5,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 1,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let alloc_map_raw = serde_json::to_vec(&alloc_map).expect("serialize alloc_map");
        let regalloc_bytes: Vec<u8> = vec![
            0x53, // push rbx
            0x49, 0x89, 0xf8, // mov r8, rdi
            0x49, 0x89, 0xf1, // mov r9, rsi
            0x49, 0x89, 0xd2, // mov r10, rdx
            0x49, 0x89, 0xcb, // mov r11, rcx
            0x4c, 0x89, 0xc3, // mov rbx, r8
            0x48, 0x83, 0xe3, 0x1f, // and rbx, 0x1f
            0x48, 0x89, 0xd8, // mov rax, rbx
            0x5b, // pop rbx
            0xc3, // ret
        ];
        let regalloc_ob = BoundObligation::for_store_world_regalloc(
            &regalloc_parsed,
            &alloc_map,
            &alloc_map_raw,
            &regalloc_bytes,
            &proof_dir,
        )
        .expect("bind store_world_regalloc");

        // ---- Run all 5 live triple-kernel certifications concurrently ----
        let (leaf_ev, linked_ev, sw_ev, nvme_ev, regalloc_ev) = std::thread::scope(|s| {
            let h_leaf = s.spawn(|| {
                checker
                    .certify(leaf_ob)
                    .expect("live Leaf triple-kernel certify must pass")
            });
            let h_linked = s.spawn(|| {
                checker
                    .certify(linked_ob)
                    .expect("live Linked triple-kernel certify must pass")
            });
            let h_sw = s.spawn(|| {
                checker
                    .certify(sw_ob)
                    .expect("live StoreWorld triple-kernel certify must pass")
            });
            let h_nvme = s.spawn(|| {
                checker
                    .certify(nvme_ob)
                    .expect("live StoreWorldConnectedNvme triple-kernel certify must pass")
            });
            let h_ra = s.spawn(|| {
                checker
                    .certify(regalloc_ob)
                    .expect("live StoreWorldRegalloc triple-kernel certify must pass")
            });
            (
                h_leaf.join().expect("join Leaf"),
                h_linked.join().expect("join Linked"),
                h_sw.join().expect("join StoreWorld"),
                h_nvme.join().expect("join StoreWorldConnectedNvme"),
                h_ra.join().expect("join StoreWorldRegalloc"),
            )
        });

        assert_triple_evidence("Leaf", &leaf_ev);
        assert_triple_evidence("Linked", &linked_ev);
        assert_triple_evidence("StoreWorld", &sw_ev);
        assert_triple_evidence("StoreWorldConnectedNvme", &nvme_ev);
        assert_eq!(
            nvme_ev.connected_composition_theorem(),
            Some(CONNECTED_NVME_E2E_THEOREM)
        );
        assert_triple_evidence("StoreWorldRegalloc", &regalloc_ev);

        cleanup_dir(&root);
    }
}
