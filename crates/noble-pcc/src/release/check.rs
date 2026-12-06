#![forbid(unsafe_code)]
//! Release Verification Gate: closed `Subject`, private-constructor `ReleaseEvidence`,
//! unconvertible `DevDiagnostic`, and `evaluate_release_gate`.

use std::collections::BTreeSet;

use crate::pcc_elf::{LeanTrustOptions, PINNED_LEAN_435_BINARY_SHA256};

use super::custody::{
    AdmittedBaseClosure, PinnedToolchain, ReleaseDenial, SourceSnapshot, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};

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
    StoreWorldRegalloc {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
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
            Self::Leaf { .. } => "leaf",
            Self::Linked { .. } => "linked",
            Self::StoreWorld { .. } => "store_world",
            Self::StoreWorldRegalloc { .. } => "store_world_regalloc",
            Self::TransitionSpec { .. } => "transition_spec",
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
            Self::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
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

/// Raw dual-kernel check observations evaluated by `evaluate_release_gate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualKernelObservation {
    pub lean_exit_ok: bool,
    pub nanoda_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub nanoda_declarations_checked: usize,
    pub leanchecker_paranoid_passed: bool,
    pub export_blake3: [u8; 32],
    pub axioms: Vec<String>,
}

/// Private-constructor proof witness that ALL release custody & dual-kernel gates passed.
///
/// - NO `Deserialize`
/// - NO `Default`
/// - NO public constructor (minted ONLY by `evaluate_release_gate`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_sha256: String,
    export_blake3: [u8; 32],
    axioms: Vec<String>,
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

    pub fn leanchecker_paranoid_sha256(&self) -> &str {
        &self.leanchecker_paranoid_sha256
    }

    pub fn export_blake3(&self) -> &[u8; 32] {
        &self.export_blake3
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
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

/// Evaluate ALL release custody + dual-kernel + pure-axiom gates with exhaustive field matching
/// (ZERO `..` wildcards). This is the ONLY constructor of `ReleaseEvidence`.
pub fn evaluate_release_gate(
    toolchain: &PinnedToolchain,
    source_snapshot: &SourceSnapshot,
    base_closure: &AdmittedBaseClosure,
    subject: Subject,
    obs: &DualKernelObservation,
) -> Result<ReleaseEvidence, ReleaseDenial> {
    let DualKernelObservation {
        lean_exit_ok,
        nanoda_passed,
        nanoda_stack_size_bytes,
        nanoda_declarations_checked,
        leanchecker_paranoid_passed,
        export_blake3,
        ref axioms,
    } = *obs;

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
    if !leanchecker_paranoid_passed {
        return Err(ReleaseDenial::new(
            "E_RELEASE_PARANOID_FAILED",
            "independent leanchecker-paranoid --fresh check did not pass",
        ));
    }

    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for ax in axioms {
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

    let artifact_blake3 = subject.artifact_blake3();
    let claim_id = subject.claim_id(source_snapshot.source_closure_blake3());

    Ok(ReleaseEvidence {
        subject,
        artifact_blake3,
        claim_id,
        source_closure_blake3: *source_snapshot.source_closure_blake3(),
        base_closure_blake3: *base_closure.base_closure_blake3(),
        lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
        libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
        leanexport_sha256: toolchain.leanexport_sha256().to_string(),
        nanoda_sha256: toolchain.nanoda_sha256().to_string(),
        nanoda_stack_size_bytes,
        leanchecker_paranoid_sha256: toolchain.leanchecker_paranoid_sha256().to_string(),
        export_blake3,
        axioms: canonical_axioms,
        trust_model: RELEASE_TRUST_MODEL,
    })
}
