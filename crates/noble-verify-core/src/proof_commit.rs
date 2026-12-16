#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Proof-Carrying Commit Chain & Offline Triple-Kernel Gate
//! (`mantle.vcs.proof-commit.v1`, `noble-verify-core::proof_commit`).
//!
//! Security & Proof Boundaries (Noble Scope Card Invariant):
//! - **Untrusted automation NEVER enters the TCB**: `bv_decide`, LLM tactic search, and
//!   Egglog lowering are recorded strictly as non-TCB provenance (`claimed_in_tcb == false`).
//!   A derivation succeeds IF AND ONLY IF all 3 independent offline Lean 4.35 kernels
//!   (`nanoda_bin`, `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`) report
//!   [`KernelReplayStatus::Verified`] with `sorry_count == 0` and `offline_sandbox == true`
//!   alongside a passing `verify-verus.sh` gate.
//! - **Package/LMS authentication != Theorem replay attestation**: [`PackageLmsAuthDigest`]
//!   and [`ProofAttestationDigest`] are distinct Rust types AND distinct domain-separated
//!   digests that are explicitly linked by `mantle-vcs` `derivation_id` without ever being
//!   conflated.
//! - **Unrepresentable broken commits**: [`ProofCommitVerdict`] has private fields and ZERO
//!   `Deserialize`; it can ONLY be minted by [`verify_proof_commit_derivation`].

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::pqc_lms::encode_hex;

/// Canonical schema identifier for `mantle-vcs` Proof-Carrying Commit derivations.
pub const PROOF_COMMIT_SCHEMA_V1: &str = "mantle.vcs.proof-commit.v1";

/// Domain separator for canonical `mantle-vcs` proof-commit `derivation_id` (`drv_id`).
pub const PROOF_COMMIT_DERIVATION_DIGEST_DOMAIN_V1: &str =
    "mantle-vcs-proof-commit-derivation/v1";

/// Domain separator for canonical 3/3 offline theorem replay `proof_attestation_digest`.
/// Strictly excludes package hash / LMS-HSS signature bytes (Scope Card invariant).
pub const PROOF_COMMIT_ATTESTATION_DIGEST_DOMAIN_V1: &str =
    "mantle-vcs-proof-commit-attestation/v1";

/// Domain separator for canonical verified `tree_id` committed ONLY on 3/3 kernel pass.
pub const PROOF_COMMIT_TREE_ID_DOMAIN_V1: &str = "mantle-vcs-verified-tree-id/v1";

/// Exact pinned Lean 4.35 release string required for all 3 offline replay kernels.
pub const PROOF_COMMIT_LEAN_TOOLCHAIN_PIN: &str = "lean-4.35.0";

/// Mandatory strict 8 MiB stack limit (`ulimit -s 8192`) required for `nanoda_bin`.
pub const PROOF_COMMIT_NANODA_STACK_SIZE_BYTES: u64 = 8_388_608;

/// Hard upper bound on non-TCB untrusted automation provenance entries per commit.
pub const MAX_UNTRUSTED_AUTOMATION_RECORDS: usize = 64;

/// Denial code: unsupported `schema` (must be `"mantle.vcs.proof-commit.v1"`).
pub const E_PROOF_COMMIT_UNSUPPORTED_SCHEMA: &str = "E_PROOF_COMMIT_UNSUPPORTED_SCHEMA";
/// Denial code: malformed lowercase 64-hex BLAKE3 digest.
pub const E_PROOF_COMMIT_INVALID_DIGEST: &str = "E_PROOF_COMMIT_INVALID_DIGEST";
/// Denial code: Scope Card violation — package/LMS auth digest conflated with theorem replay attestation.
pub const E_PROOF_COMMIT_DIGEST_CONFLATION: &str = "E_PROOF_COMMIT_DIGEST_CONFLATION";
/// Denial code: one or more of the 3 mandatory offline Lean 4.35 kernels is missing.
pub const E_PROOF_COMMIT_MISSING_KERNEL: &str = "E_PROOF_COMMIT_MISSING_KERNEL";
/// Denial code: duplicate kernel receipt submitted in `TripleKernelBundle`.
pub const E_PROOF_COMMIT_DUPLICATE_KERNEL: &str = "E_PROOF_COMMIT_DUPLICATE_KERNEL";
/// Denial code: an offline kernel reported failure, timeout, error, or zero verified declarations.
pub const E_PROOF_COMMIT_KERNEL_FAILED: &str = "E_PROOF_COMMIT_KERNEL_FAILED";
/// Denial code: kernel reported `sorry_count > 0` (broken/incomplete proof forbidden).
pub const E_PROOF_COMMIT_SORRY_FORBIDDEN: &str = "E_PROOF_COMMIT_SORRY_FORBIDDEN";
/// Denial code: kernel replay did not execute inside an `--offline` Mantle sandbox.
pub const E_PROOF_COMMIT_NON_OFFLINE_SANDBOX: &str = "E_PROOF_COMMIT_NON_OFFLINE_SANDBOX";
/// Denial code: kernel receipt `export_blake3` disagrees with derivation `leanexport_blake3` or toolchain != Lean 4.35.
pub const E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH: &str = "E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH";
/// Denial code: kernel invocation flags do not match mandatory verified/fresh flags.
pub const E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION: &str = "E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION";
/// Denial code: untrusted proof automation (`bv_decide`, LLM tactic search, Egglog) attempted to enter TCB.
pub const E_PROOF_COMMIT_TCB_AUTOMATION_TAINT: &str = "E_PROOF_COMMIT_TCB_AUTOMATION_TAINT";
/// Denial code: `verify-verus.sh` offline sandbox gate did not pass.
pub const E_PROOF_COMMIT_VERUS_GATE_FAILED: &str = "E_PROOF_COMMIT_VERUS_GATE_FAILED";
/// Denial code: declared `proof_attestation_digest` disagrees with canonical recomputed digest.
pub const E_PROOF_COMMIT_ATTESTATION_MISMATCH: &str = "E_PROOF_COMMIT_ATTESTATION_MISMATCH";
/// Denial code: declared `derivation_id` disagrees with canonical recomputed digest.
pub const E_PROOF_COMMIT_DERIVATION_ID_MISMATCH: &str = "E_PROOF_COMMIT_DERIVATION_ID_MISMATCH";
/// Denial code: declared `verified_tree_id` disagrees with canonical recomputed digest.
pub const E_PROOF_COMMIT_TREE_ID_MISMATCH: &str = "E_PROOF_COMMIT_TREE_ID_MISMATCH";
/// Denial code: too many non-TCB untrusted automation provenance entries.
pub const E_PROOF_COMMIT_TOO_MANY_AUTOMATION_RECORDS: &str =
    "E_PROOF_COMMIT_TOO_MANY_AUTOMATION_RECORDS";
/// Denial code: `nanoda_bin` receipt violated the mandatory 8 MiB (`8_388_608` B) stack limit.
pub const E_PROOF_COMMIT_NANODA_STACK_MISMATCH: &str = "E_PROOF_COMMIT_NANODA_STACK_MISMATCH";
/// Denial code: kernel receipt `kernel_binary_blake3` is all-zero or disagrees with caller pin.
pub const E_PROOF_COMMIT_KERNEL_PIN_MISMATCH: &str = "E_PROOF_COMMIT_KERNEL_PIN_MISMATCH";

/// Fail-closed error returned by proof-commit validation and triple-kernel verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCommitError {
    pub code: &'static str,
    pub message: String,
}

impl ProofCommitError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ProofCommitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for ProofCommitError {}

/// Validate strict lowercase 64-hex BLAKE3 digest syntax.
pub fn validate_proof_commit_hex64(value: &str, field_name: &str) -> Result<(), ProofCommitError> {
    if value.len() != 64 {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_INVALID_DIGEST,
            format!("{field_name} must be 64 lowercase hex chars, got length {}", value.len()),
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_INVALID_DIGEST,
            format!("{field_name} contains non-lowercase-hex characters"),
        ));
    }
    Ok(())
}

fn is_valid_lean_435_version(version: &str) -> bool {
    version == PROOF_COMMIT_LEAN_TOOLCHAIN_PIN
}

fn is_all_zero_hex64(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| b == b'0')
}

fn ct_str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in ab.iter().zip(bb.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// Distinct newtype for `.npkg` package hash / LMS-HSS cryptographic authentication digest.
///
/// Preserves Noble's Scope Card invariant: package/LMS authentication is NEVER conflated
/// with theorem replay attestation ([`ProofAttestationDigest`]).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageLmsAuthDigest(String);

impl PackageLmsAuthDigest {
    /// Construct a validated lowercase 64-hex [`PackageLmsAuthDigest`].
    pub fn new(hex: impl Into<String>) -> Result<Self, ProofCommitError> {
        let s = hex.into();
        validate_proof_commit_hex64(&s, "package_lms_auth_digest")?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Distinct newtype for 3/3 offline Lean 4.35 theorem replay attestation digest.
///
/// Preserves Noble's Scope Card invariant: theorem replay attestation is NEVER conflated
/// with package hash / LMS-HSS authentication ([`PackageLmsAuthDigest`]).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofAttestationDigest(String);

impl ProofAttestationDigest {
    /// Construct a validated lowercase 64-hex [`ProofAttestationDigest`].
    pub fn new(hex: impl Into<String>) -> Result<Self, ProofCommitError> {
        let s = hex.into();
        validate_proof_commit_hex64(&s, "proof_attestation_digest")?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Closed enumeration of the 3 independent offline Lean 4.35 proof kernels required
/// before `tree_id` publication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OfflineKernelName {
    /// Independent Rust/C Lean 4 export checker (`nanoda_bin`).
    NanodaBin,
    /// Single-threaded verified Lean 4 kernel checker (`con-ron --verified --jobs=1`).
    ConRon,
    /// Fresh-environment paranoid Lean 4 kernel checker (`leanchecker-paranoid --fresh`).
    LeancheckerParanoid,
}

impl OfflineKernelName {
    /// All 3 mandatory kernels in canonical deterministic order.
    pub const ALL: [Self; 3] = [Self::NanodaBin, Self::ConRon, Self::LeancheckerParanoid];

    /// Canonical kernel identifier string.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NanodaBin => "nanoda_bin",
            Self::ConRon => "con-ron",
            Self::LeancheckerParanoid => "leanchecker-paranoid",
        }
    }

    /// Required hardened CLI invocation string for this kernel inside the offline Mantle sandbox.
    #[must_use]
    pub const fn required_invocation(self) -> &'static str {
        match self {
            Self::NanodaBin => "nanoda_bin",
            Self::ConRon => "con-ron --verified --jobs=1",
            Self::LeancheckerParanoid => "leanchecker-paranoid --fresh",
        }
    }
}

/// Closed verification outcome reported by an offline Lean 4.35 kernel replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KernelReplayStatus {
    /// Kernel accepted every declaration with zero errors.
    Verified,
    /// Kernel rejected a proof term, axiom, or type mismatch.
    Rejected,
    /// Kernel exceeded sandbox fuel or wall-clock limit.
    TimedOut,
    /// Kernel crashed or failed to parse the export artifact.
    InternalError,
}

impl KernelReplayStatus {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Rejected => "rejected",
            Self::TimedOut => "timed_out",
            Self::InternalError => "internal_error",
        }
    }
}

/// Replay receipt emitted by one of the 3 independent offline Lean 4.35 kernels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelReplayReceipt {
    /// Which of the 3 mandatory offline kernels produced this receipt.
    pub kernel: OfflineKernelName,
    /// Exact invocation line (must match `kernel.required_invocation()`).
    pub invocation: String,
    /// Exact pinned Lean toolchain release string (must be `"lean-4.35.0"`).
    pub lean_version: String,
    /// Closed replay status (must be [`KernelReplayStatus::Verified`]).
    pub status: KernelReplayStatus,
    /// Count of `sorry` / `sorryAx` occurrences (must be strictly `0`).
    pub sorry_count: u32,
    /// Whether the kernel executed inside an `--offline` Mantle sandbox (`true` required).
    pub offline_sandbox: bool,
    /// Lowercase 64-hex BLAKE3 digest of the replayed `.olean` / `leanexport` artifact.
    pub export_blake3: String,
    /// Lowercase 64-hex BLAKE3 digest of the pinned kernel executable binary (non-zero).
    pub kernel_binary_blake3: String,
    /// Number of checked declarations in the export (`> 0` required).
    pub verified_decl_count: u64,
    /// Strict `nanoda_bin` stack limit in bytes (must be `8_388_608` for `NanodaBin`, `0` otherwise).
    pub nanoda_stack_size_bytes: u64,
}

impl KernelReplayReceipt {
    /// Convenience constructor for a clean, passing offline Lean 4.35 kernel receipt.
    #[must_use]
    pub fn verified_offline(
        kernel: OfflineKernelName,
        export_blake3: impl Into<String>,
        kernel_binary_blake3: impl Into<String>,
        verified_decl_count: u64,
    ) -> Self {
        let nanoda_stack_size_bytes = match kernel {
            OfflineKernelName::NanodaBin => PROOF_COMMIT_NANODA_STACK_SIZE_BYTES,
            OfflineKernelName::ConRon | OfflineKernelName::LeancheckerParanoid => 0,
        };
        Self {
            kernel,
            invocation: kernel.required_invocation().to_string(),
            lean_version: PROOF_COMMIT_LEAN_TOOLCHAIN_PIN.to_string(),
            status: KernelReplayStatus::Verified,
            sorry_count: 0,
            offline_sandbox: true,
            export_blake3: export_blake3.into(),
            kernel_binary_blake3: kernel_binary_blake3.into(),
            verified_decl_count,
            nanoda_stack_size_bytes,
        }
    }
}

/// Caller-supplied explicit non-zero BLAKE3 pins for the 3 independent offline Lean 4.35
/// kernel binaries required by [`verify_proof_commit_derivation_pinned`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedKernelBinaries {
    pub nanoda_bin_blake3: String,
    pub con_ron_blake3: String,
    pub leanchecker_paranoid_blake3: String,
}

impl PinnedKernelBinaries {
    fn expected_for(&self, kernel: OfflineKernelName) -> &str {
        match kernel {
            OfflineKernelName::NanodaBin => &self.nanoda_bin_blake3,
            OfflineKernelName::ConRon => &self.con_ron_blake3,
            OfflineKernelName::LeancheckerParanoid => &self.leanchecker_paranoid_blake3,
        }
    }

    fn validate(&self) -> Result<(), ProofCommitError> {
        let Self {
            nanoda_bin_blake3,
            con_ron_blake3,
            leanchecker_paranoid_blake3,
        } = self;
        for (label, hex) in [
            ("pinned_kernels.nanoda_bin_blake3", nanoda_bin_blake3.as_str()),
            ("pinned_kernels.con_ron_blake3", con_ron_blake3.as_str()),
            (
                "pinned_kernels.leanchecker_paranoid_blake3",
                leanchecker_paranoid_blake3.as_str(),
            ),
        ] {
            validate_proof_commit_hex64(hex, label)?;
            if is_all_zero_hex64(hex) {
                return Err(ProofCommitError::new(
                    E_PROOF_COMMIT_KERNEL_PIN_MISMATCH,
                    format!("{label} must not be all-zero"),
                ));
            }
        }
        Ok(())
    }
}

/// Collection of offline kernel replay receipts submitted to the triple-kernel gate.
///
/// Storing a `Vec` allows hostile/partial inputs (e.g., 2-of-3 kernels or duplicate
/// kernels) to be explicitly tested and rejected fail-closed by [`verify_proof_commit_derivation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TripleKernelBundle {
    pub receipts: Vec<KernelReplayReceipt>,
}

impl TripleKernelBundle {
    /// Construct a full 3-kernel bundle from the 3 independent offline kernel receipts.
    #[must_use]
    pub fn new(
        nanoda: KernelReplayReceipt,
        con_ron: KernelReplayReceipt,
        leanchecker: KernelReplayReceipt,
    ) -> Self {
        Self {
            receipts: alloc::vec![nanoda, con_ron, leanchecker],
        }
    }

    /// Construct a bundle from an arbitrary list of receipts (validated fail-closed at verification).
    #[must_use]
    pub fn from_receipts(receipts: Vec<KernelReplayReceipt>) -> Self {
        Self { receipts }
    }

    /// Extract the 3 mandatory receipts in canonical order `[NanodaBin, ConRon, LeancheckerParanoid]`,
    /// failing closed on any duplicate or missing kernel.
    pub fn canonical_receipts(&self) -> Result<[&KernelReplayReceipt; 3], ProofCommitError> {
        let mut nanoda: Option<&KernelReplayReceipt> = None;
        let mut con_ron: Option<&KernelReplayReceipt> = None;
        let mut leanchecker: Option<&KernelReplayReceipt> = None;

        for receipt in &self.receipts {
            let slot = match receipt.kernel {
                OfflineKernelName::NanodaBin => &mut nanoda,
                OfflineKernelName::ConRon => &mut con_ron,
                OfflineKernelName::LeancheckerParanoid => &mut leanchecker,
            };
            if slot.is_some() {
                return Err(ProofCommitError::new(
                    E_PROOF_COMMIT_DUPLICATE_KERNEL,
                    format!(
                        "duplicate offline kernel receipt for `{}`",
                        receipt.kernel.as_str()
                    ),
                ));
            }
            *slot = Some(receipt);
        }

        let r_nanoda = nanoda.ok_or_else(|| {
            ProofCommitError::new(
                E_PROOF_COMMIT_MISSING_KERNEL,
                "missing required offline kernel receipt `nanoda_bin`",
            )
        })?;
        let r_con_ron = con_ron.ok_or_else(|| {
            ProofCommitError::new(
                E_PROOF_COMMIT_MISSING_KERNEL,
                "missing required offline kernel receipt `con-ron`",
            )
        })?;
        let r_leanchecker = leanchecker.ok_or_else(|| {
            ProofCommitError::new(
                E_PROOF_COMMIT_MISSING_KERNEL,
                "missing required offline kernel receipt `leanchecker-paranoid`",
            )
        })?;

        Ok([r_nanoda, r_con_ron, r_leanchecker])
    }
}

/// Closed enumeration of untrusted proof-synthesis / automation tools that operate strictly
/// OUTSIDE the Trusted Computing Base (TCB).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UntrustedAutomationKind {
    /// Bit-blasting / SAT tactic (`bv_decide`) — untrusted synthesis only.
    BvDecide,
    /// LLM-guided tactic search — untrusted synthesis only.
    LlmTacticSearch,
    /// Egglog e-graph lowering / rewrite search — untrusted synthesis only.
    EgglogLowering,
    /// Human-authored Lean tactic script — still untrusted until replayed by 3/3 kernels.
    ManualLeanTactic,
}

impl UntrustedAutomationKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BvDecide => "bv_decide",
            Self::LlmTacticSearch => "llm_tactic_search",
            Self::EgglogLowering => "egglog_lowering",
            Self::ManualLeanTactic => "manual_lean_tactic",
        }
    }
}

/// Non-TCB provenance record for untrusted proof automation.
///
/// `claimed_in_tcb` MUST ALWAYS be `false`; any derivation attempting to promote untrusted
/// automation into the TCB is rejected fail-closed with [`E_PROOF_COMMIT_TCB_AUTOMATION_TAINT`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedAutomationProvenance {
    pub kind: UntrustedAutomationKind,
    /// Lowercase 64-hex BLAKE3 digest of the untrusted automation recipe/trace.
    pub recipe_blake3: String,
    /// Must strictly be `false`: untrusted automation NEVER enters the TCB.
    pub claimed_in_tcb: bool,
}

impl UntrustedAutomationProvenance {
    /// Construct a clean non-TCB provenance record (`claimed_in_tcb = false`).
    pub fn non_tcb(
        kind: UntrustedAutomationKind,
        recipe_blake3: impl Into<String>,
    ) -> Result<Self, ProofCommitError> {
        let recipe = recipe_blake3.into();
        validate_proof_commit_hex64(&recipe, "untrusted_automation.recipe_blake3")?;
        Ok(Self {
            kind,
            recipe_blake3: recipe,
            claimed_in_tcb: false,
        })
    }
}

/// Inputs required to construct a canonical, self-consistent [`ProofCommitDerivationV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCommitBuildInputs {
    pub parent_verified_tree_id: String,
    pub code_recipe_blake3: String,
    pub vermilion_tactic_recipe_blake3: String,
    pub candidate_tree_blake3: String,
    pub leanexport_blake3: String,
    pub verus_verified: bool,
    pub verus_receipt_blake3: String,
    pub untrusted_automation: Vec<UntrustedAutomationProvenance>,
    pub triple_kernel_bundle: TripleKernelBundle,
    pub package_lms_auth_digest: PackageLmsAuthDigest,
}

/// `mantle.vcs.proof-commit.v1` joint code + `vermilion` proof-tactic commit derivation.
///
/// Explicitly separates [`PackageLmsAuthDigest`] (package hash / LMS-HSS auth) from
/// [`ProofAttestationDigest`] (3/3 offline theorem replay attestation) while binding both
/// into the canonical `derivation_id` (`drv_id`) and gating `verified_tree_id` publication
/// strictly on 3/3 offline Lean 4.35 kernel verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCommitDerivationV1 {
    /// Must equal [`PROOF_COMMIT_SCHEMA_V1`] (`"mantle.vcs.proof-commit.v1"`).
    pub schema: String,
    /// Lowercase 64-hex BLAKE3 digest of the parent verified tree.
    pub parent_verified_tree_id: String,
    /// Lowercase 64-hex BLAKE3 digest of the Rust/Noble code edit recipe.
    pub code_recipe_blake3: String,
    /// Lowercase 64-hex BLAKE3 digest of the `vermilion` Lean 4 proof-tactic recipe.
    pub vermilion_tactic_recipe_blake3: String,
    /// Lowercase 64-hex BLAKE3 digest of the materialized candidate source + Lean twin tree.
    pub candidate_tree_blake3: String,
    /// Lowercase 64-hex BLAKE3 digest of the exported `.olean` / `leanexport` proof artifact.
    pub leanexport_blake3: String,
    /// Whether `verify-verus.sh` passed inside the offline Mantle sandbox (`true` required).
    pub verus_verified: bool,
    /// Lowercase 64-hex BLAKE3 digest of the `verify-verus.sh` receipt.
    pub verus_receipt_blake3: String,
    /// Strictly non-TCB provenance records for untrusted proof automation.
    pub untrusted_automation: Vec<UntrustedAutomationProvenance>,
    /// Mandatory 3/3 offline Lean 4.35 independent kernel replay bundle.
    pub triple_kernel_bundle: TripleKernelBundle,
    /// Package hash / LMS-HSS authentication digest (NEVER conflated with theorem replay!).
    pub package_lms_auth_digest: PackageLmsAuthDigest,
    /// Canonical domain-separated 3/3 theorem replay attestation digest.
    pub proof_attestation_digest: ProofAttestationDigest,
    /// Canonical `mantle-vcs` derivation ID (`drv_id`, lowercase 64-hex BLAKE3).
    pub derivation_id: String,
    /// Canonical verified `tree_id` committed ONLY when all 3 offline kernels pass.
    pub verified_tree_id: String,
}

impl ProofCommitDerivationV1 {
    /// Construct a canonical [`ProofCommitDerivationV1`], compute its `proof_attestation_digest`,
    /// `derivation_id`, and `verified_tree_id`, and verify every TCB invariant fail-closed.
    pub fn build(inputs: ProofCommitBuildInputs) -> Result<Self, ProofCommitError> {
        let ProofCommitBuildInputs {
            parent_verified_tree_id,
            code_recipe_blake3,
            vermilion_tactic_recipe_blake3,
            candidate_tree_blake3,
            leanexport_blake3,
            verus_verified,
            verus_receipt_blake3,
            untrusted_automation,
            triple_kernel_bundle,
            package_lms_auth_digest,
        } = inputs;

        let placeholder_att = ProofAttestationDigest("0".repeat(64));
        let mut drv = Self {
            schema: PROOF_COMMIT_SCHEMA_V1.to_string(),
            parent_verified_tree_id,
            code_recipe_blake3,
            vermilion_tactic_recipe_blake3,
            candidate_tree_blake3,
            leanexport_blake3,
            verus_verified,
            verus_receipt_blake3,
            untrusted_automation,
            triple_kernel_bundle,
            package_lms_auth_digest,
            proof_attestation_digest: placeholder_att,
            derivation_id: String::new(),
            verified_tree_id: String::new(),
        };

        drv.proof_attestation_digest = drv.recompute_proof_attestation_digest()?;
        drv.derivation_id = drv.recompute_derivation_id()?;
        drv.verified_tree_id = drv.recompute_verified_tree_id()?;
        let _verdict = verify_proof_commit_derivation(&drv)?;
        Ok(drv)
    }

    /// Recompute the canonical 3/3 offline theorem replay `proof_attestation_digest`.
    ///
    /// Strictly excludes `package_lms_auth_digest` so theorem replay attestation remains
    /// cryptographically independent of `.npkg` packaging and LMS/HSS signing.
    pub fn recompute_proof_attestation_digest(
        &self,
    ) -> Result<ProofAttestationDigest, ProofCommitError> {
        let canonical = self.triple_kernel_bundle.canonical_receipts()?;
        let mut h = blake3::Hasher::new();
        hash_len_prefixed_str(&mut h, PROOF_COMMIT_ATTESTATION_DIGEST_DOMAIN_V1);
        hash_len_prefixed_str(&mut h, &self.schema);
        hash_len_prefixed_str(&mut h, &self.leanexport_blake3);
        hash_len_prefixed_str(&mut h, &self.verus_receipt_blake3);
        h.update(&[u8::from(self.verus_verified)]);
        for receipt in canonical {
            let KernelReplayReceipt {
                kernel,
                invocation,
                lean_version,
                status,
                sorry_count,
                offline_sandbox,
                export_blake3,
                kernel_binary_blake3,
                verified_decl_count,
                nanoda_stack_size_bytes,
            } = receipt;
            hash_len_prefixed_str(&mut h, kernel.as_str());
            hash_len_prefixed_str(&mut h, invocation);
            hash_len_prefixed_str(&mut h, lean_version);
            hash_len_prefixed_str(&mut h, status.as_str());
            h.update(&sorry_count.to_le_bytes());
            h.update(&[u8::from(*offline_sandbox)]);
            hash_len_prefixed_str(&mut h, export_blake3);
            hash_len_prefixed_str(&mut h, kernel_binary_blake3);
            h.update(&verified_decl_count.to_le_bytes());
            h.update(&nanoda_stack_size_bytes.to_le_bytes());
        }
        let hex = encode_hex(h.finalize().as_bytes());
        ProofAttestationDigest::new(hex)
    }

    /// Recompute the canonical `mantle-vcs` derivation ID (`drv_id`), linking
    /// `proof_attestation_digest` and `package_lms_auth_digest` under explicit distinct tags.
    pub fn recompute_derivation_id(&self) -> Result<String, ProofCommitError> {
        let Self {
            schema,
            parent_verified_tree_id,
            code_recipe_blake3,
            vermilion_tactic_recipe_blake3,
            candidate_tree_blake3,
            leanexport_blake3,
            verus_verified,
            verus_receipt_blake3,
            untrusted_automation,
            triple_kernel_bundle: _,
            package_lms_auth_digest,
            proof_attestation_digest,
            derivation_id: _,
            verified_tree_id: _,
        } = self;

        let mut h = blake3::Hasher::new();
        hash_len_prefixed_str(&mut h, PROOF_COMMIT_DERIVATION_DIGEST_DOMAIN_V1);
        hash_len_prefixed_str(&mut h, schema);
        hash_len_prefixed_str(&mut h, parent_verified_tree_id);
        hash_len_prefixed_str(&mut h, code_recipe_blake3);
        hash_len_prefixed_str(&mut h, vermilion_tactic_recipe_blake3);
        hash_len_prefixed_str(&mut h, candidate_tree_blake3);
        hash_len_prefixed_str(&mut h, leanexport_blake3);
        h.update(&[u8::from(*verus_verified)]);
        hash_len_prefixed_str(&mut h, verus_receipt_blake3);
        // Explicitly tag the two Scope Card digest domains separately.
        hash_len_prefixed_str(&mut h, "theorem_replay_attestation");
        hash_len_prefixed_str(&mut h, proof_attestation_digest.as_str());
        hash_len_prefixed_str(&mut h, "package_lms_auth");
        hash_len_prefixed_str(&mut h, package_lms_auth_digest.as_str());
        // Record non-TCB automation provenance under an explicit non-TCB tag.
        hash_len_prefixed_str(&mut h, "non_tcb_automation");
        h.update(&(untrusted_automation.len() as u64).to_le_bytes());
        for entry in untrusted_automation {
            let UntrustedAutomationProvenance {
                kind,
                recipe_blake3,
                claimed_in_tcb,
            } = entry;
            hash_len_prefixed_str(&mut h, kind.as_str());
            hash_len_prefixed_str(&mut h, recipe_blake3);
            h.update(&[u8::from(*claimed_in_tcb)]);
        }
        Ok(encode_hex(h.finalize().as_bytes()))
    }

    /// Recompute the canonical verified `tree_id` committed on 3/3 offline kernel pass.
    pub fn recompute_verified_tree_id(&self) -> Result<String, ProofCommitError> {
        let mut h = blake3::Hasher::new();
        hash_len_prefixed_str(&mut h, PROOF_COMMIT_TREE_ID_DOMAIN_V1);
        hash_len_prefixed_str(&mut h, &self.parent_verified_tree_id);
        hash_len_prefixed_str(&mut h, &self.candidate_tree_blake3);
        hash_len_prefixed_str(&mut h, &self.derivation_id);
        hash_len_prefixed_str(&mut h, self.proof_attestation_digest.as_str());
        Ok(encode_hex(h.finalize().as_bytes()))
    }
}

/// Sealed verdict minted ONLY by [`verify_proof_commit_derivation`] after all 3 independent
/// offline Lean 4.35 kernels, `verify-verus.sh`, TCB boundaries, Scope Card digest separation,
/// and canonical digest integrity checks pass.
///
/// Private fields + ZERO `Deserialize` ensure broken commits are unrepresentable in
/// downstream stores (`noble-store-core::proof_commit_store::ProofCommitStore`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCommitVerdict {
    derivation_id: String,
    verified_tree_id: String,
    parent_verified_tree_id: String,
    candidate_tree_blake3: String,
    leanexport_blake3: String,
    proof_attestation_digest: ProofAttestationDigest,
    package_lms_auth_digest: PackageLmsAuthDigest,
    verified_kernels: [OfflineKernelName; 3],
    total_verified_decls: u64,
    kernel_binaries_pinned: bool,
    execution_admitted: bool,
}

impl ProofCommitVerdict {
    #[must_use]
    pub fn derivation_id(&self) -> &str {
        &self.derivation_id
    }

    #[must_use]
    pub fn verified_tree_id(&self) -> &str {
        &self.verified_tree_id
    }

    #[must_use]
    pub fn parent_verified_tree_id(&self) -> &str {
        &self.parent_verified_tree_id
    }

    #[must_use]
    pub fn candidate_tree_blake3(&self) -> &str {
        &self.candidate_tree_blake3
    }

    #[must_use]
    pub fn leanexport_blake3(&self) -> &str {
        &self.leanexport_blake3
    }

    /// Theorem replay attestation digest (distinct from [`Self::package_lms_auth_digest`]).
    #[must_use]
    pub fn proof_attestation_digest(&self) -> &ProofAttestationDigest {
        &self.proof_attestation_digest
    }

    /// Package hash / LMS-HSS authentication digest (distinct from [`Self::proof_attestation_digest`]).
    #[must_use]
    pub fn package_lms_auth_digest(&self) -> &PackageLmsAuthDigest {
        &self.package_lms_auth_digest
    }

    #[must_use]
    pub const fn verified_kernels(&self) -> [OfflineKernelName; 3] {
        self.verified_kernels
    }

    #[must_use]
    pub const fn total_verified_decls(&self) -> u64 {
        self.total_verified_decls
    }

    /// `true` iff every kernel binary digest was verified against explicit caller-supplied pins
    /// via [`verify_proof_commit_derivation_pinned`].
    #[must_use]
    pub const fn kernel_binaries_pinned(&self) -> bool {
        self.kernel_binaries_pinned
    }

    /// Offline derivation consistency verification NEVER independently admits execution (`false`);
    /// live sandboxed triple-kernel replay or signed release receipts are required for admission.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

/// Verify a `mantle.vcs.proof-commit.v1` derivation fail-closed across all TCB boundaries.
///
/// Succeeds IF AND ONLY IF:
/// 1. `schema == "mantle.vcs.proof-commit.v1"` and every digest is valid lowercase 64-hex.
/// 2. `package_lms_auth_digest != proof_attestation_digest` (Noble Scope Card separation).
/// 3. Zero untrusted automation entries claim TCB membership (`claimed_in_tcb == false`).
/// 4. `verus_verified == true`.
/// 5. All 3 independent offline Lean 4.35 kernels (`nanoda_bin`, `con-ron --verified --jobs=1`,
///    `leanchecker-paranoid --fresh`) are present with no duplicates, each reporting
///    `KernelReplayStatus::Verified`, `sorry_count == 0`, `offline_sandbox == true`,
///    `verified_decl_count > 0`, valid `lean-4.35` version, exact required invocation flags,
///    and `export_blake3 == derivation.leanexport_blake3`.
/// 6. Recomputed `proof_attestation_digest`, `derivation_id`, and `verified_tree_id` all match
///    the declared digests bit-for-bit.
pub fn verify_proof_commit_derivation(
    derivation: &ProofCommitDerivationV1,
) -> Result<ProofCommitVerdict, ProofCommitError> {
    verify_proof_commit_derivation_inner(derivation, None)
}

/// Fail-closed verification of a `mantle.vcs.proof-commit.v1` derivation with explicit
/// caller-supplied non-zero BLAKE3 pins for all 3 independent offline Lean 4.35 kernel binaries.
pub fn verify_proof_commit_derivation_pinned(
    derivation: &ProofCommitDerivationV1,
    pinned_kernels: &PinnedKernelBinaries,
) -> Result<ProofCommitVerdict, ProofCommitError> {
    pinned_kernels.validate()?;
    verify_proof_commit_derivation_inner(derivation, Some(pinned_kernels))
}

fn verify_proof_commit_derivation_inner(
    derivation: &ProofCommitDerivationV1,
    pinned_kernels: Option<&PinnedKernelBinaries>,
) -> Result<ProofCommitVerdict, ProofCommitError> {
    let ProofCommitDerivationV1 {
        schema,
        parent_verified_tree_id,
        code_recipe_blake3,
        vermilion_tactic_recipe_blake3,
        candidate_tree_blake3,
        leanexport_blake3,
        verus_verified,
        verus_receipt_blake3,
        untrusted_automation,
        triple_kernel_bundle,
        package_lms_auth_digest,
        proof_attestation_digest,
        derivation_id,
        verified_tree_id,
    } = derivation;

    if schema != PROOF_COMMIT_SCHEMA_V1 {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_UNSUPPORTED_SCHEMA,
            format!("expected schema `{PROOF_COMMIT_SCHEMA_V1}`, got `{schema}`"),
        ));
    }

    validate_proof_commit_hex64(parent_verified_tree_id, "parent_verified_tree_id")?;
    validate_proof_commit_hex64(code_recipe_blake3, "code_recipe_blake3")?;
    validate_proof_commit_hex64(
        vermilion_tactic_recipe_blake3,
        "vermilion_tactic_recipe_blake3",
    )?;
    validate_proof_commit_hex64(candidate_tree_blake3, "candidate_tree_blake3")?;
    validate_proof_commit_hex64(leanexport_blake3, "leanexport_blake3")?;
    validate_proof_commit_hex64(verus_receipt_blake3, "verus_receipt_blake3")?;
    validate_proof_commit_hex64(package_lms_auth_digest.as_str(), "package_lms_auth_digest")?;
    validate_proof_commit_hex64(
        proof_attestation_digest.as_str(),
        "proof_attestation_digest",
    )?;
    validate_proof_commit_hex64(derivation_id, "derivation_id")?;
    validate_proof_commit_hex64(verified_tree_id, "verified_tree_id")?;

    // Noble Scope Card invariant: NEVER conflate package/LMS auth with theorem replay attestation.
    if ct_str_eq(
        package_lms_auth_digest.as_str(),
        proof_attestation_digest.as_str(),
    ) {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_DIGEST_CONFLATION,
            "package_lms_auth_digest must remain distinct from proof_attestation_digest (Scope Card invariant)",
        ));
    }

    // Strict TCB boundary: untrusted automation NEVER enters the TCB.
    if untrusted_automation.len() > MAX_UNTRUSTED_AUTOMATION_RECORDS {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_TOO_MANY_AUTOMATION_RECORDS,
            format!(
                "untrusted_automation count {} exceeds maximum {MAX_UNTRUSTED_AUTOMATION_RECORDS}",
                untrusted_automation.len()
            ),
        ));
    }
    for (idx, entry) in untrusted_automation.iter().enumerate() {
        let UntrustedAutomationProvenance {
            kind,
            recipe_blake3,
            claimed_in_tcb,
        } = entry;
        validate_proof_commit_hex64(
            recipe_blake3,
            &format!("untrusted_automation[{idx}].recipe_blake3"),
        )?;
        if *claimed_in_tcb {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_TCB_AUTOMATION_TAINT,
                format!(
                    "untrusted automation `{}` (index {idx}) attempted to enter TCB",
                    kind.as_str()
                ),
            ));
        }
    }

    // Mandatory offline Verus gate.
    if !*verus_verified {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_VERUS_GATE_FAILED,
            "verify-verus.sh gate did not pass in offline Mantle sandbox",
        ));
    }

    // Mandatory 3/3 independent offline Lean 4.35 kernel replay gate.
    let canonical = triple_kernel_bundle.canonical_receipts()?;
    let mut total_verified_decls: u64 = 0;

    for receipt in canonical {
        let KernelReplayReceipt {
            kernel,
            invocation,
            lean_version,
            status,
            sorry_count,
            offline_sandbox,
            export_blake3,
            kernel_binary_blake3,
            verified_decl_count,
            nanoda_stack_size_bytes,
        } = receipt;

        if !*offline_sandbox {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_NON_OFFLINE_SANDBOX,
                format!(
                    "kernel `{}` did not execute in an --offline Mantle sandbox",
                    kernel.as_str()
                ),
            ));
        }
        if invocation != kernel.required_invocation() {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION,
                format!(
                    "kernel `{}` invocation `{invocation}` != required `{}`",
                    kernel.as_str(),
                    kernel.required_invocation()
                ),
            ));
        }
        if !is_valid_lean_435_version(lean_version) {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH,
                format!(
                    "kernel `{}` lean_version `{lean_version}` violates exact Lean 4.35.0 pin",
                    kernel.as_str()
                ),
            ));
        }
        validate_proof_commit_hex64(export_blake3, "kernel_receipt.export_blake3")?;
        validate_proof_commit_hex64(kernel_binary_blake3, "kernel_receipt.kernel_binary_blake3")?;
        if is_all_zero_hex64(kernel_binary_blake3) {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_PIN_MISMATCH,
                format!(
                    "kernel `{}` kernel_binary_blake3 must not be all-zero",
                    kernel.as_str()
                ),
            ));
        }
        if let Some(pins) = pinned_kernels {
            let expected_bin = pins.expected_for(*kernel);
            if !ct_str_eq(kernel_binary_blake3, expected_bin) {
                return Err(ProofCommitError::new(
                    E_PROOF_COMMIT_KERNEL_PIN_MISMATCH,
                    format!(
                        "kernel `{}` kernel_binary_blake3 `{kernel_binary_blake3}` != pinned `{expected_bin}`",
                        kernel.as_str()
                    ),
                ));
            }
        }
        match kernel {
            OfflineKernelName::NanodaBin => {
                if *nanoda_stack_size_bytes != PROOF_COMMIT_NANODA_STACK_SIZE_BYTES {
                    return Err(ProofCommitError::new(
                        E_PROOF_COMMIT_NANODA_STACK_MISMATCH,
                        format!(
                            "nanoda_bin nanoda_stack_size_bytes={nanoda_stack_size_bytes} != required {PROOF_COMMIT_NANODA_STACK_SIZE_BYTES}"
                        ),
                    ));
                }
            }
            OfflineKernelName::ConRon | OfflineKernelName::LeancheckerParanoid => {
                if *nanoda_stack_size_bytes != 0 {
                    return Err(ProofCommitError::new(
                        E_PROOF_COMMIT_NANODA_STACK_MISMATCH,
                        format!(
                            "non-nanoda kernel `{}` must set nanoda_stack_size_bytes=0, got {nanoda_stack_size_bytes}",
                            kernel.as_str()
                        ),
                    ));
                }
            }
        }
        if !ct_str_eq(export_blake3, leanexport_blake3) {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH,
                format!(
                    "kernel `{}` replayed export `{export_blake3}` != derivation leanexport `{leanexport_blake3}`",
                    kernel.as_str()
                ),
            ));
        }
        if *sorry_count > 0 {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_SORRY_FORBIDDEN,
                format!(
                    "kernel `{}` reported sorry_count={sorry_count} (sorry/sorryAx forbidden)",
                    kernel.as_str()
                ),
            ));
        }
        if *status != KernelReplayStatus::Verified {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_FAILED,
                format!(
                    "kernel `{}` status `{}` != `verified`",
                    kernel.as_str(),
                    status.as_str()
                ),
            ));
        }
        if *verified_decl_count == 0 {
            return Err(ProofCommitError::new(
                E_PROOF_COMMIT_KERNEL_FAILED,
                format!(
                    "kernel `{}` verified_decl_count must be > 0",
                    kernel.as_str()
                ),
            ));
        }
        total_verified_decls = total_verified_decls.saturating_add(*verified_decl_count);
    }

    // Recompute and verify all 3 canonical content-addressed digests fail-closed.
    let expected_attestation = derivation.recompute_proof_attestation_digest()?;
    if !ct_str_eq(
        proof_attestation_digest.as_str(),
        expected_attestation.as_str(),
    ) {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_ATTESTATION_MISMATCH,
            format!(
                "declared proof_attestation_digest `{}` != recomputed `{}`",
                proof_attestation_digest.as_str(),
                expected_attestation.as_str()
            ),
        ));
    }

    let expected_drv_id = derivation.recompute_derivation_id()?;
    if !ct_str_eq(derivation_id, &expected_drv_id) {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_DERIVATION_ID_MISMATCH,
            format!("declared derivation_id `{derivation_id}` != recomputed `{expected_drv_id}`"),
        ));
    }

    let expected_tree_id = derivation.recompute_verified_tree_id()?;
    if !ct_str_eq(verified_tree_id, &expected_tree_id) {
        return Err(ProofCommitError::new(
            E_PROOF_COMMIT_TREE_ID_MISMATCH,
            format!(
                "declared verified_tree_id `{verified_tree_id}` != recomputed `{expected_tree_id}`"
            ),
        ));
    }

    Ok(ProofCommitVerdict {
        derivation_id: expected_drv_id,
        verified_tree_id: expected_tree_id,
        parent_verified_tree_id: parent_verified_tree_id.clone(),
        candidate_tree_blake3: candidate_tree_blake3.clone(),
        leanexport_blake3: leanexport_blake3.clone(),
        proof_attestation_digest: expected_attestation,
        package_lms_auth_digest: package_lms_auth_digest.clone(),
        verified_kernels: OfflineKernelName::ALL,
        total_verified_decls,
        kernel_binaries_pinned: pinned_kernels.is_some(),
        execution_admitted: false,
    })
}

#[cfg(test)]
mod tests {
    use alloc::{string::ToString, vec, vec::Vec};

    use noble_pcc_elf_core::blake3_hash_nostd;

    use super::{
        verify_proof_commit_derivation, KernelReplayReceipt, KernelReplayStatus, OfflineKernelName,
        PackageLmsAuthDigest, ProofAttestationDigest, ProofCommitBuildInputs,
        ProofCommitDerivationV1, TripleKernelBundle, UntrustedAutomationKind,
        UntrustedAutomationProvenance, E_PROOF_COMMIT_ATTESTATION_MISMATCH,
        E_PROOF_COMMIT_DERIVATION_ID_MISMATCH, E_PROOF_COMMIT_DIGEST_CONFLATION,
        E_PROOF_COMMIT_DUPLICATE_KERNEL, E_PROOF_COMMIT_INVALID_DIGEST,
        E_PROOF_COMMIT_KERNEL_FAILED, E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION,
        E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH, E_PROOF_COMMIT_MISSING_KERNEL,
        E_PROOF_COMMIT_NON_OFFLINE_SANDBOX, E_PROOF_COMMIT_SORRY_FORBIDDEN,
        E_PROOF_COMMIT_TCB_AUTOMATION_TAINT, E_PROOF_COMMIT_TREE_ID_MISMATCH,
        E_PROOF_COMMIT_UNSUPPORTED_SCHEMA, E_PROOF_COMMIT_VERUS_GATE_FAILED,
    };

    fn hex64(byte: u8) -> alloc::string::String {
        let mut s = alloc::string::String::with_capacity(64);
        for _ in 0..32 {
            s.push_str(&alloc::format!("{byte:02x}"));
        }
        s
    }

    fn make_valid_derivation() -> ProofCommitDerivationV1 {
        let export = hex64(0x55);
        let bundle = TripleKernelBundle::new(
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::NanodaBin,
                export.clone(),
                hex64(0x61),
                128,
            ),
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::ConRon,
                export.clone(),
                hex64(0x62),
                128,
            ),
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::LeancheckerParanoid,
                export.clone(),
                hex64(0x63),
                128,
            ),
        );

        let automation = vec![
            UntrustedAutomationProvenance::non_tcb(UntrustedAutomationKind::BvDecide, hex64(0x71))
                .expect("bv_decide provenance"),
            UntrustedAutomationProvenance::non_tcb(
                UntrustedAutomationKind::LlmTacticSearch,
                hex64(0x72),
            )
            .expect("llm provenance"),
            UntrustedAutomationProvenance::non_tcb(
                UntrustedAutomationKind::EgglogLowering,
                hex64(0x73),
            )
            .expect("egglog provenance"),
        ];

        ProofCommitDerivationV1::build(ProofCommitBuildInputs {
            parent_verified_tree_id: hex64(0x11),
            code_recipe_blake3: hex64(0x22),
            vermilion_tactic_recipe_blake3: hex64(0x33),
            candidate_tree_blake3: hex64(0x44),
            leanexport_blake3: export,
            verus_verified: true,
            verus_receipt_blake3: hex64(0x88),
            untrusted_automation: automation,
            triple_kernel_bundle: bundle,
            package_lms_auth_digest: PackageLmsAuthDigest::new(hex64(0x99)).expect("pkg digest"),
        })
        .expect("valid derivation")
    }

    #[test]
    fn clean_triple_kernel_derivation_verifies_and_separates_scope_card_digests() {
        let drv = make_valid_derivation();
        let verdict = verify_proof_commit_derivation(&drv).expect("clean triple-kernel pass");
        assert_eq!(verdict.derivation_id(), drv.derivation_id);
        assert_eq!(verdict.verified_tree_id(), drv.verified_tree_id);
        assert_eq!(verdict.verified_kernels(), OfflineKernelName::ALL);
        assert_eq!(verdict.total_verified_decls(), 384);
        // Scope Card invariant: theorem replay attestation != package/LMS auth digest.
        assert_ne!(
            verdict.proof_attestation_digest().as_str(),
            verdict.package_lms_auth_digest().as_str()
        );
        // Changing package_lms_auth_digest does NOT change proof_attestation_digest,
        // proving theorem replay attestation is cryptographically independent of LMS packaging.
        let mut drv2 = drv.clone();
        drv2.package_lms_auth_digest =
            PackageLmsAuthDigest::new(hex64(0xaa)).expect("new pkg digest");
        let recomputed_att = drv2
            .recompute_proof_attestation_digest()
            .expect("recompute att");
        assert_eq!(recomputed_att, drv.proof_attestation_digest);
        // But derivation_id DOES change because mantle-vcs links both digests explicitly.
        let recomputed_drv_id = drv2.recompute_derivation_id().expect("recompute drv_id");
        assert_ne!(recomputed_drv_id, drv.derivation_id);
    }

    #[test]
    fn fail_closed_on_missing_duplicate_failing_sorry_or_non_offline_kernels() {
        let base = make_valid_derivation();

        // 2-of-3 missing kernel rejected
        let mut missing = base.clone();
        missing.triple_kernel_bundle.receipts.pop();
        let err = verify_proof_commit_derivation(&missing).expect_err("2-of-3 must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_MISSING_KERNEL);

        // Duplicate kernel rejected
        let mut dup = base.clone();
        dup.triple_kernel_bundle.receipts[2] = dup.triple_kernel_bundle.receipts[0].clone();
        let err = verify_proof_commit_derivation(&dup).expect_err("dup kernel must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_DUPLICATE_KERNEL);

        // Kernel rejected status
        let mut failed = base.clone();
        failed.triple_kernel_bundle.receipts[1].status = KernelReplayStatus::Rejected;
        let err = verify_proof_commit_derivation(&failed).expect_err("rejected kernel must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_KERNEL_FAILED);

        // sorry_count > 0 rejected
        let mut sorry = base.clone();
        sorry.triple_kernel_bundle.receipts[0].sorry_count = 1;
        let err = verify_proof_commit_derivation(&sorry).expect_err("sorry must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_SORRY_FORBIDDEN);

        // offline_sandbox == false rejected
        let mut online = base.clone();
        online.triple_kernel_bundle.receipts[2].offline_sandbox = false;
        let err = verify_proof_commit_derivation(&online).expect_err("online run must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_NON_OFFLINE_SANDBOX);

        // Missing hardened invocation flag rejected (e.g. con-ron without --verified --jobs=1)
        let mut bad_flag = base.clone();
        bad_flag.triple_kernel_bundle.receipts[1].invocation = "con-ron --jobs=4".to_string();
        let err = verify_proof_commit_derivation(&bad_flag).expect_err("bad flag must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION);

        // Wrong Lean version rejected
        let mut bad_lean = base.clone();
        bad_lean.triple_kernel_bundle.receipts[0].lean_version = "lean-4.34.0".to_string();
        let err = verify_proof_commit_derivation(&bad_lean).expect_err("wrong lean version");
        assert_eq!(err.code, E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH);

        // Export digest mismatch in kernel receipt rejected
        let mut bad_export = base.clone();
        bad_export.triple_kernel_bundle.receipts[0].export_blake3 = hex64(0xfe);
        let err = verify_proof_commit_derivation(&bad_export).expect_err("export mismatch");
        assert_eq!(err.code, E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH);
    }

    #[test]
    fn fail_closed_on_tcb_taint_scope_conflation_verus_and_tampered_digests() {
        let base = make_valid_derivation();

        // Untrusted automation attempting to enter TCB
        let mut tainted = base.clone();
        tainted.untrusted_automation[0].claimed_in_tcb = true;
        let err = verify_proof_commit_derivation(&tainted).expect_err("TCB taint must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_TCB_AUTOMATION_TAINT);

        // Scope Card conflation (package_lms_auth_digest == proof_attestation_digest)
        let mut conflated = base.clone();
        conflated.package_lms_auth_digest =
            PackageLmsAuthDigest::new(base.proof_attestation_digest.as_str()).expect("hex");
        let err = verify_proof_commit_derivation(&conflated).expect_err("conflation must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_DIGEST_CONFLATION);

        // Verus gate failure
        let mut no_verus = base.clone();
        no_verus.verus_verified = false;
        let err = verify_proof_commit_derivation(&no_verus).expect_err("verus failure must fail");
        assert_eq!(err.code, E_PROOF_COMMIT_VERUS_GATE_FAILED);

        // Wrong schema
        let mut bad_schema = base.clone();
        bad_schema.schema = "mantle.vcs.proof-commit.v0".to_string();
        let err = verify_proof_commit_derivation(&bad_schema).expect_err("bad schema");
        assert_eq!(err.code, E_PROOF_COMMIT_UNSUPPORTED_SCHEMA);

        // Malformed 64-hex digest (uppercase or short)
        let mut bad_hex = base.clone();
        bad_hex.code_recipe_blake3 = "ABCD".to_string();
        let err = verify_proof_commit_derivation(&bad_hex).expect_err("bad hex");
        assert_eq!(err.code, E_PROOF_COMMIT_INVALID_DIGEST);

        // Tampered proof_attestation_digest
        let mut bad_att = base.clone();
        bad_att.proof_attestation_digest = ProofAttestationDigest::new(hex64(0xef)).expect("hex");
        let err = verify_proof_commit_derivation(&bad_att).expect_err("tampered attestation");
        assert_eq!(err.code, E_PROOF_COMMIT_ATTESTATION_MISMATCH);

        // Tampered derivation_id
        let mut bad_drv = base.clone();
        bad_drv.derivation_id = hex64(0xde);
        let err = verify_proof_commit_derivation(&bad_drv).expect_err("tampered drv_id");
        assert_eq!(err.code, E_PROOF_COMMIT_DERIVATION_ID_MISMATCH);

        // Tampered verified_tree_id
        let mut bad_tree = base.clone();
        bad_tree.verified_tree_id = hex64(0xcd);
        let err = verify_proof_commit_derivation(&bad_tree).expect_err("tampered tree_id");
        assert_eq!(err.code, E_PROOF_COMMIT_TREE_ID_MISMATCH);
    }

    #[test]
    fn p1_wip_2_strict_lean_version_nanoda_stack_and_pinned_kernel_binaries() {
        let base = make_valid_derivation();
        let unpinned_verdict = verify_proof_commit_derivation(&base).expect("base valid");
        assert!(!unpinned_verdict.kernel_binaries_pinned());
        assert!(!unpinned_verdict.execution_admitted());

        // Arbitrary suffix `"lean-4.35-anything"` must be rejected.
        let mut bad_suffix = base.clone();
        bad_suffix.triple_kernel_bundle.receipts[0].lean_version =
            "lean-4.35-anything".to_string();
        let err = verify_proof_commit_derivation(&bad_suffix)
            .expect_err("lean-4.35-anything must fail closed");
        assert_eq!(err.code, E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH);

        // Wrong nanoda_stack_size_bytes must be rejected.
        let mut bad_stack = base.clone();
        bad_stack.triple_kernel_bundle.receipts[0].nanoda_stack_size_bytes = 16 * 1024 * 1024;
        let err = verify_proof_commit_derivation(&bad_stack)
            .expect_err("non-8MiB nanoda stack must fail closed");
        assert_eq!(err.code, super::E_PROOF_COMMIT_NANODA_STACK_MISMATCH);

        // All-zero kernel_binary_blake3 must be rejected even unpinned.
        let mut zero_bin = base.clone();
        zero_bin.triple_kernel_bundle.receipts[1].kernel_binary_blake3 = hex64(0x00);
        let err = verify_proof_commit_derivation(&zero_bin)
            .expect_err("all-zero kernel_binary_blake3 must fail closed");
        assert_eq!(err.code, super::E_PROOF_COMMIT_KERNEL_PIN_MISMATCH);

        // Pinned kernel binary verification passes on exact match and fails on mismatch.
        let good_pins = super::PinnedKernelBinaries {
            nanoda_bin_blake3: hex64(0x61),
            con_ron_blake3: hex64(0x62),
            leanchecker_paranoid_blake3: hex64(0x63),
        };
        let pinned_verdict = super::verify_proof_commit_derivation_pinned(&base, &good_pins)
            .expect("matching kernel binary pins must pass");
        assert!(pinned_verdict.kernel_binaries_pinned());
        assert!(!pinned_verdict.execution_admitted());

        let mut wrong_pins = good_pins;
        wrong_pins.con_ron_blake3 = hex64(0x5f);
        let err = super::verify_proof_commit_derivation_pinned(&base, &wrong_pins)
            .expect_err("mismatched con-ron binary pin must fail closed");
        assert_eq!(err.code, super::E_PROOF_COMMIT_KERNEL_PIN_MISMATCH);
    }

    #[test]
    fn nostd_blake3_in_pcc_elf_core_matches_blake3_crate_bit_for_bit() {
        let sizes = [
            0usize, 1, 2, 31, 63, 64, 65, 127, 128, 1023, 1024, 1025, 2048, 2049, 3072, 4096,
            10_000, 65_537,
        ];
        for size in sizes {
            let mut data = Vec::with_capacity(size);
            for i in 0..size {
                data.push((i % 251) as u8);
            }
            let expected = *blake3::hash(&data).as_bytes();
            let actual = blake3_hash_nostd(&data);
            assert_eq!(
                actual, expected,
                "blake3_hash_nostd mismatch at input size {size}"
            );
        }
    }
}
