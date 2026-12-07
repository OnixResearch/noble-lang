#![forbid(unsafe_code)]
//! Release Receipt Authority: `Serialize`-only `ReleaseReceipt::from_evidence` and
//! fail-closed `UntrustedReceipt::revalidate_against -> Result<FormatValidatedUnreplayed, ReleaseDenial>`.
//!
//! - `ReleaseReceipt` has PRIVATE fields, `Serialize` ONLY (NO `Deserialize`, NO `Default`,
//!   NO `From<Report>`, NO caller-settable `trust_model`), and ZERO host-local paths.
//! - Disk JSON MUST be decoded as `UntrustedReceipt` and passed through
//!   `UntrustedReceipt::revalidate_against(&policy, expected_artifact_blake3, expected_claim_id)`
//!   to obtain `FormatValidatedUnreplayed`.
//! - `FormatValidatedUnreplayed` is explicitly unreplayed offline metadata: it NEVER converts
//!   into `ReleaseEvidence` or `ReleaseReceipt`!

use serde::{Deserialize, Serialize};

use crate::pcc_elf::{
    PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};

use super::check::{decode_hex_32, ReleaseEvidence};
use super::custody::{
    ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};

/// Canonical schema tag for v2 triple-kernel `ReleaseReceipt`.
pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";

/// Domain tag for canonical v2 `receipt_blake3` computation over EVERY field.
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";

const VALID_SUBJECT_KINDS: [&str; 8] = [
    "leaf",
    "linked",
    "store_world",
    "store_world_regalloc",
    "store_world_regalloc_linked",
    "composed_nvme_auth_e2e",
    "composed_nvme_auth_parametric",
    "transition_spec",
];

fn hex32(bytes: &[u8; 32]) -> String {
    blake3::Hash::from_bytes(*bytes).to_hex().to_string()
}

struct ReceiptDigestInput<'a> {
    schema: &'a str,
    subject_kind: &'a str,
    trust_model: &'a str,
    artifact_blake3: &'a str,
    claim_id: &'a str,
    source_closure_blake3: &'a str,
    base_closure_blake3: &'a str,
    export_blake3: &'a str,
    lean_binary_sha256: &'a str,
    libleanshared_sha256: &'a str,
    leanexport_sha256: &'a str,
    nanoda_sha256: &'a str,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: &'a str,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: &'a str,
    axioms: &'a [String],
}

/// Canonical digest over EVERY receipt field (ZERO `..` wildcards!).
fn compute_receipt_blake3(input: ReceiptDigestInput<'_>) -> String {
    let ReceiptDigestInput {
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        nanoda_stack_size_bytes,
        con_ron_sha256,
        con_ron_declarations_checked,
        leanchecker_paranoid_sha256,
        axioms,
    } = input;

    let mut h = blake3::Hasher::new();
    h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for field in [
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        con_ron_sha256,
        leanchecker_paranoid_sha256,
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&(con_ron_declarations_checked as u64).to_le_bytes());
    h.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        h.update(&(ax.len() as u64).to_le_bytes());
        h.update(ax.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

/// Authenticated PCC v2 triple-kernel release receipt.
///
/// - Private fields
/// - `Serialize` ONLY (NO `Deserialize`, NO `Default`, NO `From<Report>`, NO caller-settable `trust_model`)
/// - Constructed SOLELY via `ReleaseReceipt::from_evidence`
/// - Contains ZERO host-local paths
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseReceipt {
    schema: String,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: String,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

impl ReleaseReceipt {
    /// Mint a `ReleaseReceipt` SOLELY from live, checker-issued `ReleaseEvidence`.
    pub fn from_evidence(evidence: &ReleaseEvidence) -> Self {
        let schema = RELEASE_RECEIPT_SCHEMA.to_string();
        let subject_kind = evidence.subject().kind_tag().to_string();
        let trust_model = evidence.trust_model().to_string();
        let artifact_hex = hex32(evidence.artifact_blake3());
        let claim_hex = hex32(evidence.claim_id());
        let source_closure_hex = hex32(evidence.source_closure_blake3());
        let base_closure_hex = hex32(evidence.base_closure_blake3());
        let export_hex = hex32(evidence.export_blake3());
        let lean_binary_sha256 = evidence.lean_binary_sha256().to_string();
        let libleanshared_sha256 = evidence.libleanshared_sha256().to_string();
        let leanexport_sha256 = evidence.leanexport_sha256().to_string();
        let nanoda_sha256 = evidence.nanoda_sha256().to_string();
        let nanoda_stack_size_bytes = evidence.nanoda_stack_size_bytes();
        let con_ron_sha256 = evidence.con_ron_sha256().to_string();
        let con_ron_declarations_checked = evidence.con_ron_declarations_checked();
        let leanchecker_paranoid_sha256 = evidence.leanchecker_paranoid_sha256().to_string();
        let axioms = evidence.axioms().to_vec();

        let receipt_blake3 = compute_receipt_blake3(ReceiptDigestInput {
            schema: &schema,
            subject_kind: &subject_kind,
            trust_model: &trust_model,
            artifact_blake3: &artifact_hex,
            claim_id: &claim_hex,
            source_closure_blake3: &source_closure_hex,
            base_closure_blake3: &base_closure_hex,
            export_blake3: &export_hex,
            lean_binary_sha256: &lean_binary_sha256,
            libleanshared_sha256: &libleanshared_sha256,
            leanexport_sha256: &leanexport_sha256,
            nanoda_sha256: &nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256: &con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256: &leanchecker_paranoid_sha256,
            axioms: &axioms,
        });

        Self {
            schema,
            subject_kind,
            trust_model,
            artifact_blake3: artifact_hex,
            claim_id: claim_hex,
            source_closure_blake3: source_closure_hex,
            base_closure_blake3: base_closure_hex,
            export_blake3: export_hex,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        }
    }

    pub fn schema(&self) -> &str {
        &self.schema
    }

    pub fn subject_kind(&self) -> &str {
        &self.subject_kind
    }

    pub fn trust_model(&self) -> &str {
        &self.trust_model
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }

    pub fn source_closure_blake3(&self) -> &str {
        &self.source_closure_blake3
    }

    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    pub fn con_ron_sha256(&self) -> &str {
        &self.con_ron_sha256
    }

    pub fn con_ron_declarations_checked(&self) -> usize {
        self.con_ron_declarations_checked
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }
}

/// Expected release policy checked by `UntrustedReceipt::revalidate_against`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleasePolicy {
    pub expected_trust_model: String,
    pub expected_lean_binary_sha256: String,
    pub expected_libleanshared_sha256: String,
    pub expected_leanexport_sha256: String,
    pub expected_nanoda_sha256: String,
    pub expected_con_ron_sha256: String,
    pub expected_leanchecker_paranoid_sha256: String,
    pub required_nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>,
}

impl ReleasePolicy {
    /// Compiled-in Lean 4.35 + `nanoda_bin` (8 MiB) + `con-ron --verified` +
    /// `leanchecker-paranoid --fresh` v2 triple-kernel policy.
    pub fn pinned_435() -> Self {
        Self {
            expected_trust_model: RELEASE_TRUST_MODEL.to_string(),
            expected_lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            expected_libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
            expected_leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            expected_nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            expected_con_ron_sha256: PINNED_CON_RON_435_SHA256.to_string(),
            expected_leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            permitted_axioms: RELEASE_PERMITTED_AXIOMS
                .iter()
                .map(|a| (*a).to_string())
                .collect(),
        }
    }
}

/// Offline format-and-digest-validated receipt summary produced ONLY by
/// `UntrustedReceipt::revalidate_against`.
///
/// Explicitly **UNREPLAYED**: reading JSON in another process does NOT replay the Lean,
/// `nanoda_bin`, `con-ron --verified`, or `leanchecker-paranoid` proof!
/// - Private fields, NO `Deserialize`, NO `Default`
/// - Structurally CANNOT convert to `ReleaseEvidence` or `ReleaseReceipt`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed {
    subject_kind: String,
    trust_model: String,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: String,
    base_closure_blake3: String,
    con_ron_declarations_checked: usize,
    receipt_blake3: String,
}

impl FormatValidatedUnreplayed {
    pub fn subject_kind(&self) -> &str {
        &self.subject_kind
    }

    pub fn trust_model(&self) -> &str {
        &self.trust_model
    }

    pub fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub fn artifact_blake3_hex(&self) -> String {
        hex32(&self.artifact_blake3)
    }

    pub fn claim_id(&self) -> &[u8; 32] {
        &self.claim_id
    }

    pub fn claim_id_hex(&self) -> String {
        hex32(&self.claim_id)
    }

    pub fn source_closure_blake3(&self) -> &str {
        &self.source_closure_blake3
    }

    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    pub fn con_ron_declarations_checked(&self) -> usize {
        self.con_ron_declarations_checked
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    /// Always returns `false` — offline JSON revalidation is never live proof replay.
    pub const fn is_live_replayed(&self) -> bool {
        false
    }
}

/// Untrusted JSON wire representation for reading v2 receipts from disk.
///
/// MUST be checked through `UntrustedReceipt::revalidate_against(&policy, expected_artifact_blake3,
/// expected_claim_id)` to obtain `FormatValidatedUnreplayed` (which still remains unreplayed!).
/// ZERO `#[serde(default)]` attributes; `#[serde(deny_unknown_fields)]` enforced.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedReceipt {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_sha256: String,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: String,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}

impl UntrustedReceipt {
    /// Fail-closed format, policy, digest, and expected-identity validation of an untrusted disk
    /// JSON receipt. Exhaustively checks EVERY field (ZERO `..` wildcards!).
    ///
    /// Returns `FormatValidatedUnreplayed` — NEVER `ReleaseEvidence` or `ReleaseReceipt`.
    pub fn revalidate_against(
        &self,
        policy: &ReleasePolicy,
        expected_artifact_blake3: [u8; 32],
        expected_claim_id: [u8; 32],
    ) -> Result<FormatValidatedUnreplayed, ReleaseDenial> {
        let UntrustedReceipt {
            ref schema,
            ref subject_kind,
            ref trust_model,
            ref artifact_blake3,
            ref claim_id,
            ref source_closure_blake3,
            ref base_closure_blake3,
            ref export_blake3,
            ref lean_binary_sha256,
            ref libleanshared_sha256,
            ref leanexport_sha256,
            ref nanoda_sha256,
            nanoda_stack_size_bytes,
            ref con_ron_sha256,
            con_ron_declarations_checked,
            ref leanchecker_paranoid_sha256,
            ref axioms,
            ref receipt_blake3,
        } = *self;

        let ReleasePolicy {
            ref expected_trust_model,
            ref expected_lean_binary_sha256,
            ref expected_libleanshared_sha256,
            ref expected_leanexport_sha256,
            ref expected_nanoda_sha256,
            ref expected_con_ron_sha256,
            ref expected_leanchecker_paranoid_sha256,
            required_nanoda_stack_size_bytes,
            ref permitted_axioms,
        } = *policy;

        if schema != RELEASE_RECEIPT_SCHEMA {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_SCHEMA",
                format!("unexpected receipt schema `{schema}` (required `{RELEASE_RECEIPT_SCHEMA}`)"),
            ));
        }
        if !VALID_SUBJECT_KINDS.contains(&subject_kind.as_str()) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_SUBJECT_KIND",
                format!("unknown receipt subject_kind `{subject_kind}`"),
            ));
        }
        if trust_model != expected_trust_model {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TRUST_MODEL",
                format!(
                    "receipt trust_model `{trust_model}` disagrees with required `{expected_trust_model}`"
                ),
            ));
        }
        if nanoda_stack_size_bytes != required_nanoda_stack_size_bytes {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_STACK_LIMIT",
                format!(
                    "receipt nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) disagrees with required ({required_nanoda_stack_size_bytes})"
                ),
            ));
        }
        if con_ron_declarations_checked == 0 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_CON_RON_DECLS",
                "receipt con_ron_declarations_checked must be > 0",
            ));
        }
        if lean_binary_sha256 != expected_lean_binary_sha256
            || libleanshared_sha256 != expected_libleanshared_sha256
            || leanexport_sha256 != expected_leanexport_sha256
            || nanoda_sha256 != expected_nanoda_sha256
            || con_ron_sha256 != expected_con_ron_sha256
            || leanchecker_paranoid_sha256 != expected_leanchecker_paranoid_sha256
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TOOLCHAIN_PIN",
                "receipt toolchain SHA-256 hashes disagree with expected ReleasePolicy",
            ));
        }
        for ax in axioms {
            if !permitted_axioms.contains(ax) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    format!("receipt declares unpermitted axiom `{ax}`"),
                ));
            }
        }

        // Validate canonical 64-hex digest fields.
        let parsed_artifact = decode_hex_32(artifact_blake3, "artifact_blake3")?;
        let parsed_claim = decode_hex_32(claim_id, "claim_id")?;
        let _ = decode_hex_32(source_closure_blake3, "source_closure_blake3")?;
        let _ = decode_hex_32(base_closure_blake3, "base_closure_blake3")?;
        let _ = decode_hex_32(export_blake3, "export_blake3")?;
        let _ = decode_hex_32(receipt_blake3, "receipt_blake3")?;

        let recomputed = compute_receipt_blake3(ReceiptDigestInput {
            schema,
            subject_kind,
            trust_model,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3,
            export_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
        });
        if recomputed != *receipt_blake3 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TAMPERED",
                format!(
                    "receipt_blake3 mismatch: stored `{receipt_blake3}`, recomputed `{recomputed}`"
                ),
            ));
        }

        if parsed_artifact != expected_artifact_blake3 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH",
                format!(
                    "receipt artifact_blake3 `{artifact_blake3}` disagrees with expected `{}`",
                    hex32(&expected_artifact_blake3)
                ),
            ));
        }
        if parsed_claim != expected_claim_id {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_CLAIM_MISMATCH",
                format!(
                    "receipt claim_id `{claim_id}` disagrees with expected `{}`",
                    hex32(&expected_claim_id)
                ),
            ));
        }

        Ok(FormatValidatedUnreplayed {
            subject_kind: subject_kind.clone(),
            trust_model: trust_model.clone(),
            artifact_blake3: parsed_artifact,
            claim_id: parsed_claim,
            source_closure_blake3: source_closure_blake3.clone(),
            base_closure_blake3: base_closure_blake3.clone(),
            con_ron_declarations_checked,
            receipt_blake3: receipt_blake3.clone(),
        })
    }
}
