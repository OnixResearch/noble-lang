#![forbid(unsafe_code)]
//! Air-gapped NIST SP 800-208 2-level HSS/LMS (`H10×H10` / `H10×H5`) release root
//! key ceremony, monotonic leaf-index state guard, and root->delegate->artifact verifier.

pub mod cli;
pub mod ops;
pub mod store;

use noble_pcc::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature};
use serde::{Deserialize, Serialize};

use crate::hss_signer::SignerError;

pub const CEREMONY_ROOT_PUBKEY_SCHEMA: &str = "noble-ceremony-root-pubkey/v1";
pub const CEREMONY_DELEGATE_PUBKEY_SCHEMA: &str = "noble-ceremony-delegate-pubkey/v1";
pub const CEREMONY_TRANSCRIPT_SCHEMA: &str = "noble-ceremony-transcript/v1";
pub const CEREMONY_DELEGATION_SCHEMA: &str = "noble-ceremony-delegation/v1";
pub const CEREMONY_ARTIFACT_SIG_SCHEMA: &str = "noble-ceremony-artifact-sig/v1";
pub const CEREMONY_KEY_SCHEMA: &str = "noble-ceremony-secret-key/v1";
pub const CEREMONY_STATE_SCHEMA: &str = "noble-ceremony-leaf-state/v1";
pub const CEREMONY_JOURNAL_SCHEMA: &str = "noble-ceremony-leaf-journal/v1";

pub const E_CEREMONY_LEAF_REUSE: &str = "E_CEREMONY_LEAF_REUSE";
pub const E_CEREMONY_EXHAUSTED: &str = "E_CEREMONY_EXHAUSTED";
pub const E_CEREMONY_CLASSICAL_KEY_FORBIDDEN: &str = "E_CEREMONY_CLASSICAL_KEY_FORBIDDEN";
pub const E_CEREMONY_PIN_MISMATCH: &str = "E_CEREMONY_PIN_MISMATCH";
pub const E_CEREMONY_VERIFY_FAILED: &str = "E_CEREMONY_VERIFY_FAILED";
pub const E_CEREMONY_STATE_CORRUPT: &str = "E_CEREMONY_STATE_CORRUPT";

/// Forbidden classical signature/key identifiers rejected fail-closed by every ceremony API.
const FORBIDDEN_CLASSICAL_TOKENS: [&str; 12] = [
    "ed25519",
    "ed448",
    "rsa",
    "ecdsa",
    "p256",
    "p384",
    "p521",
    "secp256k1",
    "secp256r1",
    "ssh-ed25519",
    "ssh-rsa",
    "dsa",
];

/// Reject any classical (non-SP-800-208) algorithm label fail-closed.
pub fn reject_classical_algorithm(field: &str, value: &str) -> Result<(), SignerError> {
    let lower = value.trim().to_ascii_lowercase();
    for token in FORBIDDEN_CLASSICAL_TOKENS {
        if lower.contains(token) {
            return Err(SignerError::new(
                E_CEREMONY_CLASSICAL_KEY_FORBIDDEN,
                format!("classical algorithm `{value}` in `{field}` is forbidden; NIST SP 800-208 LMS/HSS-SHAKE256 required"),
            ));
        }
    }
    Ok(())
}

/// Exported offline SP 800-208 release root public key JSON (`root_pubkey.json`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyRootPublicKey {
    pub schema: String,
    pub ceremony_id: String,
    pub owner: String,
    pub algorithm: String,
    pub root_lms_algorithm: String,
    pub levels: u32,
    pub root_height: u32,
    pub root_max_leaves: u32,
    pub root_lms_pubkey_hex: String,
    pub hss_pubkey_hex: String,
    pub root_pubkey_blake3: String,
    pub created_at_utc: String,
}

/// Exported Level-1 release delegate public key JSON (`delegate_pubkey.json`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyDelegatePublicKey {
    pub schema: String,
    pub delegate_id: String,
    pub algorithm: String,
    pub delegate_height: u32,
    pub delegate_max_leaves: u32,
    pub delegate_lms_pubkey_hex: String,
    pub delegate_pubkey_blake3: String,
    pub created_at_utc: String,
}

/// Auditable offline root key ceremony transcript (`ceremony_transcript.json`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyTranscript {
    pub schema: String,
    pub ceremony_id: String,
    pub owner: String,
    pub algorithm: String,
    pub root_lms_algorithm: String,
    pub root_height: u32,
    pub root_max_leaves: u32,
    pub root_lms_pubkey_hex: String,
    pub hss_pubkey_hex: String,
    pub root_pubkey_blake3: String,
    pub initial_state_blake3: String,
    pub created_at_utc: String,
    pub transcript_blake3: String,
}

/// Signed Level-0 delegation certificate binding a release delegate LMS pubkey to the offline root.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyDelegationCert {
    pub schema: String,
    pub ceremony_id: String,
    pub root_pubkey_blake3: String,
    pub root_lms_algorithm: String,
    pub root_height: u32,
    pub root_leaf_q: u32,
    pub delegate_id: String,
    pub delegate_algorithm: String,
    pub delegate_height: u32,
    pub delegate_lms_pubkey_hex: String,
    pub delegate_pubkey_blake3: String,
    pub delegation_sig0_hex: String,
    pub issued_at_utc: String,
    pub state_chain_blake3: String,
}

/// Level-1 delegate signature over a release artifact digest, carrying full chain pointers.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyArtifactSignature {
    pub schema: String,
    pub root_pubkey_blake3: String,
    pub delegate_id: String,
    pub delegate_pubkey_blake3: String,
    pub root_leaf_q: u32,
    pub delegate_leaf_q: u32,
    pub artifact_label: String,
    pub artifact_blake3: String,
    pub delegate_algorithm: String,
    pub delegate_sig1_hex: String,
    pub hss_signature_hex: Option<String>,
    pub signed_at_utc: String,
}

/// Result of `ceremony-init` bundling both public root key and ceremony transcript.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CeremonyInitReport {
    pub root_pubkey: CeremonyRootPublicKey,
    pub transcript: CeremonyTranscript,
}

/// Sealed cryptographic verification witness for a 2-level SP 800-208 ceremony chain.
///
/// Private fields, `Serialize` ONLY (ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedCeremonyChain {
    verified: bool,
    ceremony_id: String,
    owner: String,
    root_pubkey_blake3: String,
    root_height: u32,
    root_leaf_q: u32,
    delegate_id: String,
    delegate_pubkey_blake3: String,
    delegate_height: u32,
    delegate_leaf_q: Option<u32>,
    artifact_label: Option<String>,
    artifact_blake3: Option<String>,
    level0_audit: VerifiedLmsSignature,
    level1_audit: Option<VerifiedLmsSignature>,
    hss_l2_audit: Option<VerifiedHssAudit>,
}

impl VerifiedCeremonyChain {
    pub fn verified(&self) -> bool {
        self.verified
    }

    pub fn root_pubkey_blake3(&self) -> &str {
        &self.root_pubkey_blake3
    }

    pub fn root_leaf_q(&self) -> u32 {
        self.root_leaf_q
    }

    pub fn delegate_leaf_q(&self) -> Option<u32> {
        self.delegate_leaf_q
    }

    pub fn has_hss_l2_audit(&self) -> bool {
        self.hss_l2_audit.is_some()
    }
}

/// Deterministic canonical message signed by a Level-1 release delegate (`<= LMS_MAX_MSG_BYTES`).
pub fn canonical_artifact_signing_message(
    root_pubkey_blake3: &str,
    delegate_pubkey_blake3: &str,
    artifact_blake3: &str,
    artifact_label: &str,
) -> Result<Vec<u8>, SignerError> {
    if artifact_label.trim().is_empty() || artifact_label.len() > 256 || artifact_label.contains('\n') {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "artifact_label must be 1..=256 chars with no newlines",
        ));
    }
    let msg = format!(
        "noble-ceremony-artifact/v1\nroot={root_pubkey_blake3}\ndelegate={delegate_pubkey_blake3}\nartifact_blake3={artifact_blake3}\nlabel={artifact_label}\n"
    );
    Ok(msg.into_bytes())
}

pub fn compute_transcript_blake3(
    ceremony_id: &str,
    owner: &str,
    root_height: u32,
    root_lms_pubkey_hex: &str,
    hss_pubkey_hex: &str,
    root_pubkey_blake3: &str,
    initial_state_blake3: &str,
    created_at_utc: &str,
) -> String {
    let payload = format!(
        "{CEREMONY_TRANSCRIPT_SCHEMA}\n{ceremony_id}\n{owner}\n{root_height}\n{root_lms_pubkey_hex}\n{hss_pubkey_hex}\n{root_pubkey_blake3}\n{initial_state_blake3}\n{created_at_utc}\n"
    );
    blake3::hash(payload.as_bytes()).to_hex().to_string()
}

pub fn expected_lms_height_u32(height: LmsTreeHeight) -> Result<u32, SignerError> {
    u32::try_from(height.height())
        .map_err(|e| SignerError::new(E_CEREMONY_STATE_CORRUPT, format!("height overflow: {e}")))
}

pub use ops::{
    ceremony_delegate, ceremony_init, ceremony_sign_artifact, ceremony_verify,
    CeremonyDelegateRequest, CeremonyInitRequest, CeremonySignArtifactRequest,
    CeremonyVerifyRequest, DelegateSource,
};
pub use store::{
    read_ceremony_leaf_state, CeremonyLeafState, IssuedLeafRecord, CEREMONY_JOURNAL_FILE,
    CEREMONY_KEY_FILE, CEREMONY_STATE_FILE,
};
