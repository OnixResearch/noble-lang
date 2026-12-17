#![forbid(unsafe_code)]
//! Air-gapped NIST SP 800-208 2-level HSS/LMS (`H10×H10` / `H10×H5`) release root
//! key ceremony, monotonic leaf-index state guard, and root->delegate->artifact verifier.
//!
//! Pure `#![no_std] + alloc` core (canonical message encoding, classical-algorithm refusal,
//! SP 800-208 verification via `noble_verify_core::pqc_lms`) compiles offline on bare-metal
//! targets; POSIX filesystem/CLI shell submodules (`cli`, `ops`, `store`) are gated behind
//! `#[cfg(feature = "posix-host")]`.

#[cfg(feature = "posix-host")]
pub mod cli;
#[cfg(feature = "posix-host")]
pub mod ops;
#[cfg(feature = "posix-host")]
pub mod store;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_pcc_core::canonical_encode_core::{
    encode_lp_frame, encode_lp_pair, LP_LEN_HEADER_BYTES,
};
#[cfg(feature = "posix-host")]
use noble_verify_core::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature};
use noble_verify_core::pqc_lms::{
    verify_hss_signature as core_verify_hss_signature,
    verify_lms_signature as core_verify_lms_signature, HssPublicKey as CoreHssPublicKey,
    HssSignature as CoreHssSignature, LmsPublicKey as CoreLmsPublicKey,
    LmsSignature as CoreLmsSignature, LmsTreeHeight as CoreLmsTreeHeight,
    VerifiedHssAudit as CoreVerifiedHssAudit, VerifiedLmsSignature as CoreVerifiedLmsSignature,
    HSS_L2_LEVELS as CORE_HSS_L2_LEVELS,
};
use serde::{Deserialize, Serialize};

use crate::SignerError;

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

/// Sealed cryptographic verification witness for a 2-level SP 800-208 ceremony chain
/// (`posix-host` serde-serializable facade).
///
/// Private fields, `Serialize` ONLY (ZERO `Deserialize`, ZERO `Default`).
#[cfg(feature = "posix-host")]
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
    #[serde(with = "crate::serde_lms::verified_lms")]
    level0_audit: VerifiedLmsSignature,
    #[serde(with = "crate::serde_lms::verified_lms_opt")]
    level1_audit: Option<VerifiedLmsSignature>,
    #[serde(with = "crate::serde_lms::verified_hss_opt")]
    hss_l2_audit: Option<VerifiedHssAudit>,
}

#[cfg(feature = "posix-host")]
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

/// Pure `#![no_std]` sealed cryptographic verification witness for a 2-level SP 800-208 ceremony
/// chain verified directly by `noble_verify_core::pqc_lms`.
///
/// Strictly private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCeremonyChainCore {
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
    level0_audit: CoreVerifiedLmsSignature,
    level1_audit: Option<CoreVerifiedLmsSignature>,
    hss_l2_audit: Option<CoreVerifiedHssAudit>,
}

impl VerifiedCeremonyChainCore {
    pub const fn verified(&self) -> bool {
        self.verified
    }

    pub fn ceremony_id(&self) -> &str {
        &self.ceremony_id
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn root_pubkey_blake3(&self) -> &str {
        &self.root_pubkey_blake3
    }

    pub const fn root_height(&self) -> u32 {
        self.root_height
    }

    pub const fn root_leaf_q(&self) -> u32 {
        self.root_leaf_q
    }

    pub fn delegate_id(&self) -> &str {
        &self.delegate_id
    }

    pub fn delegate_pubkey_blake3(&self) -> &str {
        &self.delegate_pubkey_blake3
    }

    pub const fn delegate_height(&self) -> u32 {
        self.delegate_height
    }

    pub const fn delegate_leaf_q(&self) -> Option<u32> {
        self.delegate_leaf_q
    }

    pub fn artifact_label(&self) -> Option<&str> {
        self.artifact_label.as_deref()
    }

    pub fn artifact_blake3(&self) -> Option<&str> {
        self.artifact_blake3.as_deref()
    }

    pub const fn level0_audit(&self) -> &CoreVerifiedLmsSignature {
        &self.level0_audit
    }

    pub const fn level1_audit(&self) -> Option<&CoreVerifiedLmsSignature> {
        self.level1_audit.as_ref()
    }

    pub const fn has_hss_l2_audit(&self) -> bool {
        self.hss_l2_audit.is_some()
    }
}

/// Reject empty identifiers or strings containing newlines / ASCII control characters.
pub fn validate_ceremony_identifier(field: &str, value: &str) -> Result<(), SignerError> {
    if value.trim().is_empty()
        || value.len() > 256
        || value
            .bytes()
            .any(|b| b < 0x20 || b == 0x7f)
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            format!("{field} must be 1..=256 chars with no newlines or control characters"),
        ));
    }
    Ok(())
}

/// Deterministic canonical message signed by a Level-1 release delegate (`<= LMS_MAX_MSG_BYTES`).
pub fn canonical_artifact_signing_message(
    root_pubkey_blake3: &str,
    delegate_pubkey_blake3: &str,
    artifact_blake3: &str,
    artifact_label: &str,
) -> Result<Vec<u8>, SignerError> {
    validate_ceremony_identifier("root_pubkey_blake3", root_pubkey_blake3)?;
    validate_ceremony_identifier("delegate_pubkey_blake3", delegate_pubkey_blake3)?;
    validate_ceremony_identifier("artifact_blake3", artifact_blake3)?;
    validate_ceremony_identifier("artifact_label", artifact_label)?;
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
) -> Result<String, SignerError> {
    let height_le = root_height.to_le_bytes();
    let fields: [&[u8]; 9] = [
        CEREMONY_TRANSCRIPT_SCHEMA.as_bytes(),
        ceremony_id.as_bytes(),
        owner.as_bytes(),
        &height_le,
        root_lms_pubkey_hex.as_bytes(),
        hss_pubkey_hex.as_bytes(),
        root_pubkey_blake3.as_bytes(),
        initial_state_blake3.as_bytes(),
        created_at_utc.as_bytes(),
    ];
    let mut total_len: usize = 0;
    for f in fields {
        total_len = total_len
            .checked_add(LP_LEN_HEADER_BYTES)
            .and_then(|n| n.checked_add(f.len()))
            .ok_or_else(|| {
                SignerError::new(
                    E_CEREMONY_STATE_CORRUPT,
                    "ceremony transcript canonical length overflow",
                )
            })?;
    }
    let mut buf = alloc::vec![0u8; total_len];
    let mut off: usize = 0;
    let end = encode_lp_pair(fields[0], fields[1], &mut buf, off)
        .and_then(|next| {
            off = next;
            encode_lp_pair(fields[2], fields[3], &mut buf, off)
        })
        .and_then(|next| {
            off = next;
            encode_lp_pair(fields[4], fields[5], &mut buf, off)
        })
        .and_then(|next| {
            off = next;
            encode_lp_pair(fields[6], fields[7], &mut buf, off)
        })
        .and_then(|next| {
            off = next;
            encode_lp_frame(fields[8], &mut buf, off)
        })
        .map_err(|_| {
            SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                "ceremony transcript canonical LP encoding failed (field exceeds u32::MAX or buffer bounds)",
            )
        })?;
    Ok(blake3::hash(&buf[..end]).to_hex().to_string())
}

pub fn expected_core_lms_height_u32(height: CoreLmsTreeHeight) -> Result<u32, SignerError> {
    u32::try_from(height.height())
        .map_err(|e| SignerError::new(E_CEREMONY_STATE_CORRUPT, format!("height overflow: {e}")))
}

#[cfg(feature = "posix-host")]
pub fn expected_lms_height_u32(height: LmsTreeHeight) -> Result<u32, SignerError> {
    expected_core_lms_height_u32(height)
}

/// Pure `#![no_std]` SP 800-208 2-level ceremony chain verifier (`root -> delegate [-> artifact]`)
/// delegating all cryptographic verification directly to `noble_verify_core::pqc_lms`.
///
/// Rejects classical signature/key labels, root pin mismatches, metadata mismatches, leaf index
/// tampering, and invalid SP 800-208 LMS/HSS signatures fail-closed.
pub fn verify_ceremony_chain_core(
    root_pub: &CeremonyRootPublicKey,
    expected_root_blake3: Option<&str>,
    cert: &CeremonyDelegationCert,
    artifact_sig_and_bytes: Option<(&CeremonyArtifactSignature, &[u8])>,
) -> Result<VerifiedCeremonyChainCore, SignerError> {
    let CeremonyRootPublicKey {
        schema: root_schema,
        ceremony_id,
        owner,
        algorithm: root_alg,
        root_lms_algorithm,
        levels,
        root_height,
        root_max_leaves,
        root_lms_pubkey_hex,
        hss_pubkey_hex,
        root_pubkey_blake3,
        created_at_utc: _,
    } = root_pub;

    reject_classical_algorithm("root_pubkey.algorithm", root_alg)?;
    reject_classical_algorithm("root_pubkey.root_lms_algorithm", root_lms_algorithm)?;
    if root_schema != CEREMONY_ROOT_PUBKEY_SCHEMA || *levels != CORE_HSS_L2_LEVELS {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "invalid root_pubkey schema/levels",
        ));
    }
    let hss_pk = CoreHssPublicKey::from_hex(hss_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let top_pk = CoreLmsPublicKey::from_hex(root_lms_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let computed_root_b3 = blake3::Hash::from_bytes(hss_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if hss_pk.top_pk() != &top_pk
        || *root_height != expected_core_lms_height_u32(top_pk.tree_height())?
        || *root_max_leaves != top_pk.tree_height().max_leaves()
        || root_alg != top_pk.tree_height().hss_l2_algorithm_label()
        || root_lms_algorithm != top_pk.tree_height().algorithm_label()
        || root_pubkey_blake3 != &computed_root_b3
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "root_pubkey JSON fields disagree with SP 800-208 wire bytes",
        ));
    }
    if let Some(pin) = expected_root_blake3 {
        if pin.trim() != computed_root_b3 {
            return Err(SignerError::new(
                E_CEREMONY_PIN_MISMATCH,
                format!(
                    "pinned root BLAKE3 `{}` disagrees with key `{computed_root_b3}`",
                    pin.trim()
                ),
            ));
        }
    }

    let CeremonyDelegationCert {
        schema: del_schema,
        ceremony_id: del_ceremony_id,
        root_pubkey_blake3: del_root_b3,
        root_lms_algorithm: del_root_alg,
        root_height: del_root_height,
        root_leaf_q,
        delegate_id,
        delegate_algorithm,
        delegate_height,
        delegate_lms_pubkey_hex,
        delegate_pubkey_blake3,
        delegation_sig0_hex,
        issued_at_utc: _,
        state_chain_blake3: _,
    } = cert;

    reject_classical_algorithm("delegation.root_lms_algorithm", del_root_alg)?;
    reject_classical_algorithm("delegation.delegate_algorithm", delegate_algorithm)?;
    if del_schema != CEREMONY_DELEGATION_SCHEMA
        || del_ceremony_id != ceremony_id
        || del_root_b3 != &computed_root_b3
        || del_root_height != root_height
        || del_root_alg != root_lms_algorithm
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation cert root metadata disagrees with pinned root pubkey",
        ));
    }
    let delegate_pk = CoreLmsPublicKey::from_hex(delegate_lms_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let computed_del_b3 = blake3::Hash::from_bytes(delegate_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if *delegate_height != expected_core_lms_height_u32(delegate_pk.tree_height())?
        || delegate_algorithm != delegate_pk.tree_height().algorithm_label()
        || delegate_pubkey_blake3 != &computed_del_b3
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation cert delegate pubkey fields disagree with LMS wire bytes",
        ));
    }
    let sig0 = CoreLmsSignature::from_hex(delegation_sig0_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let level0_audit = core_verify_lms_signature(&top_pk, &sig0, &delegate_pk.to_bytes())
        .map_err(|e| SignerError::new(e.code, e.message))?;
    if level0_audit.leaf_index_q() != *root_leaf_q {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation root_leaf_q disagrees with verified sig0 leaf index",
        ));
    }

    let (delegate_leaf_q, artifact_label, artifact_blake3, level1_audit, hss_l2_audit) =
        match artifact_sig_and_bytes {
            None => (None, None, None, None, None),
            Some((art_sig, art_bytes)) => {
                let CeremonyArtifactSignature {
                    schema: art_schema,
                    root_pubkey_blake3: art_root_b3,
                    delegate_id: art_del_id,
                    delegate_pubkey_blake3: art_del_b3,
                    root_leaf_q: art_root_q,
                    delegate_leaf_q,
                    artifact_label,
                    artifact_blake3,
                    delegate_algorithm: art_del_alg,
                    delegate_sig1_hex,
                    hss_signature_hex,
                    signed_at_utc: _,
                } = art_sig;
                reject_classical_algorithm("artifact_sig.delegate_algorithm", art_del_alg)?;
                if art_schema != CEREMONY_ARTIFACT_SIG_SCHEMA
                    || art_root_b3 != &computed_root_b3
                    || art_del_id != delegate_id
                    || art_del_b3 != &computed_del_b3
                    || art_root_q != root_leaf_q
                    || art_del_alg != delegate_algorithm
                {
                    return Err(SignerError::new(
                        E_CEREMONY_VERIFY_FAILED,
                        "artifact signature metadata disagrees with root/delegation chain",
                    ));
                }
                let actual_art_b3 = blake3::hash(art_bytes).to_hex().to_string();
                if &actual_art_b3 != artifact_blake3 {
                    return Err(SignerError::new(
                        E_CEREMONY_VERIFY_FAILED,
                        format!(
                            "artifact BLAKE3 mismatch: file `{actual_art_b3}` != signed `{artifact_blake3}`"
                        ),
                    ));
                }
                let msg = canonical_artifact_signing_message(
                    &computed_root_b3,
                    &computed_del_b3,
                    artifact_blake3,
                    artifact_label,
                )?;
                let sig1 = CoreLmsSignature::from_hex(delegate_sig1_hex)
                    .map_err(|e| SignerError::new(e.code, e.message))?;
                let l1_audit = core_verify_lms_signature(&delegate_pk, &sig1, &msg)
                    .map_err(|e| SignerError::new(e.code, e.message))?;
                if l1_audit.leaf_index_q() != *delegate_leaf_q {
                    return Err(SignerError::new(
                        E_CEREMONY_VERIFY_FAILED,
                        "artifact delegate_leaf_q disagrees with verified sig1 leaf index",
                    ));
                }
                let hss_audit = if top_pk.tree_height() == delegate_pk.tree_height() {
                    let hss_hex = hss_signature_hex.as_deref().ok_or_else(|| {
                        SignerError::new(
                            E_CEREMONY_VERIFY_FAILED,
                            "uniform-height 2-level HSS chain missing hss_signature_hex",
                        )
                    })?;
                    let hss_sig = CoreHssSignature::from_hex(hss_hex)
                        .map_err(|e| SignerError::new(e.code, e.message))?;
                    let audit = core_verify_hss_signature(&hss_pk, &msg, &hss_sig)
                        .map_err(|e| SignerError::new(e.code, e.message))?;
                    if audit.level0_leaf_q() != *root_leaf_q
                        || audit.level1_leaf_q() != *delegate_leaf_q
                        || audit.child_pubkey_blake3() != computed_del_b3
                    {
                        return Err(SignerError::new(
                            E_CEREMONY_VERIFY_FAILED,
                            "HSS L2 audit leaf indices or child pubkey disagree with delegation/artifact chain",
                        ));
                    }
                    Some(audit)
                } else {
                    None
                };
                (
                    Some(*delegate_leaf_q),
                    Some(artifact_label.clone()),
                    Some(artifact_blake3.clone()),
                    Some(l1_audit),
                    hss_audit,
                )
            }
        };

    Ok(VerifiedCeremonyChainCore {
        verified: true,
        ceremony_id: ceremony_id.clone(),
        owner: owner.clone(),
        root_pubkey_blake3: computed_root_b3,
        root_height: *root_height,
        root_leaf_q: *root_leaf_q,
        delegate_id: delegate_id.clone(),
        delegate_pubkey_blake3: computed_del_b3,
        delegate_height: *delegate_height,
        delegate_leaf_q,
        artifact_label,
        artifact_blake3,
        level0_audit,
        level1_audit,
        hss_l2_audit,
    })
}

#[cfg(feature = "posix-host")]
pub use ops::{
    ceremony_delegate, ceremony_init, ceremony_sign_artifact, ceremony_verify,
    CeremonyDelegateRequest, CeremonyInitRequest, CeremonySignArtifactRequest,
    CeremonyVerifyRequest, DelegateSource,
};
#[cfg(feature = "posix-host")]
pub use store::{
    read_ceremony_leaf_state, CeremonyLeafState, IssuedLeafRecord, CEREMONY_JOURNAL_FILE,
    CEREMONY_KEY_FILE, CEREMONY_STATE_FILE,
};

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::pqc_lms::{
        shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };

    const D_PBLC: [u8; 2] = [0x80, 0x80];
    const D_MESG: [u8; 2] = [0x81, 0x81];
    const D_LEAF: [u8; 2] = [0x82, 0x82];
    const D_INTR: [u8; 2] = [0x83, 0x83];

    struct TestH5Signer {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestH5Signer {
        fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(tmp);
            shake256_32(&buf)
        }

        fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..LMS_MAX_LEAVES {
                let q_be = q.to_be_bytes();
                let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
                kc_buf[0..16].copy_from_slice(&tree_i);
                kc_buf[16..20].copy_from_slice(&q_be);
                kc_buf[20..22].copy_from_slice(&D_PBLC);
                for i in 0..LMOTS_P {
                    let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                    for j in 0u8..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    let off = 22 + i * 32;
                    kc_buf[off..off + 32].copy_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_buf);
                let leaf_r = (LMS_MAX_LEAVES + q) as usize;
                let mut leaf_buf = [0u8; 54];
                leaf_buf[0..16].copy_from_slice(&tree_i);
                leaf_buf[16..20].copy_from_slice(&(leaf_r as u32).to_be_bytes());
                leaf_buf[20..22].copy_from_slice(&D_LEAF);
                leaf_buf[22..54].copy_from_slice(&kc);
                nodes[leaf_r] = shake256_32(&leaf_buf);
            }
            for r in (1..LMS_MAX_LEAVES as usize).rev() {
                let mut intr = [0u8; 86];
                intr[0..16].copy_from_slice(&tree_i);
                intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr[20..22].copy_from_slice(&D_INTR);
                intr[22..54].copy_from_slice(&nodes[2 * r]);
                intr[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr);
            }
            Self {
                tree_i,
                seed,
                nodes,
            }
        }

        fn pubkey(&self) -> CoreLmsPublicKey {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            CoreLmsPublicKey::from_bytes(&raw).expect("valid H5 pubkey")
        }

        fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> CoreLmsSignature {
            let q_be = q.to_be_bytes();
            let mut q_buf = Vec::with_capacity(54 + msg.len());
            q_buf.extend_from_slice(&self.tree_i);
            q_buf.extend_from_slice(&q_be);
            q_buf.extend_from_slice(&D_MESG);
            q_buf.extend_from_slice(&c);
            q_buf.extend_from_slice(msg);
            let q_hash = shake256_32(&q_buf);

            let mut cksum: u16 = 0;
            for b in q_hash {
                cksum = cksum.wrapping_add(u16::from(255u8 - b));
            }
            let mut coeffs = [0u8; LMOTS_P];
            coeffs[0..32].copy_from_slice(&q_hash);
            coeffs[32..34].copy_from_slice(&cksum.to_be_bytes());

            let mut sig_bytes = Vec::with_capacity(CoreLmsTreeHeight::H5.signature_bytes());
            sig_bytes.extend_from_slice(&q_be);
            sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig_bytes.extend_from_slice(&c);
            for (i, &a) in coeffs.iter().enumerate() {
                let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig_bytes.extend_from_slice(&tmp);
            }
            sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut r = (LMS_MAX_LEAVES + q) as usize;
            for _ in 0..LMS_TREE_HEIGHT {
                sig_bytes.extend_from_slice(&self.nodes[r ^ 1]);
                r >>= 1;
            }
            CoreLmsSignature::from_bytes(&sig_bytes).expect("valid H5 signature")
        }
    }

    #[test]
    fn no_std_ceremony_canonical_message_and_classical_refusal() {
        for bad in [
            "ed25519",
            "Ed25519",
            "RSA-4096",
            "ECDSA-P256",
            "secp256k1",
            "ssh-ed25519",
            "ssh-rsa",
            "dsa",
        ] {
            let err = reject_classical_algorithm("algorithm", bad)
                .expect_err("classical algorithm MUST be rejected");
            assert_eq!(err.code, E_CEREMONY_CLASSICAL_KEY_FORBIDDEN);
        }
        assert!(
            reject_classical_algorithm("algorithm", "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8").is_ok()
        );
        assert!(
            reject_classical_algorithm("algorithm", "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)")
                .is_ok()
        );

        let msg = canonical_artifact_signing_message("aa", "bb", "cc", "libnoble_crypto.npkg")
            .expect("canonical message");
        assert_eq!(
            msg,
            b"noble-ceremony-artifact/v1\nroot=aa\ndelegate=bb\nartifact_blake3=cc\nlabel=libnoble_crypto.npkg\n"
        );
        let empty_err = canonical_artifact_signing_message("aa", "bb", "cc", "   ")
            .expect_err("empty label MUST fail");
        assert_eq!(empty_err.code, E_CEREMONY_VERIFY_FAILED);
        let nl_err = canonical_artifact_signing_message("aa", "bb", "cc", "bad\nlabel")
            .expect_err("newline label MUST fail");
        assert_eq!(nl_err.code, E_CEREMONY_VERIFY_FAILED);

        let tx1 = compute_transcript_blake3("c1", "owner", 10, "aa", "bb", "cc", "dd", "2026-12-11T00:00:00Z").unwrap();
        let tx2 = compute_transcript_blake3("c1", "owner", 10, "aa", "bb", "cc", "dd", "2026-12-11T00:00:00Z").unwrap();
        assert_eq!(tx1, tx2);
        assert_eq!(tx1.len(), 64);
        // Canonical length-prefixed framing prevents boundary smuggling across adjacent fields.
        let tx_smuggle_a = compute_transcript_blake3("a\n1:b", "c", 10, "aa", "bb", "cc", "dd", "2026-12-11T00:00:00Z").unwrap();
        let tx_smuggle_b = compute_transcript_blake3("a", "b\n1:c", 10, "aa", "bb", "cc", "dd", "2026-12-11T00:00:00Z").unwrap();
        assert_ne!(tx_smuggle_a, tx_smuggle_b);
    }

    #[test]
    fn no_std_sp800_208_ceremony_chain_verification_and_tamper_controls() {
        let root_signer = TestH5Signer::from_seed([0x11u8; 16], [0x22u8; 32]);
        let del_signer = TestH5Signer::from_seed([0x33u8; 16], [0x44u8; 32]);
        let root_top_pk = root_signer.pubkey();
        let root_hss_pk = CoreHssPublicKey::from_top_lms_pubkey(root_top_pk.clone());
        let del_pk = del_signer.pubkey();

        let root_b3 = blake3::Hash::from_bytes(root_hss_pk.pubkey_blake3())
            .to_hex()
            .to_string();
        let del_b3 = blake3::Hash::from_bytes(del_pk.pubkey_blake3())
            .to_hex()
            .to_string();

        let sig0 = root_signer.sign(0, [0x55u8; 32], &del_pk.to_bytes());
        let artifact = b"verified-npkg-payload-bytes";
        let artifact_b3 = blake3::hash(artifact).to_hex().to_string();
        let msg = canonical_artifact_signing_message(&root_b3, &del_b3, &artifact_b3, "app.npkg")
            .expect("canonical msg");
        let sig1 = del_signer.sign(0, [0x66u8; 32], &msg);
        let hss_sig = CoreHssSignature::from_parts(sig0.clone(), del_pk.clone(), sig1.clone())
            .expect("assemble H5xH5 HSS sig");

        let root_pub = CeremonyRootPublicKey {
            schema: String::from(CEREMONY_ROOT_PUBKEY_SCHEMA),
            ceremony_id: String::from("noble-no-std-ceremony"),
            owner: String::from("Noble Root"),
            algorithm: String::from(CoreLmsTreeHeight::H5.hss_l2_algorithm_label()),
            root_lms_algorithm: String::from(CoreLmsTreeHeight::H5.algorithm_label()),
            levels: CORE_HSS_L2_LEVELS,
            root_height: 5,
            root_max_leaves: 32,
            root_lms_pubkey_hex: root_top_pk.to_hex(),
            hss_pubkey_hex: root_hss_pk.to_hex(),
            root_pubkey_blake3: root_b3.clone(),
            created_at_utc: String::from("2026-12-11T00:00:00Z"),
        };
        let cert = CeremonyDelegationCert {
            schema: String::from(CEREMONY_DELEGATION_SCHEMA),
            ceremony_id: String::from("noble-no-std-ceremony"),
            root_pubkey_blake3: root_b3.clone(),
            root_lms_algorithm: String::from(CoreLmsTreeHeight::H5.algorithm_label()),
            root_height: 5,
            root_leaf_q: 0,
            delegate_id: String::from("delegate-0"),
            delegate_algorithm: String::from(CoreLmsTreeHeight::H5.algorithm_label()),
            delegate_height: 5,
            delegate_lms_pubkey_hex: del_pk.to_hex(),
            delegate_pubkey_blake3: del_b3.clone(),
            delegation_sig0_hex: sig0.to_hex(),
            issued_at_utc: String::from("2026-12-11T00:00:00Z"),
            state_chain_blake3: String::from("00"),
        };
        let art_sig = CeremonyArtifactSignature {
            schema: String::from(CEREMONY_ARTIFACT_SIG_SCHEMA),
            root_pubkey_blake3: root_b3.clone(),
            delegate_id: String::from("delegate-0"),
            delegate_pubkey_blake3: del_b3,
            root_leaf_q: 0,
            delegate_leaf_q: 0,
            artifact_label: String::from("app.npkg"),
            artifact_blake3: artifact_b3,
            delegate_algorithm: String::from(CoreLmsTreeHeight::H5.algorithm_label()),
            delegate_sig1_hex: sig1.to_hex(),
            hss_signature_hex: Some(hss_sig.to_hex()),
            signed_at_utc: String::from("2026-12-11T00:00:00Z"),
        };

        // 1. Valid H5xH5 chain verifies cleanly via noble_verify_core::pqc_lms
        let verified = verify_ceremony_chain_core(
            &root_pub,
            Some(&root_b3),
            &cert,
            Some((&art_sig, artifact)),
        )
        .expect("valid H5xH5 ceremony chain MUST verify in #![no_std]");
        assert!(verified.verified());
        assert!(verified.has_hss_l2_audit());
        assert_eq!(verified.root_leaf_q(), 0);
        assert_eq!(verified.delegate_leaf_q(), Some(0));

        // 2. Wrong root pin MUST fail with E_CEREMONY_PIN_MISMATCH
        let pin_err = verify_ceremony_chain_core(&root_pub, Some("deadbeef"), &cert, None)
            .expect_err("wrong root pin MUST fail");
        assert_eq!(pin_err.code, E_CEREMONY_PIN_MISMATCH);

        // 3. Tampered artifact bytes MUST fail with E_CEREMONY_VERIFY_FAILED
        let art_err = verify_ceremony_chain_core(
            &root_pub,
            Some(&root_b3),
            &cert,
            Some((&art_sig, b"tampered-bytes")),
        )
        .expect_err("tampered artifact MUST fail");
        assert_eq!(art_err.code, E_CEREMONY_VERIFY_FAILED);

        // 4. Classical algorithm label injection MUST fail with E_CEREMONY_CLASSICAL_KEY_FORBIDDEN
        let mut classical_root = root_pub;
        classical_root.algorithm = String::from("ed25519");
        let classical_err = verify_ceremony_chain_core(&classical_root, None, &cert, None)
            .expect_err("classical root algorithm MUST fail");
        assert_eq!(classical_err.code, E_CEREMONY_CLASSICAL_KEY_FORBIDDEN);
    }
}
