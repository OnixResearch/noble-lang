#![forbid(unsafe_code)]
//! High-level air-gapped SP 800-208 2-level HSS/LMS release ceremony operations:
//! `ceremony_init`, `ceremony_delegate`, `ceremony_sign_artifact`, and `ceremony_verify`.

use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_core::pqc_lms::{
    encode_hex, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature, LmsTreeHeight, HSS_L2_LEVELS,
};

use crate::ceremony::store::{
    initial_chain_digest, load_stored_key, reserve_next_leaf_monotonic,
    write_initial_key_and_state, CeremonyLeafState, StoredCeremonyKey, CEREMONY_KEY_FILE,
    CEREMONY_STATE_FILE,
};
use crate::ceremony::{
    canonical_artifact_signing_message, compute_transcript_blake3, expected_lms_height_u32,
    reject_classical_algorithm, validate_ceremony_identifier, CeremonyArtifactSignature,
    CeremonyDelegatePublicKey, CeremonyDelegationCert, CeremonyInitReport, CeremonyRootPublicKey,
    CeremonyTranscript, VerifiedCeremonyChain, CEREMONY_ARTIFACT_SIG_SCHEMA,
    CEREMONY_DELEGATE_PUBKEY_SCHEMA, CEREMONY_DELEGATION_SCHEMA, CEREMONY_KEY_SCHEMA,
    CEREMONY_ROOT_PUBKEY_SCHEMA, CEREMONY_STATE_SCHEMA, CEREMONY_TRANSCRIPT_SCHEMA,
    E_CEREMONY_PIN_MISMATCH, E_CEREMONY_STATE_CORRUPT, E_CEREMONY_VERIFY_FAILED,
};
use crate::hss_signer::{
    acquire_key_dir_lock, atomic_write_file, build_full_lms_tree, csprng_bytes,
    current_utc_rfc3339, decode_fixed_hex_16, decode_fixed_hex_32, decode_nodes_hex,
    encode_nodes_hex, enforce_not_in_git_repo, ensure_private_key_dir, sign_lms_leaf,
    zeroize_string, GitRepoKeyGuard, SignerError, ZeroizingBytes, E_SIGNER_BAD_JSON,
    E_SIGNER_CLI_ARGS, E_SIGNER_IO, E_SIGNER_KEY_ALREADY_EXISTS,
};

const ROLE_ROOT: &str = "ceremony_root";
const ROLE_DELEGATE: &str = "release_delegate";

/// Parameters for `ceremony-init`.
#[derive(Clone, Debug)]
pub struct CeremonyInitRequest {
    pub root_dir: PathBuf,
    pub height: LmsTreeHeight,
    pub owner: String,
    pub ceremony_id: String,
    pub out_root_pubkey: PathBuf,
    pub out_transcript: PathBuf,
    pub git_guard: GitRepoKeyGuard,
}

/// Source of the release delegate public key for `ceremony-delegate`.
#[derive(Clone, Debug)]
pub enum DelegateSource {
    /// Sign an existing delegate public key JSON file.
    ExistingPubkey(PathBuf),
    /// Generate a fresh delegate LMS keypair in `delegate_dir`, write its pubkey JSON, and sign it.
    GenerateNew {
        delegate_dir: PathBuf,
        delegate_id: String,
        delegate_height: LmsTreeHeight,
        out_delegate_pubkey: PathBuf,
    },
}

/// Parameters for `ceremony-delegate`.
#[derive(Clone, Debug)]
pub struct CeremonyDelegateRequest {
    pub root_dir: PathBuf,
    pub delegate_source: DelegateSource,
    pub out_delegation: PathBuf,
    pub expected_leaf_index: Option<u32>,
    pub git_guard: GitRepoKeyGuard,
}

/// Parameters for `ceremony-sign-artifact`.
#[derive(Clone, Debug)]
pub struct CeremonySignArtifactRequest {
    pub delegate_dir: PathBuf,
    pub delegation_path: PathBuf,
    pub artifact_path: PathBuf,
    pub artifact_label: String,
    pub out_signature: PathBuf,
    pub expected_leaf_index: Option<u32>,
    pub git_guard: GitRepoKeyGuard,
}

/// Parameters for `ceremony-verify`.
#[derive(Clone, Debug)]
pub struct CeremonyVerifyRequest {
    pub root_pubkey_path: PathBuf,
    /// Required pinned root BLAKE3 (never optional; no self-signed chain can claim verified without it).
    pub expected_root_blake3: String,
    pub delegation_path: PathBuf,
    pub artifact_sig_path: Option<PathBuf>,
    pub artifact_path: Option<PathBuf>,
}

fn generate_ceremony_key_material(
    key_dir: &Path,
    role: &str,
    ceremony_id: &str,
    owner: &str,
    height: LmsTreeHeight,
    guard: GitRepoKeyGuard,
) -> Result<(LmsPublicKey, String, String, String), SignerError> {
    enforce_not_in_git_repo(key_dir, guard)?;
    ensure_private_key_dir(key_dir)?;
    let _lock = acquire_key_dir_lock(key_dir)?;
    if key_dir.join(CEREMONY_KEY_FILE).exists() || key_dir.join(CEREMONY_STATE_FILE).exists() {
        return Err(SignerError::new(
            E_SIGNER_KEY_ALREADY_EXISTS,
            format!("refusing to overwrite existing ceremony key in `{}`", key_dir.display()),
        ));
    }
    let mut tree_i = [0u8; 16];
    let mut seed = ZeroizingBytes::<32>::zeroed();
    csprng_bytes(&mut tree_i)?;
    csprng_bytes(seed.as_mut_slice())?;
    let (lms_pk, nodes) = build_full_lms_tree(height, &tree_i, seed.as_array())?;
    let pubkey_blake3 = if role == ROLE_ROOT {
        let hss_pk = HssPublicKey::from_top_lms_pubkey(lms_pk.clone());
        blake3::Hash::from_bytes(hss_pk.pubkey_blake3()).to_hex().to_string()
    } else {
        blake3::Hash::from_bytes(lms_pk.pubkey_blake3()).to_hex().to_string()
    };
    let created_at_utc = current_utc_rfc3339();
    let mut stored = StoredCeremonyKey {
        schema: CEREMONY_KEY_SCHEMA.to_string(),
        key_role: role.to_string(),
        ceremony_id: ceremony_id.to_string(),
        owner: owner.to_string(),
        height,
        tree_i_hex: encode_hex(&tree_i),
        seed_hex: encode_hex(seed.as_array()),
        lms_pubkey_hex: lms_pk.to_hex(),
        pubkey_blake3: pubkey_blake3.clone(),
        tree_nodes_hex: encode_nodes_hex(&nodes),
        created_at_utc: created_at_utc.clone(),
    };
    let init_state = CeremonyLeafState {
        schema: CEREMONY_STATE_SCHEMA.to_string(),
        pubkey_blake3: pubkey_blake3.clone(),
        height,
        max_leaves: height.max_leaves(),
        next_leaf_index: 0,
        state_chain_blake3: initial_chain_digest(&pubkey_blake3, height),
        issued_leaves: Vec::new(),
        last_updated_utc: created_at_utc.clone(),
    };
    let state_b3 = write_initial_key_and_state(key_dir, &stored, &init_state)?;
    zeroize_string(&mut stored.seed_hex);
    Ok((lms_pk, pubkey_blake3, state_b3, created_at_utc))
}

/// Initialize an air-gapped SP 800-208 release root key, monotonic state, and transcript.
pub fn ceremony_init(req: &CeremonyInitRequest) -> Result<CeremonyInitReport, SignerError> {
    if req.owner.trim().is_empty() || req.ceremony_id.trim().is_empty() {
        return Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            "owner and ceremony_id must be non-empty",
        ));
    }
    validate_ceremony_identifier("owner", &req.owner)?;
    validate_ceremony_identifier("ceremony_id", &req.ceremony_id)?;
    let (top_pk, root_pubkey_blake3, initial_state_blake3, created_at_utc) =
        generate_ceremony_key_material(
            &req.root_dir,
            ROLE_ROOT,
            &req.ceremony_id,
            &req.owner,
            req.height,
            req.git_guard,
        )?;
    let hss_pk = HssPublicKey::from_top_lms_pubkey(top_pk.clone());
    let root_height = expected_lms_height_u32(req.height)?;
    let root_lms_pubkey_hex = top_pk.to_hex();
    let hss_pubkey_hex = hss_pk.to_hex();
    let transcript_blake3 = compute_transcript_blake3(
        &req.ceremony_id,
        &req.owner,
        root_height,
        &root_lms_pubkey_hex,
        &hss_pubkey_hex,
        &root_pubkey_blake3,
        &initial_state_blake3,
        &created_at_utc,
    )?;
    let root_pubkey = CeremonyRootPublicKey {
        schema: CEREMONY_ROOT_PUBKEY_SCHEMA.to_string(),
        ceremony_id: req.ceremony_id.clone(),
        owner: req.owner.clone(),
        algorithm: req.height.hss_l2_algorithm_label().to_string(),
        root_lms_algorithm: req.height.algorithm_label().to_string(),
        levels: HSS_L2_LEVELS,
        root_height,
        root_max_leaves: req.height.max_leaves(),
        root_lms_pubkey_hex: root_lms_pubkey_hex.clone(),
        hss_pubkey_hex: hss_pubkey_hex.clone(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        created_at_utc: created_at_utc.clone(),
    };
    let transcript = CeremonyTranscript {
        schema: CEREMONY_TRANSCRIPT_SCHEMA.to_string(),
        ceremony_id: req.ceremony_id.clone(),
        owner: req.owner.clone(),
        algorithm: req.height.hss_l2_algorithm_label().to_string(),
        root_lms_algorithm: req.height.algorithm_label().to_string(),
        root_height,
        root_max_leaves: req.height.max_leaves(),
        root_lms_pubkey_hex,
        hss_pubkey_hex,
        root_pubkey_blake3,
        initial_state_blake3,
        created_at_utc,
        transcript_blake3,
    };
    let pub_bytes = serde_json::to_vec_pretty(&root_pubkey)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("encode root pubkey: {e}")))?;
    let tx_bytes = serde_json::to_vec_pretty(&transcript)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("encode transcript: {e}")))?;
    atomic_write_file(&req.out_root_pubkey, &pub_bytes, 0o644)?;
    atomic_write_file(&req.out_transcript, &tx_bytes, 0o644)?;
    Ok(CeremonyInitReport {
        root_pubkey,
        transcript,
    })
}

fn load_and_validate_delegate_pubkey(path: &Path) -> Result<(CeremonyDelegatePublicKey, LmsPublicKey), SignerError> {
    let raw = fs::read_to_string(path).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("read delegate pubkey `{}`: {e}", path.display()))
    })?;
    let parsed: CeremonyDelegatePublicKey = serde_json::from_str(&raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse delegate pubkey: {e}")))?;
    reject_classical_algorithm("delegate_pubkey.algorithm", &parsed.algorithm)?;
    if parsed.schema != CEREMONY_DELEGATE_PUBKEY_SCHEMA {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            format!("unexpected delegate pubkey schema `{}`", parsed.schema),
        ));
    }
    let pk = LmsPublicKey::from_hex(&parsed.delegate_lms_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let expected_h = expected_lms_height_u32(pk.tree_height())?;
    let computed_b3 = blake3::Hash::from_bytes(pk.pubkey_blake3()).to_hex().to_string();
    if parsed.delegate_height != expected_h
        || parsed.delegate_max_leaves != pk.tree_height().max_leaves()
        || parsed.algorithm != pk.tree_height().algorithm_label()
        || parsed.delegate_pubkey_blake3 != computed_b3
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegate pubkey JSON metadata disagrees with LMS wire bytes",
        ));
    }
    Ok((parsed, pk))
}

/// Sign a release delegate LMS public key using the next unused root leaf index `q0`.
pub fn ceremony_delegate(req: &CeremonyDelegateRequest) -> Result<CeremonyDelegationCert, SignerError> {
    enforce_not_in_git_repo(&req.root_dir, req.git_guard)?;
    ensure_private_key_dir(&req.root_dir)?;
    let _lock = acquire_key_dir_lock(&req.root_dir)?;

    let mut root_key = load_stored_key(&req.root_dir, ROLE_ROOT)?;
    let root_top_pk = LmsPublicKey::from_hex(&root_key.lms_pubkey_hex)
        .map_err(|e| SignerError::new(E_CEREMONY_STATE_CORRUPT, e.message))?;
    let root_tree_i = decode_fixed_hex_16("root tree_i", &root_key.tree_i_hex)?;
    let root_seed = ZeroizingBytes::new(decode_fixed_hex_32("root seed", &root_key.seed_hex)?);
    zeroize_string(&mut root_key.seed_hex);
    let root_nodes = decode_nodes_hex(root_key.height, &root_key.tree_nodes_hex, root_top_pk.root())?;

    let (delegate_meta, delegate_pk) = match &req.delegate_source {
        DelegateSource::ExistingPubkey(path) => load_and_validate_delegate_pubkey(path)?,
        DelegateSource::GenerateNew {
            delegate_dir,
            delegate_id,
            delegate_height,
            out_delegate_pubkey,
        } => {
            if delegate_id.trim().is_empty() {
                return Err(SignerError::new(E_SIGNER_CLI_ARGS, "delegate_id must be non-empty"));
            }
            validate_ceremony_identifier("delegate_id", delegate_id)?;
            let (pk, pk_b3, _, created_at) = generate_ceremony_key_material(
                delegate_dir,
                ROLE_DELEGATE,
                &root_key.ceremony_id,
                delegate_id,
                *delegate_height,
                req.git_guard,
            )?;
            let meta = CeremonyDelegatePublicKey {
                schema: CEREMONY_DELEGATE_PUBKEY_SCHEMA.to_string(),
                delegate_id: delegate_id.clone(),
                algorithm: delegate_height.algorithm_label().to_string(),
                delegate_height: expected_lms_height_u32(*delegate_height)?,
                delegate_max_leaves: delegate_height.max_leaves(),
                delegate_lms_pubkey_hex: pk.to_hex(),
                delegate_pubkey_blake3: pk_b3,
                created_at_utc: created_at,
            };
            let bytes = serde_json::to_vec_pretty(&meta)
                .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("encode delegate pubkey: {e}")))?;
            atomic_write_file(out_delegate_pubkey, &bytes, 0o644)?;
            (meta, pk)
        }
    };

    let issued_at_utc = current_utc_rfc3339();
    // Monotonic barrier: durably advance state.json + leaf_journal.ndjson BEFORE computing sig0!
    let (root_leaf_q, state_chain_blake3) = reserve_next_leaf_monotonic(
        &req.root_dir,
        &root_key.pubkey_blake3,
        root_key.height,
        &delegate_meta.delegate_id,
        &delegate_meta.delegate_pubkey_blake3,
        req.expected_leaf_index,
        &issued_at_utc,
    )?;

    let mut sig_c = ZeroizingBytes::<32>::zeroed();
    csprng_bytes(sig_c.as_mut_slice())?;
    let delegate_pk_wire = delegate_pk.to_bytes();
    let sig0 = sign_lms_leaf(
        root_key.height,
        &root_tree_i,
        root_seed.as_array(),
        &root_nodes,
        root_leaf_q,
        *sig_c.as_array(),
        &delegate_pk_wire,
    )?;
    verify_lms_signature(&root_top_pk, &sig0, &delegate_pk_wire)
        .map_err(|e| SignerError::new(e.code, format!("self-verify sig0 failed: {}", e.message)))?;

    let cert = CeremonyDelegationCert {
        schema: CEREMONY_DELEGATION_SCHEMA.to_string(),
        ceremony_id: root_key.ceremony_id,
        root_pubkey_blake3: root_key.pubkey_blake3,
        root_lms_algorithm: root_key.height.algorithm_label().to_string(),
        root_height: expected_lms_height_u32(root_key.height)?,
        root_leaf_q,
        delegate_id: delegate_meta.delegate_id,
        delegate_algorithm: delegate_meta.algorithm,
        delegate_height: delegate_meta.delegate_height,
        delegate_lms_pubkey_hex: delegate_meta.delegate_lms_pubkey_hex,
        delegate_pubkey_blake3: delegate_meta.delegate_pubkey_blake3,
        delegation_sig0_hex: sig0.to_hex(),
        issued_at_utc,
        state_chain_blake3,
    };
    let cert_bytes = serde_json::to_vec_pretty(&cert)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("encode delegation cert: {e}")))?;
    atomic_write_file(&req.out_delegation, &cert_bytes, 0o644)?;
    Ok(cert)
}

/// Sign a release artifact file with a delegated Level-1 LMS key (monotonic state barrier).
pub fn ceremony_sign_artifact(
    req: &CeremonySignArtifactRequest,
) -> Result<CeremonyArtifactSignature, SignerError> {
    enforce_not_in_git_repo(&req.delegate_dir, req.git_guard)?;
    ensure_private_key_dir(&req.delegate_dir)?;
    let _lock = acquire_key_dir_lock(&req.delegate_dir)?;

    let mut del_key = load_stored_key(&req.delegate_dir, ROLE_DELEGATE)?;
    let del_pk = LmsPublicKey::from_hex(&del_key.lms_pubkey_hex)
        .map_err(|e| SignerError::new(E_CEREMONY_STATE_CORRUPT, e.message))?;
    let del_i = decode_fixed_hex_16("delegate tree_i", &del_key.tree_i_hex)?;
    let del_seed = ZeroizingBytes::new(decode_fixed_hex_32("delegate seed", &del_key.seed_hex)?);
    zeroize_string(&mut del_key.seed_hex);
    let del_nodes = decode_nodes_hex(del_key.height, &del_key.tree_nodes_hex, del_pk.root())?;

    let del_raw = fs::read_to_string(&req.delegation_path).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("read delegation `{}`: {e}", req.delegation_path.display()))
    })?;
    let cert: CeremonyDelegationCert = serde_json::from_str(&del_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse delegation cert: {e}")))?;
    if cert.delegate_pubkey_blake3 != del_key.pubkey_blake3 {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation cert delegate_pubkey_blake3 disagrees with delegate_dir key",
        ));
    }
    let sig0 = LmsSignature::from_hex(&cert.delegation_sig0_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;

    let artifact_bytes = fs::read(&req.artifact_path).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("read artifact `{}`: {e}", req.artifact_path.display()))
    })?;
    let artifact_blake3 = blake3::hash(&artifact_bytes).to_hex().to_string();
    let msg = canonical_artifact_signing_message(
        &cert.root_pubkey_blake3,
        &del_key.pubkey_blake3,
        &artifact_blake3,
        &req.artifact_label,
    )?;

    let signed_at_utc = current_utc_rfc3339();
    let (delegate_leaf_q, _) = reserve_next_leaf_monotonic(
        &req.delegate_dir,
        &del_key.pubkey_blake3,
        del_key.height,
        &req.artifact_label,
        &artifact_blake3,
        req.expected_leaf_index,
        &signed_at_utc,
    )?;

    let mut sig_c = ZeroizingBytes::<32>::zeroed();
    csprng_bytes(sig_c.as_mut_slice())?;
    let sig1 = sign_lms_leaf(
        del_key.height,
        &del_i,
        del_seed.as_array(),
        &del_nodes,
        delegate_leaf_q,
        *sig_c.as_array(),
        &msg,
    )?;
    verify_lms_signature(&del_pk, &sig1, &msg)
        .map_err(|e| SignerError::new(e.code, format!("self-verify sig1 failed: {}", e.message)))?;

    let hss_signature_hex = if sig0.tree_height() == del_pk.tree_height() {
        let hss = HssSignature::from_parts(sig0, del_pk, sig1.clone())
            .map_err(|e| SignerError::new(e.code, e.message))?;
        Some(hss.to_hex())
    } else {
        None
    };

    let out = CeremonyArtifactSignature {
        schema: CEREMONY_ARTIFACT_SIG_SCHEMA.to_string(),
        root_pubkey_blake3: cert.root_pubkey_blake3,
        delegate_id: cert.delegate_id,
        delegate_pubkey_blake3: del_key.pubkey_blake3,
        root_leaf_q: cert.root_leaf_q,
        delegate_leaf_q,
        artifact_label: req.artifact_label.clone(),
        artifact_blake3,
        delegate_algorithm: del_key.height.algorithm_label().to_string(),
        delegate_sig1_hex: sig1.to_hex(),
        hss_signature_hex,
        signed_at_utc,
    };
    let out_bytes = serde_json::to_vec_pretty(&out)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("encode artifact sig: {e}")))?;
    atomic_write_file(&req.out_signature, &out_bytes, 0o644)?;
    Ok(out)
}

/// Verify a 2-level SP 800-208 `root -> delegate` (and optional `-> artifact`) chain against
/// a pinned root public key using `noble_verify_core::pqc_lms`. Zero classical cryptography permitted.
pub fn ceremony_verify(req: &CeremonyVerifyRequest) -> Result<VerifiedCeremonyChain, SignerError> {
    let root_raw = fs::read_to_string(&req.root_pubkey_path).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("read root pubkey `{}`: {e}", req.root_pubkey_path.display()))
    })?;
    let root_pub: CeremonyRootPublicKey = serde_json::from_str(&root_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse root pubkey JSON: {e}")))?;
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

    reject_classical_algorithm("root_pubkey.algorithm", &root_alg)?;
    reject_classical_algorithm("root_pubkey.root_lms_algorithm", &root_lms_algorithm)?;
    if root_schema != CEREMONY_ROOT_PUBKEY_SCHEMA || levels != HSS_L2_LEVELS {
        return Err(SignerError::new(E_CEREMONY_VERIFY_FAILED, "invalid root_pubkey schema/levels"));
    }
    let hss_pk = HssPublicKey::from_hex(&hss_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let top_pk = LmsPublicKey::from_hex(&root_lms_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let computed_root_b3 = blake3::Hash::from_bytes(hss_pk.pubkey_blake3()).to_hex().to_string();
    if hss_pk.top_pk() != &top_pk
        || root_height != expected_lms_height_u32(top_pk.tree_height())?
        || root_max_leaves != top_pk.tree_height().max_leaves()
        || root_alg != top_pk.tree_height().hss_l2_algorithm_label()
        || root_lms_algorithm != top_pk.tree_height().algorithm_label()
        || root_pubkey_blake3 != computed_root_b3
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "root_pubkey JSON fields disagree with SP 800-208 wire bytes",
        ));
    }
    let pin = req.expected_root_blake3.trim();
    if pin != computed_root_b3 {
        return Err(SignerError::new(
            E_CEREMONY_PIN_MISMATCH,
            format!("pinned root BLAKE3 `{pin}` disagrees with key `{computed_root_b3}`"),
        ));
    }

    let del_raw = fs::read_to_string(&req.delegation_path).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("read delegation `{}`: {e}", req.delegation_path.display()))
    })?;
    let cert: CeremonyDelegationCert = serde_json::from_str(&del_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse delegation JSON: {e}")))?;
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

    reject_classical_algorithm("delegation.root_lms_algorithm", &del_root_alg)?;
    reject_classical_algorithm("delegation.delegate_algorithm", &delegate_algorithm)?;
    if del_schema != CEREMONY_DELEGATION_SCHEMA
        || del_ceremony_id != ceremony_id
        || del_root_b3 != computed_root_b3
        || del_root_height != root_height
        || del_root_alg != root_lms_algorithm
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation cert root metadata disagrees with pinned root pubkey",
        ));
    }
    let delegate_pk = LmsPublicKey::from_hex(&delegate_lms_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let computed_del_b3 = blake3::Hash::from_bytes(delegate_pk.pubkey_blake3()).to_hex().to_string();
    if delegate_height != expected_lms_height_u32(delegate_pk.tree_height())?
        || delegate_algorithm != delegate_pk.tree_height().algorithm_label()
        || delegate_pubkey_blake3 != computed_del_b3
    {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation cert delegate pubkey fields disagree with LMS wire bytes",
        ));
    }
    let sig0 = LmsSignature::from_hex(&delegation_sig0_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let level0_audit = verify_lms_signature(&top_pk, &sig0, &delegate_pk.to_bytes())
        .map_err(|e| SignerError::new(e.code, e.message))?;
    if level0_audit.leaf_index_q() != root_leaf_q {
        return Err(SignerError::new(
            E_CEREMONY_VERIFY_FAILED,
            "delegation root_leaf_q disagrees with verified sig0 leaf index",
        ));
    }

    let (delegate_leaf_q, artifact_label, artifact_blake3, level1_audit, hss_l2_audit) =
        match (&req.artifact_sig_path, &req.artifact_path) {
            (None, None) => (None, None, None, None, None),
            (Some(_), None) | (None, Some(_)) => {
                return Err(SignerError::new(
                    E_SIGNER_CLI_ARGS,
                    "both --artifact-sig and --artifact must be provided together",
                ));
            }
            (Some(sig_path), Some(art_path)) => {
                let sig_raw = fs::read_to_string(sig_path).map_err(|e| {
                    SignerError::new(E_SIGNER_IO, format!("read artifact sig `{}`: {e}", sig_path.display()))
                })?;
                let art_sig: CeremonyArtifactSignature = serde_json::from_str(&sig_raw).map_err(|e| {
                    SignerError::new(E_SIGNER_BAD_JSON, format!("parse artifact sig JSON: {e}"))
                })?;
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
                reject_classical_algorithm("artifact_sig.delegate_algorithm", &art_del_alg)?;
                if art_schema != CEREMONY_ARTIFACT_SIG_SCHEMA
                    || art_root_b3 != computed_root_b3
                    || art_del_id != delegate_id
                    || art_del_b3 != computed_del_b3
                    || art_root_q != root_leaf_q
                    || art_del_alg != delegate_algorithm
                {
                    return Err(SignerError::new(
                        E_CEREMONY_VERIFY_FAILED,
                        "artifact signature metadata disagrees with root/delegation chain",
                    ));
                }
                let art_bytes = fs::read(art_path).map_err(|e| {
                    SignerError::new(E_SIGNER_IO, format!("read artifact `{}`: {e}", art_path.display()))
                })?;
                let actual_art_b3 = blake3::hash(&art_bytes).to_hex().to_string();
                if actual_art_b3 != artifact_blake3 {
                    return Err(SignerError::new(
                        E_CEREMONY_VERIFY_FAILED,
                        format!("artifact BLAKE3 mismatch: file `{actual_art_b3}` != signed `{artifact_blake3}`"),
                    ));
                }
                let msg = canonical_artifact_signing_message(
                    &computed_root_b3,
                    &computed_del_b3,
                    &artifact_blake3,
                    &artifact_label,
                )?;
                let sig1 = LmsSignature::from_hex(&delegate_sig1_hex)
                    .map_err(|e| SignerError::new(e.code, e.message))?;
                let l1_audit = verify_lms_signature(&delegate_pk, &sig1, &msg)
                    .map_err(|e| SignerError::new(e.code, e.message))?;
                if l1_audit.leaf_index_q() != delegate_leaf_q {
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
                    let hss_sig = HssSignature::from_hex(hss_hex)
                        .map_err(|e| SignerError::new(e.code, e.message))?;
                    let audit = verify_hss_signature(&hss_pk, &msg, &hss_sig)
                        .map_err(|e| SignerError::new(e.code, e.message))?;
                    if audit.level0_leaf_q() != root_leaf_q
                        || audit.level1_leaf_q() != delegate_leaf_q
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
                    Some(delegate_leaf_q),
                    Some(artifact_label),
                    Some(artifact_blake3),
                    Some(l1_audit),
                    hss_audit,
                )
            }
        };

    Ok(VerifiedCeremonyChain {
        verified: true,
        ceremony_id,
        owner,
        root_pubkey_blake3: computed_root_b3,
        root_height,
        root_leaf_q,
        delegate_id,
        delegate_pubkey_blake3: computed_del_b3,
        delegate_height,
        delegate_leaf_q,
        artifact_label,
        artifact_blake3,
        level0_audit,
        level1_audit,
        hss_l2_audit,
    })
}
