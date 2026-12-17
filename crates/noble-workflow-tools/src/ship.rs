#![forbid(unsafe_code)]
//! Post-Quantum `noble ship` Signed `impl_cert` Pipeline (`LMS_SHAKE_M32_H5`).
//!
//! Ports `tools/noble-ship/noble-ship.mjs`:
//! - Strictly rejects all classical signature algorithms (`ed25519`, `rsa`, `ecdsa`, `secp256*`,
//!   `schnorr`, etc.) with `E_SHIP_CLASSICAL_SIG_FORBIDDEN`.
//! - Uses `noble_verify_core::pqc_lms::verify_lms_signature` (`#![no_std]`, zero `unsafe`) for
//!   cryptographic NIST SP 800-208 `LMS_SHAKE_M32_H5` verification (`E_SHIP_BAD_SIGNATURE`).

use std::fs;

use noble_spec_dossier::canon::canonicalize_serde_value;
use noble_verify_core::pqc_lms::{
    decode_hex, encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::common::{blake3_hex, LmsH5Signer, ParsedArgs};

pub const PQ_SIGNATURE_ALGORITHM: &str = "lms_shake_m32_h5";
pub const PQ_LMS_PARAMETERS: &str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
pub const SHIP_LMS_SIGNING_DOMAIN: &str = "noble-ship-impl-cert-lms/v1";
pub const E_SHIP_BAD_SIGNATURE: &str = "E_SHIP_BAD_SIGNATURE";
pub const E_SHIP_CLASSICAL_SIG_FORBIDDEN: &str = "E_SHIP_CLASSICAL_SIG_FORBIDDEN";
pub const E_SHIP_UNTRUSTED_PUBKEY: &str = "E_SHIP_UNTRUSTED_PUBKEY";

const FORBIDDEN_CLASSICAL_PREFIXES: &[&str] = &[
    "ed25519", "ed448", "rsa", "rs256", "rs384", "rs512", "ps256", "ps384", "ps512", "ecdsa",
    "es256", "es384", "es512", "secp256", "p256", "p384", "p521", "dsa", "schnorr",
];

pub fn is_forbidden_classical_algorithm(alg: &str) -> bool {
    let norm = alg.trim().to_ascii_lowercase();
    FORBIDDEN_CLASSICAL_PREFIXES
        .iter()
        .any(|p| norm == *p || norm.starts_with(p))
}

pub fn build_impl_cert_signing_message(payload_blake3_hex: &str) -> Result<Vec<u8>, String> {
    let digest_bytes = decode_hex(payload_blake3_hex)
        .map_err(|_| format!("{E_SHIP_BAD_SIGNATURE}: invalid 64-hex payload_blake3"))?;
    if digest_bytes.len() != 32 {
        return Err(format!(
            "{E_SHIP_BAD_SIGNATURE}: payload_blake3 must be 32 bytes"
        ));
    }
    let mut msg = Vec::with_capacity(SHIP_LMS_SIGNING_DOMAIN.len() + 1 + 32);
    msg.extend_from_slice(SHIP_LMS_SIGNING_DOMAIN.as_bytes());
    msg.push(0);
    msg.extend_from_slice(&digest_bytes);
    Ok(msg)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedShipImplCert {
    pub schema: String,
    pub signature_algorithm: String,
    pub lms_parameters: String,
    pub payload_blake3: String,
    pub pubkey_hex: String,
    pub signature_hex: String,
    pub payload: Value,
}

pub fn sign_ship_impl_cert(
    signer: &mut LmsH5Signer,
    leaf_q: u32,
    payload: Value,
) -> Result<SignedShipImplCert, String> {
    let canon = canonicalize_serde_value(&payload)
        .map_err(|e| format!("Canonicalization error: {e}"))?;
    let payload_blake3 = blake3_hex(canon.as_str().as_bytes());
    let msg = build_impl_cert_signing_message(&payload_blake3)?;
    let sig = signer.sign(leaf_q, &msg)?;
    Ok(SignedShipImplCert {
        schema: "noble-ship-signed-impl-cert/v1".to_string(),
        signature_algorithm: PQ_SIGNATURE_ALGORITHM.to_string(),
        lms_parameters: PQ_LMS_PARAMETERS.to_string(),
        payload_blake3,
        pubkey_hex: signer.public_key_hex(),
        signature_hex: encode_hex(&sig),
        payload,
    })
}

pub fn verify_signed_ship_impl_cert(
    cert: &SignedShipImplCert,
    trusted_pubkeys_hex: &[&str],
) -> Result<String, String> {
    if is_forbidden_classical_algorithm(&cert.signature_algorithm) {
        return Err(format!(
            "{E_SHIP_CLASSICAL_SIG_FORBIDDEN}: classical algorithm '{}' is forbidden; require {PQ_SIGNATURE_ALGORITHM}",
            cert.signature_algorithm
        ));
    }
    if cert.signature_algorithm != PQ_SIGNATURE_ALGORITHM {
        return Err(format!(
            "{E_SHIP_BAD_SIGNATURE}: unsupported signature_algorithm '{}'",
            cert.signature_algorithm
        ));
    }
    if trusted_pubkeys_hex.is_empty() {
        return Err(format!(
            "{E_SHIP_UNTRUSTED_PUBKEY}: caller must supply at least one pinned trusted LMS public key"
        ));
    }
    let pk_bytes = decode_hex(&cert.pubkey_hex)
        .map_err(|_| format!("{E_SHIP_BAD_SIGNATURE}: invalid pubkey_hex"))?;
    let mut matched_trusted_pk: Option<LmsPublicKey> = None;
    for trusted_hex in trusted_pubkeys_hex {
        let trusted_bytes = decode_hex(trusted_hex.trim())
            .map_err(|_| format!("{E_SHIP_UNTRUSTED_PUBKEY}: invalid trusted pubkey_hex"))?;
        let trusted_pk = LmsPublicKey::from_bytes(&trusted_bytes).map_err(|e| {
            format!("{E_SHIP_UNTRUSTED_PUBKEY}: invalid trusted LMS public key: {e:?}")
        })?;
        if trusted_bytes == pk_bytes {
            matched_trusted_pk = Some(trusted_pk);
        }
    }
    let pk = matched_trusted_pk.ok_or_else(|| {
        format!(
            "{E_SHIP_UNTRUSTED_PUBKEY}: certificate pubkey_hex does not match any caller-pinned trusted public key"
        )
    })?;

    let canon = canonicalize_serde_value(&cert.payload)
        .map_err(|e| format!("{E_SHIP_BAD_SIGNATURE}: canonicalization failed: {e}"))?;
    let computed_b3 = blake3_hex(canon.as_str().as_bytes());
    if computed_b3 != cert.payload_blake3 {
        return Err(format!(
            "{E_SHIP_BAD_SIGNATURE}: payload_blake3 mismatch ({computed_b3} != {})",
            cert.payload_blake3
        ));
    }
    let msg = build_impl_cert_signing_message(&cert.payload_blake3)?;
    let sig_bytes = decode_hex(&cert.signature_hex)
        .map_err(|_| format!("{E_SHIP_BAD_SIGNATURE}: invalid signature_hex"))?;
    let sig = LmsSignature::from_bytes(&sig_bytes)
        .map_err(|e| format!("{E_SHIP_BAD_SIGNATURE}: invalid LMS signature: {e:?}"))?;
    verify_lms_signature(&pk, &sig, &msg)
        .map_err(|e| format!("{E_SHIP_BAD_SIGNATURE}: LMS verification failed: {e:?}"))?;
    Ok(computed_b3)
}

pub fn run_ship_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools ship <verify-cert --in CERT.json (--trusted-pubkey HEX | --trusted-pubkey-file FILE) | sign-demo --in PAYLOAD.json [--leaf 0]>"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    let in_path = parsed
        .get("in")
        .or_else(|| parsed.positionals.first().map(String::as_str))
        .ok_or_else(|| "ship requires --in <file.json>".to_string())?;
    let raw = fs::read_to_string(in_path).map_err(|e| format!("Failed reading {in_path}: {e}"))?;

    match args[0].as_str() {
        "verify-cert" => {
            let mut trusted_owned: Vec<String> = Vec::new();
            if let Some(pk_hex) = parsed.get("trusted-pubkey") {
                for entry in pk_hex.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    trusted_owned.push(entry.to_string());
                }
            }
            if let Some(pk_file) = parsed.get("trusted-pubkey-file") {
                let raw_keys = fs::read_to_string(pk_file)
                    .map_err(|e| format!("Failed reading trusted pubkey file {pk_file}: {e}"))?;
                for line in raw_keys
                    .lines()
                    .map(str::trim)
                    .filter(|s| !s.is_empty() && !s.starts_with('#'))
                {
                    trusted_owned.push(line.to_string());
                }
            }
            if trusted_owned.is_empty() {
                return Err(format!(
                    "{E_SHIP_UNTRUSTED_PUBKEY}: verify-cert requires --trusted-pubkey <HEX> or --trusted-pubkey-file <FILE>"
                ));
            }
            let trusted_refs: Vec<&str> = trusted_owned.iter().map(String::as_str).collect();
            let cert: SignedShipImplCert =
                serde_json::from_str(&raw).map_err(|e| format!("Invalid cert JSON: {e}"))?;
            let digest = verify_signed_ship_impl_cert(&cert, &trusted_refs)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": true,
                    "signature_algorithm": cert.signature_algorithm,
                    "lms_parameters": cert.lms_parameters,
                    "payload_blake3": digest,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "sign-demo" => {
            let payload: Value =
                serde_json::from_str(&raw).map_err(|e| format!("Invalid payload JSON: {e}"))?;
            let leaf = parsed.get_u64("leaf")?.unwrap_or(0) as u32;
            let mut signer = LmsH5Signer::deterministic_factory_signer();
            let signed = sign_ship_impl_cert(&mut signer, leaf, payload)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&signed).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        other => Err(format!(
            "Unknown ship subcommand '{other}' (expected verify-cert or sign-demo)"
        )),
    }
}
