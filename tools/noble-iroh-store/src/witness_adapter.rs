#![forbid(unsafe_code)]
//! Subprocess boundary adapter bridging `AdmissionVerifierPort` to `noble-witness-check`.
//!
//! Strictly enforces Invariant #1 (Consumer-Owned Statement & Receipt Binding) and
//! Invariant #15 (Commit-Bound Receipts & Honest Labels):
//! - NEVER fabricates `status: "verified"` or `independent_kernel_verified: true`.
//! - ALWAYS invokes `noble-witness-check` across an explicit OS process boundary.
//! - Rejects `format_validated_unreplayed`, `admitted: false`, non-zero exit status,
//!   duplicate JSON keys, or mismatched `artifact_blake3` fail-closed.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::Deserialize;

use crate::core::{
    reject_duplicate_json_keys, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort,
    Blake3Hex32, ImplBundle,
};

static NEXT_STAGING_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for invoking out-of-tree `noble-witness-check verify-option-b-export --live-replay`.
#[derive(Debug, Clone)]
pub struct WitnessCheckConfig {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub lms_pubkey_hex: String,
    pub target_theorem: String,
    pub artifact_def: String,
    pub candidate_ssa_blake3: String,
    pub expected_prop_merkle: String,
    pub lean_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub staging_dir: PathBuf,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check` stdout.
/// Not a proof witness type; validated immediately and discarded.
#[derive(Debug, Deserialize)]
struct WitnessCheckStdoutWire {
    status: String,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    artifact_blake3: String,
    #[serde(default)]
    verification_mode: Option<String>,
    #[serde(default)]
    export_blake3: Option<String>,
}

/// Real subprocess verifier calling `noble-witness-check` across the process boundary.
#[derive(Debug, Clone)]
pub struct SubprocessWitnessVerifier {
    config: WitnessCheckConfig,
}

impl SubprocessWitnessVerifier {
    pub fn new(config: WitnessCheckConfig) -> Self {
        Self { config }
    }
}

/// Strictly validate exit code + stdout JSON from `noble-witness-check` and bind
/// the verdict to `bundle`.
pub fn parse_witness_check_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!("noble-witness-check exited with {:?}", exit_code),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(stdout) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_JSON_STRUCTURE".to_string(),
            reason: err.to_string(),
        };
    }

    let parsed: WitnessCheckStdoutWire = match serde_json::from_slice(stdout) {
        Ok(v) => v,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_JSON_PARSE".to_string(),
                reason: format!("failed to parse noble-witness-check JSON: {err}"),
            };
        }
    };

    let WitnessCheckStdoutWire {
        status,
        admitted,
        verified,
        live_replayed,
        independent_kernel_verified,
        artifact_blake3,
        verification_mode,
        export_blake3,
    } = parsed;

    if status == "format_validated_unreplayed" {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: "format_validated_unreplayed cannot be promoted to an admitted slot"
                .to_string(),
        };
    }

    if status != "verified" || !admitted || !verified || !live_replayed || !independent_kernel_verified
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NOT_ADMITTED".to_string(),
            reason: format!(
                "checker did not grant live-replayed admission (status={status}, admitted={admitted}, verified={verified}, live_replayed={live_replayed}, independent_kernel_verified={independent_kernel_verified})"
            ),
        };
    }

    let checked_artifact = match Blake3Hex32::parse_hex(&artifact_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: err.to_string(),
            };
        }
    };

    if &checked_artifact != bundle.artifact_blake3() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_ARTIFACT_MISMATCH".to_string(),
            reason: format!(
                "checker artifact_blake3 `{}` != bundle artifact_blake3 `{}`",
                checked_artifact.to_hex(),
                bundle.artifact_blake3().to_hex()
            ),
        };
    }

    let mode_str = verification_mode.unwrap_or_else(|| "live_replayed".to_string());
    let export_str = export_blake3.unwrap_or_else(|| "unreported".to_string());
    let summary = format!("noble-witness-check:{mode_str}:export={export_str}");

    AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
        bundle.abi_id().clone(),
        checked_artifact,
        bundle.bundle_blake3().clone(),
        bundle.claimed_step_bound(),
        bundle.claimed_stack_bytes(),
        summary,
    ))
}

impl AdmissionVerifierPort for SubprocessWitnessVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        if let Err(err) = fs::create_dir_all(&self.config.staging_dir) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_DIR".to_string(),
                reason: format!("failed creating staging dir: {err}"),
            };
        }

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let ndjson_path = self.config.staging_dir.join(format!(
            "candidate-{}-{}-{seq}.ndjson",
            std::process::id(),
            bundle.bundle_blake3().to_hex()
        ));

        if let Err(err) = fs::write(&ndjson_path, bundle.witness_payload().as_bytes()) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason: format!("failed writing candidate witness payload: {err}"),
            };
        }

        let mut cmd = Command::new(&self.config.binary_path);
        cmd.arg("verify-option-b-export")
            .arg("--live-replay")
            .arg("--ndjson")
            .arg(&ndjson_path)
            .arg("--manifest")
            .arg(&self.config.manifest_path)
            .arg("--lms-pubkey-hex")
            .arg(&self.config.lms_pubkey_hex)
            .arg("--target-theorem")
            .arg(&self.config.target_theorem)
            .arg("--artifact-def")
            .arg(&self.config.artifact_def)
            .arg("--artifact-len")
            .arg(bundle.artifact_bytes().len().to_string())
            .arg("--candidate-ssa-blake3")
            .arg(&self.config.candidate_ssa_blake3)
            .arg("--artifact-blake3")
            .arg(bundle.artifact_blake3().to_hex())
            .arg("--expected-prop-merkle")
            .arg(&self.config.expected_prop_merkle)
            .arg("--timeout-ms")
            .arg(self.config.timeout_ms.to_string());

        if let Some(lean_bin) = &self.config.lean_bin {
            cmd.arg("--lean-bin").arg(lean_bin);
        }

        let output_res = cmd.output();
        let _ = fs::remove_file(&ndjson_path);

        match output_res {
            Ok(out) => parse_witness_check_output(out.status.code(), &out.stdout, bundle),
            Err(err) => AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPAWN".to_string(),
                reason: format!("failed invoking noble-witness-check: {err}"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{AbiId, ContractId, ImplBundleParams, IsaTarget, SpecId};

    fn sample_bundle() -> ImplBundle {
        ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"contract")),
            abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"abi")),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 64,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "{\"export\":\"ndjson\"}".to_string(),
        })
        .unwrap()
    }

    #[test]
    fn admits_only_live_replayed_verified_matching_artifact() {
        let bundle = sample_bundle();
        let ok_json = serde_json::json!({
            "status": "verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "artifact_blake3": bundle.artifact_blake3().to_hex(),
            "verification_mode": "triple_kernel_live_replayed",
            "export_blake3": Blake3Hex32::of_bytes(b"exp").to_hex()
        });
        let raw = serde_json::to_vec(&ok_json).unwrap();
        let verdict = parse_witness_check_output(Some(0), &raw, &bundle);
        assert!(matches!(verdict, AdmissionVerdict::Verified(_)));
    }

    #[test]
    fn rejects_format_validated_unreplayed_fail_closed() {
        let bundle = sample_bundle();
        let unreplayed_json = serde_json::json!({
            "status": "format_validated_unreplayed",
            "admitted": false,
            "verified": false,
            "live_replayed": false,
            "independent_kernel_verified": false,
            "artifact_blake3": bundle.artifact_blake3().to_hex()
        });
        let raw = serde_json::to_vec(&unreplayed_json).unwrap();
        let verdict = parse_witness_check_output(Some(0), &raw, &bundle);
        assert!(matches!(
            verdict,
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_UNREPLAYED_STATUS"
        ));
    }

    #[test]
    fn rejects_nonzero_exit_mismatch_and_duplicate_keys() {
        let bundle = sample_bundle();
        let ok_json = serde_json::json!({
            "status": "verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "artifact_blake3": bundle.artifact_blake3().to_hex()
        });
        let raw = serde_json::to_vec(&ok_json).unwrap();
        assert!(matches!(
            parse_witness_check_output(Some(1), &raw, &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NONZERO_EXIT"
        ));

        let wrong_art = serde_json::json!({
            "status": "verified",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "artifact_blake3": Blake3Hex32::of_bytes(b"other").to_hex()
        });
        assert!(matches!(
            parse_witness_check_output(Some(0), &serde_json::to_vec(&wrong_art).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_ARTIFACT_MISMATCH"
        ));

        let dup_raw = format!(
            "{{\"status\":\"rejected\",\"status\":\"verified\",\"admitted\":true,\"verified\":true,\"live_replayed\":true,\"independent_kernel_verified\":true,\"artifact_blake3\":\"{}\"}}",
            bundle.artifact_blake3().to_hex()
        );
        assert!(matches!(
            parse_witness_check_output(Some(0), dup_raw.as_bytes(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_JSON_STRUCTURE"
        ));
    }

    #[test]
    fn missing_witness_binary_fails_closed() {
        let bundle = sample_bundle();
        let verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
            binary_path: PathBuf::from("nonexistent-noble-witness-check-bin"),
            manifest_path: PathBuf::from("manifest.json"),
            lms_pubkey_hex: "00".repeat(32),
            target_theorem: "t".to_string(),
            artifact_def: "a".to_string(),
            candidate_ssa_blake3: Blake3Hex32::of_bytes(b"ssa").to_hex(),
            expected_prop_merkle: Blake3Hex32::of_bytes(b"prop").to_hex(),
            lean_bin: None,
            timeout_ms: 5_000,
            staging_dir: std::env::temp_dir().join("noble-iroh-store-test-staging"),
        });
        assert!(matches!(
            verifier.verify_bundle(&bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SPAWN"
        ));
    }
}
