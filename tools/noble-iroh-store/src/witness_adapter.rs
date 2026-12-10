#![forbid(unsafe_code)]
//! Subprocess boundary adapter bridging `AdmissionVerifierPort` to `noble-witness-check`.
//!
//! Supports two live-replayed subprocess verification modes:
//! 1. `SubprocessWitnessVerifier` (`verify-option-b-export --live-replay`)
//! 2. `SubprocessPackageSoVerifier` (`verify-package-so --require-replayed`)
//!
//! Strictly enforces Invariant #1 (Consumer-Owned Statement & Receipt Binding) and
//! Invariant #15 (Commit-Bound Receipts & Honest Labels):
//! - NEVER fabricates `status: "verified"` or `independent_kernel_verified: true`.
//! - ALWAYS invokes `noble-witness-check` across an explicit OS process boundary.
//! - Rejects `format_validated_unreplayed`, `offline_symbol_receipts_format_validated`,
//!   `admitted: false`, `live_replayed: false`, `unverified_text_bytes > 0`,
//!   `wx_clean: false`, non-zero exit status, duplicate JSON keys, or mismatched
//!   `artifact_blake3` / `so_blake3` fail-closed.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::Deserialize;

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort,
    Blake3Hex32, ImplBundle,
};
use crate::fs_slot::{
    reject_symlink_in_path, resolve_out_dir_path, verify_existing_dir_no_symlinks,
    write_new_nofollow_temp_mode,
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

/// Configuration for invoking out-of-tree `noble-witness-check verify-package-so --require-replayed`.
#[derive(Debug, Clone)]
pub struct PackageSoWitnessConfig {
    pub binary_path: PathBuf,
    pub manifest_path: PathBuf,
    pub lms_pubkey_hex: String,
    pub symbol_receipts_path: PathBuf,
    pub symbol_exports_dir: PathBuf,
    pub lean_bin: Option<PathBuf>,
    pub nanoda_bin: Option<PathBuf>,
    pub con_ron_bin: Option<PathBuf>,
    pub leanchecker_paranoid_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub staging_dir: PathBuf,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-option-b-export` stdout.
/// Not a proof witness type; validated immediately and discarded.
#[derive(Debug, Deserialize)]
struct WitnessCheckStdoutWire {
    status: String,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    artifact_blake3: String,
    verification_mode: Option<String>,
    export_blake3: Option<String>,
}

/// Untrusted JSON nested `symbol_receipts` summary parsed from `verify-package-so` stdout.
#[derive(Debug, Deserialize)]
struct PackageSoSymbolReceiptsWire {
    exported_symbol_count: usize,
    verified_symbol_count: usize,
    all_exported_symbols_bound: bool,
    live_replayed: Option<bool>,
    bundle_blake3: Option<String>,
}

/// Untrusted JSON output wire struct parsed from `noble-witness-check verify-package-so` stdout.
/// Not a proof witness type; validated immediately and discarded.
#[derive(Debug, Deserialize)]
struct PackageSoStdoutWire {
    status: String,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    so_blake3: String,
    abi_id: Option<String>,
    verification_mode: Option<String>,
    symbol_receipts: Option<PackageSoSymbolReceiptsWire>,
}

/// Real subprocess verifier calling `noble-witness-check verify-option-b-export --live-replay`.
#[derive(Debug, Clone)]
pub struct SubprocessWitnessVerifier {
    config: WitnessCheckConfig,
}

impl SubprocessWitnessVerifier {
    pub fn new(config: WitnessCheckConfig) -> Self {
        Self { config }
    }
}

/// Real subprocess verifier calling `noble-witness-check verify-package-so --require-replayed`.
#[derive(Debug, Clone)]
pub struct SubprocessPackageSoVerifier {
    config: PackageSoWitnessConfig,
}

impl SubprocessPackageSoVerifier {
    pub fn new(config: PackageSoWitnessConfig) -> Self {
        Self { config }
    }
}

fn prepare_staging_dir(dir: &Path) -> Result<PathBuf, String> {
    let resolved = resolve_out_dir_path(dir).map_err(|e| e.to_string())?;
    reject_symlink_in_path(&resolved, true).map_err(|e| e.to_string())?;
    fs::create_dir_all(&resolved)
        .map_err(|e| format!("failed creating staging dir `{}`: {e}", resolved.display()))?;
    verify_existing_dir_no_symlinks(&resolved).map_err(|e| e.to_string())?;
    Ok(resolved)
}

fn cleanup_staged_file(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed removing staged file `{}`: {e}", path.display())),
    }
}

/// Strictly validate exit code + stdout JSON from `noble-witness-check verify-option-b-export`
/// and bind the verdict to `bundle`.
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

/// Strictly validate exit code + stdout JSON from `noble-witness-check verify-package-so --require-replayed`
/// and bind the verdict to `bundle`.
pub fn parse_package_so_witness_output(
    exit_code: Option<i32>,
    stdout: &[u8],
    bundle: &ImplBundle,
) -> AdmissionVerdict {
    if exit_code != Some(0) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NONZERO_EXIT".to_string(),
            reason: format!("noble-witness-check verify-package-so exited with {:?}", exit_code),
        };
    }

    if let Err(err) = reject_duplicate_json_keys(stdout) {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_JSON_STRUCTURE".to_string(),
            reason: err.to_string(),
        };
    }

    let parsed: PackageSoStdoutWire = match serde_json::from_slice(stdout) {
        Ok(v) => v,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_JSON_PARSE".to_string(),
                reason: format!("failed to parse verify-package-so JSON: {err}"),
            };
        }
    };

    let PackageSoStdoutWire {
        status,
        admitted,
        verified,
        live_replayed,
        independent_kernel_verified,
        unverified_text_bytes,
        wx_clean,
        so_blake3,
        abi_id,
        verification_mode,
        symbol_receipts,
    } = parsed;

    if status == "offline_symbol_receipts_format_validated"
        || status == "format_validated_unreplayed"
    {
        return AdmissionVerdict::Rejected {
            code: "E_UNREPLAYED_STATUS".to_string(),
            reason: format!("offline/unreplayed status `{status}` cannot be admitted"),
        };
    }

    if status != "verified_live_replayed"
        || !admitted
        || !verified
        || !live_replayed
        || !independent_kernel_verified
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_NOT_ADMITTED".to_string(),
            reason: format!(
                "verify-package-so did not grant live-replayed admission (status={status}, admitted={admitted}, verified={verified}, live_replayed={live_replayed}, independent_kernel_verified={independent_kernel_verified})"
            ),
        };
    }

    if unverified_text_bytes != 0 {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_UNVERIFIED_TEXT_BYTES".to_string(),
            reason: format!(
                "verify-package-so reported non-zero unverified_text_bytes={unverified_text_bytes}"
            ),
        };
    }

    if !wx_clean {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_WX_VIOLATION".to_string(),
            reason: "verify-package-so reported wx_clean=false".to_string(),
        };
    }

    let checked_so_hash = match Blake3Hex32::parse_hex(&so_blake3) {
        Ok(h) => h,
        Err(err) => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_BAD_ARTIFACT_HASH".to_string(),
                reason: err.to_string(),
            };
        }
    };

    if &checked_so_hash != bundle.artifact_blake3() {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SO_HASH_MISMATCH".to_string(),
            reason: format!(
                "checker so_blake3 `{}` != bundle artifact_blake3 `{}`",
                checked_so_hash.to_hex(),
                bundle.artifact_blake3().to_hex()
            ),
        };
    }

    if let Some(ref abi_hex) = abi_id {
        let checked_abi = match AbiId::parse_hex(abi_hex) {
            Ok(a) => a,
            Err(err) => {
                return AdmissionVerdict::Rejected {
                    code: "E_WITNESS_ABI_MISMATCH".to_string(),
                    reason: format!("invalid checker abi_id `{abi_hex}`: {err}"),
                };
            }
        };
        if &checked_abi != bundle.abi_id() {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_ABI_MISMATCH".to_string(),
                reason: format!(
                    "checker abi_id `{}` != bundle abi_id `{}`",
                    checked_abi.to_hex(),
                    bundle.abi_id().to_hex()
                ),
            };
        }
    }

    let sr = match symbol_receipts {
        Some(sr) => sr,
        None => {
            return AdmissionVerdict::Rejected {
                code: "E_WITNESS_MISSING_SYMBOL_RECEIPTS".to_string(),
                reason: "verify-package-so output missing symbol_receipts summary".to_string(),
            };
        }
    };

    let PackageSoSymbolReceiptsWire {
        exported_symbol_count,
        verified_symbol_count,
        all_exported_symbols_bound,
        live_replayed: sr_live_replayed,
        bundle_blake3: sr_bundle_blake3,
    } = sr;

    if !all_exported_symbols_bound
        || exported_symbol_count == 0
        || exported_symbol_count != verified_symbol_count
        || sr_live_replayed == Some(false)
    {
        return AdmissionVerdict::Rejected {
            code: "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE".to_string(),
            reason: format!(
                "symbol_receipts not fully bound & live replayed (bound={all_exported_symbols_bound}, exported={exported_symbol_count}, verified={verified_symbol_count}, sr_live_replayed={sr_live_replayed:?})"
            ),
        };
    }

    let mode_str = verification_mode.unwrap_or_else(|| "live_option_b_dual_kernel_replayed".to_string());
    let sr_b3 = sr_bundle_blake3.unwrap_or_else(|| "unreported".to_string());
    let summary = format!(
        "noble-witness-check:verify-package-so:{mode_str}:syms={verified_symbol_count}/{exported_symbol_count}:bundle={sr_b3}"
    );

    AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
        bundle.abi_id().clone(),
        checked_so_hash,
        bundle.bundle_blake3().clone(),
        bundle.claimed_step_bound(),
        bundle.claimed_stack_bytes(),
        summary,
    ))
}

impl AdmissionVerifierPort for SubprocessWitnessVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let staging_dir = match prepare_staging_dir(&self.config.staging_dir) {
            Ok(d) => d,
            Err(reason) => {
                return AdmissionVerdict::Rejected {
                    code: "E_STAGING_DIR".to_string(),
                    reason,
                };
            }
        };

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let ndjson_path = staging_dir.join(format!(
            "candidate-{}-{}-{seq}.ndjson",
            std::process::id(),
            bundle.bundle_blake3().to_hex()
        ));

        if let Err(reason) =
            write_new_nofollow_temp_mode(&ndjson_path, bundle.witness_payload().as_bytes(), None)
        {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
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
        if let Err(cleanup_err) = cleanup_staged_file(&ndjson_path) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_CLEANUP".to_string(),
                reason: cleanup_err,
            };
        }

        match output_res {
            Ok(out) => parse_witness_check_output(out.status.code(), &out.stdout, bundle),
            Err(err) => AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPAWN".to_string(),
                reason: format!("failed invoking noble-witness-check: {err}"),
            },
        }
    }
}

impl AdmissionVerifierPort for SubprocessPackageSoVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let staging_dir = match prepare_staging_dir(&self.config.staging_dir) {
            Ok(d) => d,
            Err(reason) => {
                return AdmissionVerdict::Rejected {
                    code: "E_STAGING_DIR".to_string(),
                    reason,
                };
            }
        };

        let seq = NEXT_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let so_path = staging_dir.join(format!(
            "candidate-{}-{}-{seq}.so",
            std::process::id(),
            bundle.bundle_blake3().to_hex()
        ));

        if let Err(reason) = write_new_nofollow_temp_mode(&so_path, bundle.artifact_bytes(), None) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_WRITE".to_string(),
                reason,
            };
        }

        let mut cmd = Command::new(&self.config.binary_path);
        cmd.arg("verify-package-so")
            .arg("--so")
            .arg(&so_path)
            .arg("--manifest")
            .arg(&self.config.manifest_path)
            .arg("--lms-pubkey-hex")
            .arg(&self.config.lms_pubkey_hex)
            .arg("--symbol-receipts")
            .arg(&self.config.symbol_receipts_path)
            .arg("--symbol-exports-dir")
            .arg(&self.config.symbol_exports_dir)
            .arg("--require-replayed")
            .arg("--timeout-ms")
            .arg(self.config.timeout_ms.to_string());

        if let Some(lean_bin) = &self.config.lean_bin {
            cmd.arg("--lean-bin").arg(lean_bin);
        }
        if let Some(nanoda_bin) = &self.config.nanoda_bin {
            cmd.arg("--nanoda-bin").arg(nanoda_bin);
        }
        if let Some(con_ron_bin) = &self.config.con_ron_bin {
            cmd.arg("--con-ron-bin").arg(con_ron_bin);
        }
        if let Some(paranoid_bin) = &self.config.leanchecker_paranoid_bin {
            cmd.arg("--leanchecker-paranoid-bin").arg(paranoid_bin);
        }

        let output_res = cmd.output();
        if let Err(cleanup_err) = cleanup_staged_file(&so_path) {
            return AdmissionVerdict::Rejected {
                code: "E_STAGING_CLEANUP".to_string(),
                reason: cleanup_err,
            };
        }

        match output_res {
            Ok(out) => parse_package_so_witness_output(out.status.code(), &out.stdout, bundle),
            Err(err) => AdmissionVerdict::Rejected {
                code: "E_WITNESS_SPAWN".to_string(),
                reason: format!("failed invoking noble-witness-check verify-package-so: {err}"),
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
            artifact_bytes: vec![0x7f, b'E', b'L', b'F', 0x31, 0xc0, 0xc3],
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

    #[test]
    fn package_so_admits_only_verified_live_replayed_all_symbols_bound_zero_unverified() {
        let bundle = sample_bundle();
        let ok_json = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "so_blake3": bundle.artifact_blake3().to_hex(),
            "abi_id": bundle.abi_id().to_hex(),
            "verification_mode": "live_option_b_dual_kernel_replayed",
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true,
                "live_replayed": true,
                "bundle_blake3": Blake3Hex32::of_bytes(b"sym-bundle").to_hex()
            }
        });
        let raw = serde_json::to_vec(&ok_json).unwrap();
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &raw, &bundle),
            AdmissionVerdict::Verified(_)
        ));
    }

    #[test]
    fn package_so_rejects_offline_unreplayed_unverified_text_wx_mismatch_and_dup_keys() {
        let bundle = sample_bundle();
        let art = bundle.artifact_blake3().to_hex();

        let offline = serde_json::json!({
            "status": "offline_symbol_receipts_format_validated",
            "admitted": false,
            "verified": false,
            "live_replayed": false,
            "independent_kernel_verified": false,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&offline).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_UNREPLAYED_STATUS"
        ));

        let not_replayed = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": false,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&not_replayed).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NOT_ADMITTED"
        ));

        let unverified_text = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 16,
            "wx_clean": true,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&unverified_text).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_UNVERIFIED_TEXT_BYTES"
        ));

        let wx_bad = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": false,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&wx_bad).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_WX_VIOLATION"
        ));

        let wrong_hash = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "so_blake3": Blake3Hex32::of_bytes(b"different-so").to_hex(),
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 4,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&wrong_hash).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SO_HASH_MISMATCH"
        ));

        let partial_syms = serde_json::json!({
            "status": "verified_live_replayed",
            "admitted": true,
            "verified": true,
            "live_replayed": true,
            "independent_kernel_verified": true,
            "unverified_text_bytes": 0,
            "wx_clean": true,
            "so_blake3": art,
            "symbol_receipts": {
                "exported_symbol_count": 4,
                "verified_symbol_count": 3,
                "all_exported_symbols_bound": true
            }
        });
        assert!(matches!(
            parse_package_so_witness_output(Some(0), &serde_json::to_vec(&partial_syms).unwrap(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_SYMBOL_RECEIPTS_INCOMPLETE"
        ));

        let dup_raw = format!(
            "{{\"status\":\"rejected\",\"status\":\"verified_live_replayed\",\"admitted\":true,\"verified\":true,\"live_replayed\":true,\"independent_kernel_verified\":true,\"unverified_text_bytes\":0,\"wx_clean\":true,\"so_blake3\":\"{art}\",\"symbol_receipts\":{{\"exported_symbol_count\":1,\"verified_symbol_count\":1,\"all_exported_symbols_bound\":true}}}}"
        );
        assert!(matches!(
            parse_package_so_witness_output(Some(0), dup_raw.as_bytes(), &bundle),
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_JSON_STRUCTURE"
        ));
    }
}
