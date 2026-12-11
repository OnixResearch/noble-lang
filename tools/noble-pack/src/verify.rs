use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::Serialize;

use crate::format::{hex_encode, parse_and_verify_npkg_integrity, VerifiedNpkg};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub witness_bin: Option<PathBuf>,
    pub manifest_path: Option<PathBuf>,
    pub lms_pubkey_hex: Option<String>,
    pub symbol_receipts_path: Option<PathBuf>,
    pub require_replayed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifyReport {
    pub status: String,
    pub container_integrity_verified: bool,
    pub witness_checked: bool,
    pub admitted: bool,
    pub verified: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
    pub package_name: String,
    pub elf_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub header_blake3: String,
    pub symbol_count: usize,
    pub witness_verdict: Option<serde_json::Value>,
}

struct TempFileGuard {
    path: PathBuf,
}

impl TempFileGuard {
    fn create(prefix: &str, bytes: &[u8]) -> Result<Self, String> {
        use std::io::Write as _;
        #[cfg(unix)]
        use std::os::unix::fs::OpenOptionsExt as _;

        let pid = std::process::id();
        for _ in 0..32u32 {
            let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("noble-pack-{prefix}-{pid}-{seq}.tmp"));
            let mut opts = fs::OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            {
                opts.mode(0o600);
            }
            match opts.open(&path) {
                Ok(mut f) => {
                    f.write_all(bytes)
                        .map_err(|e| format!("failed to write temp file: {e}"))?;
                    f.flush()
                        .map_err(|e| format!("failed to flush temp file: {e}"))?;
                    return Ok(Self { path });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create exclusive temp file: {e}")),
            }
        }
        Err("failed to allocate exclusive temp file after retries".to_string())
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

pub fn verify_npkg_bytes(bytes: &[u8], opts: &VerifyOptions) -> Result<VerifyReport, String> {
    let verified: VerifiedNpkg =
        parse_and_verify_npkg_integrity(bytes).map_err(|e| e.to_string())?;
    let h = verified.header();
    let m = verified.metadata();

    let base_report = VerifyReport {
        status: "container_integrity_verified_only".to_string(),
        container_integrity_verified: true,
        witness_checked: false,
        admitted: false,
        verified: false,
        live_replayed: false,
        independent_kernel_verified: false,
        package_name: m.package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
        symbol_count: verified.symbols().len(),
        witness_verdict: None,
    };

    let want_witness = opts.manifest_path.is_some()
        || opts.lms_pubkey_hex.is_some()
        || opts.symbol_receipts_path.is_some()
        || opts.require_replayed;

    if !want_witness {
        return Ok(base_report);
    }

    let pubkey = opts
        .lms_pubkey_hex
        .as_deref()
        .ok_or_else(|| "E_NPKG_VERIFY_USAGE: --lms-pubkey-hex required for witness check".to_string())?;

    let witness_bin = opts
        .witness_bin
        .clone()
        .unwrap_or_else(|| PathBuf::from("noble-witness-check"));

    let so_guard = TempFileGuard::create("payload", verified.payload())?;
    let embedded_manifest_guard = if opts.manifest_path.is_none() {
        if verified.approval().is_empty() {
            return Err(
                "E_NPKG_VERIFY_USAGE: provide --manifest or embed approval envelope in .npkg"
                    .to_string(),
            );
        }
        Some(TempFileGuard::create("approval", verified.approval())?)
    } else {
        None
    };

    let manifest_arg: &Path = match (&opts.manifest_path, &embedded_manifest_guard) {
        (Some(p), _) => p.as_path(),
        (None, Some(g)) => g.path(),
        (None, None) => {
            return Err("E_NPKG_VERIFY_USAGE: missing manifest path".to_string());
        }
    };

    let mut cmd = Command::new(&witness_bin);
    cmd.arg("verify-package-so")
        .arg("--so")
        .arg(so_guard.path())
        .arg("--manifest")
        .arg(manifest_arg)
        .arg("--lms-pubkey-hex")
        .arg(pubkey);

    if let Some(sym_path) = &opts.symbol_receipts_path {
        cmd.arg("--symbol-receipts").arg(sym_path);
    }
    if opts.require_replayed {
        cmd.arg("--require-replayed");
    }

    let output = cmd
        .output()
        .map_err(|e| format!("E_NPKG_WITNESS_EXEC: failed to spawn {}: {e}", witness_bin.display()))?;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    if !output.status.success() {
        return Err(format!(
            "E_NPKG_WITNESS_REJECTED (exit={}): {}{}",
            output.status,
            stdout.trim(),
            if stderr.trim().is_empty() {
                String::new()
            } else {
                format!(" | stderr: {}", stderr.trim())
            }
        ));
    }

    let verdict: serde_json::Value = serde_json::from_str(&stdout)
        .map_err(|e| format!("E_NPKG_WITNESS_JSON: invalid JSON from witness checker: {e}"))?;

    let status = verdict
        .get("status")
        .and_then(serde_json::Value::as_str)
        .unwrap_or("unknown")
        .to_string();
    let admitted = verdict
        .get("admitted")
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false);
    let verdict_verified = verdict
        .get("verified")
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false);
    let live_replayed = verdict
        .get("live_replayed")
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false);
    let independent_kernel_verified = verdict
        .get("independent_kernel_verified")
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false);

    Ok(VerifyReport {
        status,
        container_integrity_verified: true,
        witness_checked: true,
        admitted,
        verified: verdict_verified,
        live_replayed,
        independent_kernel_verified,
        package_name: base_report.package_name,
        elf_kind: base_report.elf_kind,
        spec_id: base_report.spec_id,
        contract_id: base_report.contract_id,
        abi_id: base_report.abi_id,
        artifact_blake3: base_report.artifact_blake3,
        exec_text_blake3: base_report.exec_text_blake3,
        header_blake3: base_report.header_blake3,
        symbol_count: base_report.symbol_count,
        witness_verdict: Some(verdict),
    })
}
