use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::Serialize;

use crate::format::{
    hex_encode, parse_and_verify_npkg_integrity, VerifiedNpkg, CONTAINER_INTEGRITY_ONLY_EVIDENCE,
};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7,
    0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52,
    0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];

fn is_dev_ci_lms_pubkey_hex(hex: &str) -> bool {
    let trimmed = hex.trim();
    if trimmed.len() != 112 && trimmed.len() != 120 {
        return false;
    }
    let mut raw = Vec::with_capacity(trimmed.len() / 2);
    let bytes = trimmed.as_bytes();
    for pair in bytes.chunks_exact(2) {
        let Ok(s) = std::str::from_utf8(pair) else {
            return false;
        };
        let Ok(v) = u8::from_str_radix(s, 16) else {
            return false;
        };
        raw.push(v);
    }
    let top_pk = if raw.len() == 60 { &raw[4..60] } else { raw.as_slice() };
    let digest = *blake3::hash(top_pk).as_bytes();
    let mut diff = 0u8;
    for (a, b) in digest.iter().zip(DEV_CI_LMS_PUBKEY_BLAKE3.iter()) {
        diff |= a ^ b;
    }
    diff == 0
}

#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub witness_bin: Option<PathBuf>,
    pub manifest_path: Option<PathBuf>,
    pub lms_pubkey_hex: Option<String>,
    pub symbol_receipts_path: Option<PathBuf>,
    pub require_replayed: bool,
    /// Authenticate the signed container only and report `authenticated_unreplayed`: never
    /// admit a statement, never report replay, and never count verified symbols.
    pub auth_only: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuthenticationReport {
    /// Bytes matched the delegated authentication check. Authentication is not admission.
    pub authenticated: bool,
    pub mode: String,
    pub witness_checked: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SpanCoverageReport {
    /// Recomputable native slice bytes in this container (header `exec_text_len`).
    pub container_exec_text_bytes: u64,
    /// Number of native slices whose symbol spans were recomputed.
    pub native_slices: usize,
    /// Sum of the recomputed per-slice executable spans.
    pub exec_text_bytes: u64,
    pub symbol_bytes: u64,
    pub padding_bytes: u64,
    pub unverified_text_bytes: u64,
    pub complete: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReplayReport {
    pub checked: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct CertifiedClaimReport {
    /// Where this claim came from. `none` means the packer made no proof claim.
    pub source: String,
    pub admitted: bool,
    pub verified: bool,
    pub verified_symbol_count: usize,
    pub exported_symbol_count: usize,
    pub complete_symbol_coverage: bool,
    /// No proof authority without a separate consumer-owned obligation.
    pub proposition_binding: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifyReport {
    pub status: String,
    /// Evidence this tool itself established: container integrity only.
    pub evidence_depth: &'static str,
    pub container_integrity_verified: bool,
    pub unverified_text_bytes: u64,
    pub package_name: String,
    pub elf_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub header_blake3: String,
    pub symbol_count: usize,
    /// Producer metadata string. Untrusted; never evidence.
    pub declared_verification_tier: String,
    pub authentication: AuthenticationReport,
    pub span_coverage: SpanCoverageReport,
    pub replay: ReplayReport,
    pub certified_claim: CertifiedClaimReport,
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

fn span_coverage_report(verified: &VerifiedNpkg) -> SpanCoverageReport {
    let mut native_slices = 0usize;
    let mut exec_text_bytes = 0u64;
    let mut symbol_bytes = 0u64;
    let mut padding_bytes = 0u64;
    let mut unverified_text_bytes = 0u64;
    for slice in verified.isa_slices() {
        if let Some(coverage) = slice.span_coverage() {
            native_slices = native_slices.saturating_add(1);
            exec_text_bytes = exec_text_bytes.saturating_add(coverage.exec_text_bytes());
            symbol_bytes = symbol_bytes.saturating_add(coverage.symbol_bytes());
            padding_bytes = padding_bytes.saturating_add(coverage.padding_bytes());
            unverified_text_bytes =
                unverified_text_bytes.saturating_add(coverage.unverified_bytes());
        }
    }
    SpanCoverageReport {
        container_exec_text_bytes: verified.header().exec_text_len,
        native_slices,
        exec_text_bytes,
        symbol_bytes,
        padding_bytes,
        unverified_text_bytes,
        complete: native_slices > 0 && unverified_text_bytes == 0,
    }
}

pub fn verify_npkg_bytes(bytes: &[u8], opts: &VerifyOptions) -> Result<VerifyReport, String> {
    if crate::unpkg::is_unpkg_magic(bytes) {
        return Err(format!(
            "{}: input has unverified .unpkg magic UNPK\\x01\\x00\\x00\\x00; refusing to verify .unpkg as .npkg (use inspect-unpkg for .unpkg)",
            crate::unpkg::E_UNPKG_NOT_NPKG
        ));
    }
    if opts.auth_only {
        if opts.symbol_receipts_path.is_some() {
            return Err(
                "E_NPKG_VERIFY_USAGE: --auth-only contradicts --symbol-receipts".to_string(),
            );
        }
        if opts.require_replayed {
            return Err(
                "E_NPKG_VERIFY_USAGE: --auth-only contradicts --require-replayed".to_string(),
            );
        }
        if opts.lms_pubkey_hex.is_none() {
            return Err("E_NPKG_VERIFY_USAGE: --auth-only requires --lms-pubkey-hex".to_string());
        }
    }

    let verified: VerifiedNpkg =
        parse_and_verify_npkg_integrity(bytes).map_err(|e| e.to_string())?;
    let h = verified.header();
    let m = verified.metadata();
    let coverage = span_coverage_report(&verified);

    let base_report = VerifyReport {
        status: "container_integrity_verified_only".to_string(),
        evidence_depth: CONTAINER_INTEGRITY_ONLY_EVIDENCE,
        container_integrity_verified: true,
        unverified_text_bytes: coverage.unverified_text_bytes,
        package_name: m.package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
        symbol_count: verified.symbols().len(),
        declared_verification_tier: m.verification_tier.clone(),
        authentication: AuthenticationReport {
            authenticated: false,
            mode: "none".to_string(),
            witness_checked: false,
        },
        span_coverage: coverage,
        replay: ReplayReport {
            checked: false,
            live_replayed: false,
            independent_kernel_verified: false,
        },
        certified_claim: CertifiedClaimReport {
            source: "none".to_string(),
            admitted: false,
            verified: false,
            verified_symbol_count: 0,
            exported_symbol_count: verified.symbols().len(),
            complete_symbol_coverage: false,
            proposition_binding: "none".to_string(),
        },
        witness_verdict: None,
    };

    let want_witness = opts.manifest_path.is_some()
        || opts.lms_pubkey_hex.is_some()
        || opts.symbol_receipts_path.is_some()
        || opts.require_replayed;

    if !want_witness {
        return Ok(base_report);
    }

    let pubkey = opts.lms_pubkey_hex.as_deref().ok_or_else(|| {
        "E_NPKG_VERIFY_USAGE: --lms-pubkey-hex required for witness check".to_string()
    })?;
    if is_dev_ci_lms_pubkey_hex(pubkey) {
        return Err(
            "E_RELEASE_DEV_KEY_FORBIDDEN: CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden"
                .to_string(),
        );
    }

    let witness_bin = opts.witness_bin.clone().ok_or_else(|| {
        "E_NPKG_VERIFY_USAGE: --witness-bin <ABS_PATH> is required for witness check (PATH lookup refused)"
            .to_string()
    })?;
    if !witness_bin.is_absolute() {
        return Err(format!(
            "E_NPKG_VERIFY_USAGE: --witness-bin must be an absolute path, refused relative `{}`",
            witness_bin.display()
        ));
    }

    // Authenticate the original container, not an extracted payload (which would
    // lose the embedded witness, header, symbol table and ISA selection).
    let package = TempFileGuard::create("npkg", bytes)?;
    let mut cmd = Command::new(&witness_bin);
    cmd.arg("verify-npkg")
        .arg("--npkg")
        .arg(package.path())
        .arg("--pubkey-hex")
        .arg(pubkey);
    if let Some(manifest) = &opts.manifest_path {
        cmd.arg("--manifest").arg(manifest);
    }
    if let Some(receipts) = &opts.symbol_receipts_path {
        cmd.arg("--symbol-receipts").arg(receipts);
    }
    if opts.require_replayed {
        cmd.arg("--require-replayed");
    }

    let output = cmd.output().map_err(|e| {
        format!(
            "E_NPKG_WITNESS_EXEC: failed to spawn {}: {e}",
            witness_bin.display()
        )
    })?;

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

    let live = opts.require_replayed;
    let status = if live {
        "statement_checked_unadmitted"
    } else {
        "authenticated_unreplayed"
    };
    let count = base_report.symbol_count;
    // An exit code alone, legacy "verified" status or a verdict about other bytes
    // is insufficient. Generic replay never checks a consumer-selected contract.
    if count == 0
        || !base_report.span_coverage.complete
        || verdict["schema"] != "noble-witness-check-npkg/v1"
        || verdict["status"] != status
        || verdict["auth_mode"] != "lms_pubkey"
        || verdict["authenticated"] != true
        || verdict["npkg_blake3"] != blake3::hash(bytes).to_hex().as_str()
        || verdict["header_blake3"] != base_report.header_blake3
        || verdict["exec_text_blake3"] != base_report.exec_text_blake3
        || verdict["artifact_blake3"] != base_report.artifact_blake3
        || verdict["exported_symbol_count"] != count
        || verdict["authenticated_symbol_count"] != count
        || verdict["live_replayed"] != live
        || verdict["independent_kernel_verified"] != live
        || verdict["replayed_symbol_count"] != if live { count } else { 0 }
        || verdict["wx_clean"] != true
        // Nothing is verified here, so every exec_text byte is (audit F7); span coverage is
        // `base_report.span_coverage`, recomputed above from the bytes.
        || verdict["exec_text_len"].as_u64().is_none()
        || verdict["unverified_text_bytes"] != verdict["exec_text_len"]
        || verdict["verified_symbol_count"] != 0
        || verdict["admitted"] != false
        || verdict["verified"] != false
    {
        return Err("E_NPKG_WITNESS_MISMATCH: expected full package authentication and requested replay depth without proof admission".to_string());
    }
    let mut report = base_report;
    report.status = status.into();
    report.authentication = AuthenticationReport {
        authenticated: true,
        mode: "lms_pubkey".into(),
        witness_checked: true,
    };
    report.replay = ReplayReport {
        checked: live,
        live_replayed: live,
        independent_kernel_verified: live,
    };
    report.witness_verdict = Some(verdict);
    Ok(report)
}
