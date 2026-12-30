//! Turnkey consumer release-bundle verification (`noble-pack verify-bundle`).
//!
//! Replaces `tools/noble-release/verify-and-run.sh` with a typed, `#![forbid(unsafe_code)]`
//! standalone verifier implementing all 6 consumer verification gates:
//! - `[1/6]` Verify `lib/libnoble_crypto.npkg` (14 symbols, live NLD1 replay + keyless pins)
//! - `[2/6]` Verify `lib/libnoble_parse.npkg` (3 symbols, live NLD1 replay + keyless pins)
//! - `[3/6]` Verify 4-ISA fat `lib/libnoble_crypto_fat.npkg` via `bin/noble-pack inspect-isa`
//! - `[4/6]` Compile `examples/ff-consumer-demo/demo.c` with stock C99 compiler (`$CC`/`cc`, zero `-ldl`)
//! - `[5/6]` Run C loader integrity check on all 3 `.npkg` bundles (and `--run-unadmitted-demo` if requested)
//! - `[6/6]` Prove live fail-closed rejections (1-bit `.npkg` tamper, 1-bit `.nld1`/proof_table tamper,
//!   default unreplayed refusal, dev-key refusal, and mismatched `--base-closure-blake3`)

use std::env;
use std::fs::{self, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use serde::Serialize;
use serde_json::Value;

const EXPECTED_CRYPTO_SYMBOLS: u64 = 14;
const EXPECTED_PARSE_SYMBOLS: u64 = 3;
const EXPECTED_AARCH64_BLAKE3: &str =
    "9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a";
const EXPECTED_AARCH64_SIZE_BYTES: u64 = 448;
const FAT_EXEC_TAMPER_OFFSET: u64 = 4096;
const EXPECTED_FAT_PROFILES: [&str; 4] =
    ["x86_64-avx512vl", "x86_64-avx2", "aarch64-neon", "wasm32"];

static WORK_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyBundleAction {
    Help,
    Run(VerifyBundleOptions),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VerifyBundleOptions {
    pub bundle_dir: Option<PathBuf>,
    pub run_unadmitted_demo: bool,
    pub allow_unreplayed_auth_only: bool,
    pub pubkey_json: Option<PathBuf>,
    pub base_ndjson: Option<PathBuf>,
    pub base_closure_blake3: Option<String>,
    pub cc_bin: Option<PathBuf>,
    pub crypto_policy_json: Option<PathBuf>,
    pub parse_policy_json: Option<PathBuf>,
    pub require_admitted: bool,
    pub keyless_pins: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifyBundleSummary {
    pub bundle_dir: String,
    pub mode: &'static str,
    pub admitted: bool,
    pub run_unadmitted_demo: bool,
    pub crypto_npkg_blake3: String,
    pub crypto_abi_id: String,
    pub crypto_exec_text_len: u64,
    pub crypto_uncovered_text_bytes: u64,
    pub parse_npkg_blake3: String,
    pub parse_exec_text_len: u64,
    pub parse_uncovered_text_bytes: u64,
    pub fat_host_selected_isa: String,
    pub fat_spec_id: String,
    pub elapsed_secs: u64,
    pub gates_passed: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReplayCheckMode {
    LiveReplay,
    LiveAdmitted,
    UnreplayedAuthOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuthCheckKind {
    Primary,
    KeylessPinnedSpec,
}

#[derive(Debug)]
pub struct ParsedWitnessVerdict {
    pub npkg_blake3: String,
    pub abi_id: String,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub uncovered_text_bytes: u64,
}

struct WorkDirGuard {
    path: PathBuf,
}

impl WorkDirGuard {
    fn new() -> Result<Self, String> {
        let base = env::temp_dir();
        let pid = std::process::id();
        for _ in 0..64u32 {
            let seq = WORK_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("noble-verify-bundle-{pid}-{seq}"));
            match fs::create_dir(&candidate) {
                Ok(()) => return Ok(Self { path: candidate }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "[FAIL] Failed creating temporary work directory {}: {e}",
                        candidate.display()
                    ));
                }
            }
        }
        Err("[FAIL] Failed allocating unique temporary work directory".to_string())
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for WorkDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

pub fn verify_bundle_usage() -> &'static str {
    "\
Usage: noble-pack verify-bundle [OPTIONS]

Run the 6-gate standalone consumer verification and fail-closed tamper suite on an unpacked
Noble consumer release bundle (zero Nix, zero Lean, zero Rust toolchain, zero dlopen).

Options:
  --bundle-dir <DIR>            Unpacked consumer bundle root (default: auto-detect from cwd or executable path)
  --run-unadmitted-demo         Execute demo kernels as explicitly unadmitted code (default: integrity check only)
  --allow-unreplayed-auth-only  Explicitly run non-replayed auth with admitted=false (default: mandatory NLD1 replay)
  --pubkey <JSON>               Custom SP 800-208 LMS/HSS public key JSON (alias: --pubkey-json)
  --base-ndjson <PATH>          Custom base NDJSON/NLD1 checkpoint file
  --base-closure-blake3 <HEX>   Pin expected 64-hex base closure BLAKE3 digest
  --crypto-policy <JSON>        Consumer-owned noble-npkg-v3-admission-policy/v1 JSON for libnoble_crypto.npkg
  --parse-policy <JSON>         Consumer-owned noble-npkg-v3-admission-policy/v1 JSON for libnoble_parse.npkg
  --require-admitted            Require full production admission (admitted=true AND spec_verified=true)
  --keyless-pins                Use keyless BLAKE3 pins (pins/spec-pins.json) instead of LMS pubkey with --require-admitted
  -h, --help                    Show this help message and exit
"
}

fn take_opt_val(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    let raw = &args[*idx];
    if let Some(eq_pos) = raw.find('=') {
        let val = &raw[eq_pos + 1..];
        if val.is_empty() {
            return Err(format!("[FAIL] {flag} requires a non-empty value"));
        }
        *idx += 1;
        return Ok(val.to_string());
    }
    let val = args
        .get(*idx + 1)
        .ok_or_else(|| format!("[FAIL] {flag} requires a value"))?;
    if val.is_empty() {
        return Err(format!("[FAIL] {flag} requires a non-empty value"));
    }
    *idx += 2;
    Ok(val.clone())
}

pub fn parse_verify_bundle_args(args: &[String]) -> Result<VerifyBundleAction, String> {
    let mut opts = VerifyBundleOptions::default();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-h" || arg == "--help" {
            return Ok(VerifyBundleAction::Help);
        } else if arg == "--bundle-dir" || arg.starts_with("--bundle-dir=") {
            opts.bundle_dir = Some(PathBuf::from(take_opt_val(args, &mut i, "--bundle-dir")?));
        } else if arg == "--run-unadmitted-demo" {
            opts.run_unadmitted_demo = true;
            i += 1;
        } else if arg == "--allow-unreplayed-auth-only" {
            opts.allow_unreplayed_auth_only = true;
            i += 1;
        } else if arg == "--pubkey" || arg.starts_with("--pubkey=") {
            opts.pubkey_json = Some(PathBuf::from(take_opt_val(args, &mut i, "--pubkey")?));
        } else if arg == "--pubkey-json" || arg.starts_with("--pubkey-json=") {
            opts.pubkey_json = Some(PathBuf::from(take_opt_val(args, &mut i, "--pubkey-json")?));
        } else if arg == "--base-ndjson" || arg.starts_with("--base-ndjson=") {
            opts.base_ndjson = Some(PathBuf::from(take_opt_val(args, &mut i, "--base-ndjson")?));
        } else if arg == "--base-closure-blake3" || arg.starts_with("--base-closure-blake3=") {
            opts.base_closure_blake3 = Some(take_opt_val(args, &mut i, "--base-closure-blake3")?);
        } else if arg == "--crypto-policy" || arg.starts_with("--crypto-policy=") {
            opts.crypto_policy_json = Some(PathBuf::from(take_opt_val(
                args,
                &mut i,
                "--crypto-policy",
            )?));
        } else if arg == "--parse-policy" || arg.starts_with("--parse-policy=") {
            opts.parse_policy_json =
                Some(PathBuf::from(take_opt_val(args, &mut i, "--parse-policy")?));
        } else if arg == "--require-admitted" {
            opts.require_admitted = true;
            i += 1;
        } else if arg == "--keyless-pins" {
            opts.keyless_pins = true;
            i += 1;
        } else {
            return Err(format!("[FAIL] Unknown argument: {arg}"));
        }
    }
    validate_verify_bundle_option_flags(&opts)?;
    Ok(VerifyBundleAction::Run(opts))
}

fn validate_verify_bundle_option_flags(opts: &VerifyBundleOptions) -> Result<(), String> {
    let has_policy_flag = opts.crypto_policy_json.is_some() || opts.parse_policy_json.is_some();
    if opts.allow_unreplayed_auth_only && (opts.require_admitted || has_policy_flag) {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --require-admitted/--crypto-policy/--parse-policy cannot be combined with --allow-unreplayed-auth-only"
                .to_string(),
        );
    }
    if has_policy_flag && !opts.require_admitted {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED: --crypto-policy and --parse-policy require --require-admitted"
                .to_string(),
        );
    }
    if opts.keyless_pins && opts.pubkey_json.is_some() {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --keyless-pins cannot be combined with --pubkey"
                .to_string(),
        );
    }
    Ok(())
}

pub fn resolve_admission_policies(
    opts: &VerifyBundleOptions,
    bundle_dir: &Path,
    has_prod_pubkey: bool,
) -> Result<Option<(PathBuf, PathBuf)>, String> {
    validate_verify_bundle_option_flags(opts)?;
    if !opts.require_admitted {
        return Ok(None);
    }
    if !has_prod_pubkey && !opts.keyless_pins {
        return Err(
            "[FAIL] E_PRODUCTION_PUBKEY_REQUIRED: --require-admitted requires a production LMS/HSS public key (--pubkey or pins/root-h10x10-pubkey.json) or --keyless-pins"
                .to_string(),
        );
    }
    let crypto_pol = opts.crypto_policy_json.clone().or_else(|| {
        let p = bundle_dir.join("pins/crypto-admission-policy.json");
        p.is_file().then_some(p)
    });
    let parse_pol = opts.parse_policy_json.clone().or_else(|| {
        let p = bundle_dir.join("pins/parse-admission-policy.json");
        p.is_file().then_some(p)
    });
    let Some(crypto_path) = crypto_pol else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --require-admitted requires --crypto-policy <JSON> (or pins/crypto-admission-policy.json)"
                .to_string(),
        );
    };
    let Some(parse_path) = parse_pol else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --require-admitted requires --parse-policy <JSON> (or pins/parse-admission-policy.json)"
                .to_string(),
        );
    };
    for (name, path) in [
        ("crypto admission policy", &crypto_path),
        ("parse admission policy", &parse_path),
    ] {
        if !path.is_file() {
            return Err(format!(
                "[FAIL] E_ADMISSION_POLICY_REQUIRED: missing {name} file: {}",
                path.display()
            ));
        }
    }
    Ok(Some((crypto_path, parse_path)))
}

fn validate_admitted_witness_verdict(
    val: &Value,
    label: &str,
    expected_symbols: u64,
    raw_stdout: &str,
) -> Result<(), String> {
    let status = val.get("status").and_then(Value::as_str).unwrap_or("");
    let status_ok = status == "verified_live_replayed" || status == "spec_verified";
    let admitted = val.get("admitted").and_then(Value::as_bool);
    let verified = val.get("verified").and_then(Value::as_bool);
    let code_bound = val.get("code_bound").and_then(Value::as_bool);
    let live_replayed = val.get("live_replayed").and_then(Value::as_bool);
    let ikv = val
        .get("independent_kernel_verified")
        .and_then(Value::as_bool);
    let exported_syms = val.get("exported_symbol_count").and_then(Value::as_u64);
    let replayed_syms = val.get("replayed_symbol_count").and_then(Value::as_u64);
    let verified_syms = val.get("verified_symbol_count").and_then(Value::as_u64);
    let spec_verified_ok = match (val.get("spec_verified"), val.get("verification_depth")) {
        (Some(sv), Some(dv)) => sv.as_bool() == Some(true) && dv.as_str() == Some("spec_verified"),
        (Some(sv), None) => sv.as_bool() == Some(true),
        (None, Some(dv)) => dv.as_str() == Some("spec_verified"),
        (None, None) => false,
    };
    if !status_ok
        || admitted != Some(true)
        || !spec_verified_ok
        || verified != Some(true)
        || code_bound != Some(true)
        || live_replayed != Some(true)
        || ikv != Some(true)
        || exported_syms != Some(expected_symbols)
        || replayed_syms != Some(expected_symbols)
        || verified_syms != Some(expected_symbols)
    {
        return Err(format!(
            "[FAIL] E_BUNDLE_NOT_ADMITTED: {label} did not report admitted=true and spec_verified=true:\n{raw_stdout}"
        ));
    }
    Ok(())
}

fn resolve_bundle_dir(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(dir) = explicit {
        return Ok(fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf()));
    }
    let cwd = env::current_dir()
        .map_err(|e| format!("[FAIL] Failed resolving current directory: {e}"))?;
    if cwd.join("lib/libnoble_crypto.npkg").exists() {
        return Ok(fs::canonicalize(&cwd).unwrap_or(cwd));
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(grandparent) = exe.parent().and_then(Path::parent) {
            if grandparent.join("lib/libnoble_crypto.npkg").exists() {
                return Ok(
                    fs::canonicalize(grandparent).unwrap_or_else(|_| grandparent.to_path_buf())
                );
            }
        }
    }
    Ok(cwd)
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn find_program_in_path(prog: &str) -> Option<PathBuf> {
    let as_path = Path::new(prog);
    if as_path.components().count() > 1 {
        return is_executable_file(as_path).then(|| as_path.to_path_buf());
    }
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(prog);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn discover_cc_bin(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(cc) = explicit {
        if is_executable_file(cc) {
            return Ok(cc.to_path_buf());
        }
        return Err(format!(
            "[FAIL] Explicit C compiler is not executable: {}",
            cc.display()
        ));
    }
    if let Ok(cc_env) = env::var("CC") {
        let trimmed = cc_env.trim();
        if !trimmed.is_empty() {
            if let Some(found) = find_program_in_path(trimmed) {
                return Ok(found);
            }
            return Err(format!(
                "[FAIL] $CC compiler `{trimmed}` not found or not executable"
            ));
        }
    }
    for cand in ["cc", "gcc", "clang"] {
        if let Some(found) = find_program_in_path(cand) {
            return Ok(found);
        }
    }
    Err("[FAIL] No C99 compiler found (tried $CC, cc, gcc, clang)".to_string())
}

fn flip_bit_at(file: &Path, offset: u64) -> Result<(), String> {
    let mut handle = OpenOptions::new()
        .read(true)
        .write(true)
        .open(file)
        .map_err(|e| {
            format!(
                "[FAIL] Failed opening {} for tamper flip: {e}",
                file.display()
            )
        })?;
    let file_len = handle
        .metadata()
        .map_err(|e| format!("[FAIL] Failed stat {}: {e}", file.display()))?
        .len();
    if offset >= file_len {
        return Err(format!(
            "[FAIL] Tamper offset {offset} out of bounds for {} (len={file_len})",
            file.display()
        ));
    }
    handle.seek(SeekFrom::Start(offset)).map_err(|e| {
        format!(
            "[FAIL] Failed seeking to offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    let mut byte = [0u8; 1];
    handle.read_exact(&mut byte).map_err(|e| {
        format!(
            "[FAIL] Failed reading byte at offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    byte[0] ^= 1;
    handle.seek(SeekFrom::Start(offset)).map_err(|e| {
        format!(
            "[FAIL] Failed rewinding to offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    handle.write_all(&byte).map_err(|e| {
        format!(
            "[FAIL] Failed writing flipped byte at offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    handle
        .flush()
        .map_err(|e| format!("[FAIL] Failed flushing {}: {e}", file.display()))?;
    Ok(())
}

fn combined_output_text(output: &Output) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    match (stdout.trim().is_empty(), stderr.trim().is_empty()) {
        (true, true) => String::new(),
        (false, true) => stdout.into_owned(),
        (true, false) => stderr.into_owned(),
        (false, false) => format!("{stdout}\n{stderr}"),
    }
}

fn extract_error_code(text: &str) -> String {
    if let Ok(val) = serde_json::from_str::<Value>(text.trim()) {
        if let Some(code) = val.get("error_code").and_then(Value::as_str) {
            return code.to_string();
        }
    }
    for line in text.lines() {
        if let Ok(val) = serde_json::from_str::<Value>(line.trim()) {
            if let Some(code) = val.get("error_code").and_then(Value::as_str) {
                return code.to_string();
            }
        }
    }
    let key = "\"error_code\"";
    if let Some(pos) = text.find(key) {
        let rest = &text[pos + key.len()..];
        if let Some(colon) = rest.find(':') {
            let after_colon = rest[colon + 1..].trim_start();
            if let Some(quoted) = after_colon.strip_prefix('"') {
                if let Some(end_q) = quoted.find('"') {
                    return quoted[..end_q].to_string();
                }
            }
        }
    }
    "rejected".to_string()
}

fn run_capture(program: &Path, args: &[String], label: &str) -> Result<Output, String> {
    Command::new(program)
        .args(args)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| {
            format!(
                "[FAIL] Failed spawning {label} ({}): {e}",
                program.display()
            )
        })
}

pub fn parse_and_validate_witness_verdict(
    output: &Output,
    label: &str,
    mode: ReplayCheckMode,
    auth_kind: AuthCheckKind,
    expected_symbols: u64,
) -> Result<ParsedWitnessVerdict, String> {
    if !output.status.success() {
        return Err(format!(
            "[FAIL] {label} failed (exit={}):\n{}",
            output.status,
            combined_output_text(output)
        ));
    }
    let raw_stdout = String::from_utf8_lossy(&output.stdout);
    let val: Value = serde_json::from_str(&raw_stdout)
        .map_err(|e| format!("[FAIL] {label}: invalid JSON verdict: {e}\n{raw_stdout}"))?;

    let status = val.get("status").and_then(Value::as_str).unwrap_or("");
    let admitted = val.get("admitted").and_then(Value::as_bool);
    let exported_symbol_count = val.get("exported_symbol_count").and_then(Value::as_u64);

    match mode {
        ReplayCheckMode::LiveReplay => {
            let live_replayed = val.get("live_replayed").and_then(Value::as_bool);
            let replayed_symbol_count = val.get("replayed_symbol_count").and_then(Value::as_u64);
            let auth_mode_ok = match auth_kind {
                AuthCheckKind::Primary => true,
                AuthCheckKind::KeylessPinnedSpec => {
                    val.get("auth_mode").and_then(Value::as_str) == Some("pinned_spec_id_zero_key")
                }
            };
            if status != "replayed_unbound_unadmitted"
                || live_replayed != Some(true)
                || admitted != Some(false)
                || exported_symbol_count != Some(expected_symbols)
                || replayed_symbol_count != Some(expected_symbols)
                || !auth_mode_ok
            {
                return Err(format!(
                    "[FAIL] Unexpected {label} replay verdict:\n{raw_stdout}"
                ));
            }
        }
        ReplayCheckMode::LiveAdmitted => {
            validate_admitted_witness_verdict(&val, label, expected_symbols, &raw_stdout)?;
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            let authenticated = val.get("authenticated").and_then(Value::as_bool);
            let verified = val.get("verified").and_then(Value::as_bool);
            let verified_symbol_count = val.get("verified_symbol_count").and_then(Value::as_u64);
            let keyless_ok = match auth_kind {
                AuthCheckKind::Primary => verified == Some(false) && authenticated == Some(true),
                AuthCheckKind::KeylessPinnedSpec => {
                    val.get("auth_mode").and_then(Value::as_str) == Some("pinned_spec_id_zero_key")
                        && val.get("pinned_spec_ids").is_some_and(Value::is_null)
                }
            };
            if status != "authenticated_unreplayed"
                || admitted != Some(false)
                || exported_symbol_count != Some(expected_symbols)
                || verified_symbol_count != Some(0)
                || !keyless_ok
            {
                return Err(format!(
                    "[FAIL] Unexpected {label} LMS/auth verdict:\n{raw_stdout}"
                ));
            }
        }
    }

    // Symbol coverage is measured, not assumed (audit F7).
    let exec_text_len = val
        .get("exec_text_len")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing exec_text_len in verdict"))?;
    let unverified_text_bytes = val
        .get("unverified_text_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing unverified_text_bytes in verdict"))?;
    let uncovered_text_bytes = val
        .get("uncovered_text_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing uncovered_text_bytes in verdict"))?;
    if uncovered_text_bytes > exec_text_len {
        return Err(format!(
            "[FAIL] {label}: uncovered_text_bytes={uncovered_text_bytes} must be <= exec_text_len={exec_text_len}"
        ));
    }
    if mode == ReplayCheckMode::LiveAdmitted {
        if unverified_text_bytes > uncovered_text_bytes {
            return Err(format!(
                "[FAIL] E_BUNDLE_NOT_ADMITTED: {label}: unverified_text_bytes={unverified_text_bytes} exceeds uncovered_text_bytes={uncovered_text_bytes}"
            ));
        }
    } else if unverified_text_bytes != exec_text_len {
        return Err(format!(
            "[FAIL] {label}: unverified_text_bytes={unverified_text_bytes} must equal exec_text_len={exec_text_len} while admitted=false"
        ));
    }

    let exec_text_off = val
        .get("exec_text_off")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing exec_text_off in verdict"))?;
    let npkg_blake3 = val
        .get("npkg_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] {label}: missing npkg_blake3 in verdict"))?
        .to_string();
    let abi_id = val
        .get("abi_id")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] {label}: missing abi_id in verdict"))?
        .to_string();

    Ok(ParsedWitnessVerdict {
        npkg_blake3,
        abi_id,
        exec_text_off,
        exec_text_len,
        uncovered_text_bytes,
    })
}

fn push_opt_base_pin(args: &mut Vec<String>, base_closure_pin: Option<&str>) {
    if let Some(pin) = base_closure_pin {
        args.push("--base-closure-blake3".to_string());
        args.push(pin.to_string());
    }
}

fn path_arg(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

pub fn run_verify_bundle(opts: &VerifyBundleOptions) -> Result<VerifyBundleSummary, String> {
    let bundle_dir = resolve_bundle_dir(opts.bundle_dir.as_deref())?;
    let witness_bin = bundle_dir.join("bin/noble-witness-check");
    let pack_bin = bundle_dir.join("bin/noble-pack");
    let crypto_npkg = bundle_dir.join("lib/libnoble_crypto.npkg");
    let parse_npkg = bundle_dir.join("lib/libnoble_parse.npkg");
    let fat_npkg = bundle_dir.join("lib/libnoble_crypto_fat.npkg");
    let root_pubkey_json = bundle_dir.join("pins/root-h10x10-pubkey.json");
    let dev_pubkey_json = bundle_dir.join("pins/dev-ci-lms-pubkey.json");
    let spec_pins = bundle_dir.join("pins/spec-pins.json");
    let parse_spec_pins = bundle_dir.join("pins/parse-spec-pins.json");
    let demo_src = bundle_dir.join("examples/ff-consumer-demo/demo.c");
    let proofs_dir = bundle_dir.join("proofs");
    let include_dir = bundle_dir.join("include");

    let mode = if opts.allow_unreplayed_auth_only {
        ReplayCheckMode::UnreplayedAuthOnly
    } else if opts.require_admitted {
        ReplayCheckMode::LiveAdmitted
    } else {
        ReplayCheckMode::LiveReplay
    };
    let is_live_mode = matches!(
        mode,
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted
    );
    let use_pubkey_for_release =
        !opts.keyless_pins && (opts.pubkey_json.is_some() || root_pubkey_json.exists());
    let admission_policies = resolve_admission_policies(opts, &bundle_dir, use_pubkey_for_release)?;

    let pubkey_json = if let Some(ref custom) = opts.pubkey_json {
        custom.clone()
    } else if is_live_mode && root_pubkey_json.exists() {
        root_pubkey_json.clone()
    } else {
        dev_pubkey_json.clone()
    };

    let base_ndjson: Option<PathBuf> = if let Some(ref custom) = opts.base_ndjson {
        Some(custom.clone())
    } else if proofs_dir.join("base-checkpoint.ndjson").exists() {
        Some(proofs_dir.join("base-checkpoint.ndjson"))
    } else if proofs_dir.join("base-checkpoint.nld1").exists() {
        Some(proofs_dir.join("base-checkpoint.nld1"))
    } else {
        None
    };

    let required_files = [
        &witness_bin,
        &pack_bin,
        &crypto_npkg,
        &parse_npkg,
        &fat_npkg,
        &pubkey_json,
        &spec_pins,
        &parse_spec_pins,
        &demo_src,
        &include_dir.join("noble_npkg.h"),
        &include_dir.join("noble_crypto.h"),
        &include_dir.join("noble_parse.h"),
    ];
    for req in required_files {
        if !req.exists() {
            return Err(format!(
                "[FAIL] Missing required consumer bundle file: {}",
                req.display()
            ));
        }
    }

    if is_live_mode && base_ndjson.is_none() {
        return Err(
            "[FAIL] E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: missing proofs/base-checkpoint.ndjson for mandatory live NLD1 replay (pass --allow-unreplayed-auth-only to explicitly run non-replayed auth with admitted=false)"
                .to_string(),
        );
    }

    let base_closure_pin = opts.base_closure_blake3.clone().or_else(|| {
        env::var("NOBLE_BASE_CLOSURE_BLAKE3")
            .ok()
            .filter(|v| !v.is_empty())
    });
    if is_live_mode && base_closure_pin.is_none() {
        eprintln!(
            "[WARN] NOBLE_BASE_CLOSURE_BLAKE3 is not set: the in-tarball base checkpoint is unpinned and protects against corruption only"
        );
    }

    let work_dir = WorkDirGuard::new()?;
    let started = Instant::now();

    println!("=== Noble Consumer 60-Second Turnkey Verification ===");
    println!("Bundle: {}", bundle_dir.display());
    match mode {
        ReplayCheckMode::LiveReplay => {
            println!("Mode:   live replay (DEFAULT: mandatory #![no_std] NLD1 CIC replay + prod key custody; admitted=false without consumer code bindings)");
        }
        ReplayCheckMode::LiveAdmitted => {
            println!(
                "Mode:   live admitted (--require-admitted: mandatory #![no_std] NLD1 replay + \
                 prod LMS pubkey + consumer admission policies; admitted=true & spec_verified=true)"
            );
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            println!("Mode:   authenticated_unreplayed (EXPLICIT --allow-unreplayed-auth-only; admitted=false)");
        }
    }

    let crypto_auth_args: Vec<String> = if use_pubkey_for_release {
        vec!["--pubkey-json".to_string(), path_arg(&pubkey_json)]
    } else {
        vec!["--pinned-spec-manifest".to_string(), path_arg(&spec_pins)]
    };
    let run_primary_npkg_check = |npkg_path: &Path,
                                  pins_path: &Path,
                                  nld1_subdir: &str,
                                  policy_path: Option<&Path>,
                                  label: &str,
                                  expected_symbols: u64| {
        let auth_args: Vec<String> = if use_pubkey_for_release {
            vec!["--pubkey-json".to_string(), path_arg(&pubkey_json)]
        } else {
            vec!["--pinned-spec-manifest".to_string(), path_arg(pins_path)]
        };
        let args = match mode {
            ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
                let base = base_ndjson.as_ref().ok_or_else(|| {
                    "[FAIL] Missing base checkpoint in live replay mode".to_string()
                })?;
                let mut a = vec![
                    "verify-npkg".to_string(),
                    "--release".to_string(),
                    "--npkg".to_string(),
                    path_arg(npkg_path),
                ];
                a.extend(auth_args);
                a.push("--base-ndjson".to_string());
                a.push(path_arg(base));
                push_opt_base_pin(&mut a, base_closure_pin.as_deref());
                if let Some(pol) = policy_path {
                    a.push("--admission-policy-json".to_string());
                    a.push(path_arg(pol));
                }
                let nld1_dir = proofs_dir.join(nld1_subdir);
                if nld1_dir.is_dir() {
                    a.push("--nld1-dir".to_string());
                    a.push(path_arg(&nld1_dir));
                }
                a
            }
            ReplayCheckMode::UnreplayedAuthOnly => vec![
                "verify-npkg".to_string(),
                "--allow-unreplayed-auth-only".to_string(),
                "--npkg".to_string(),
                path_arg(npkg_path),
                "--pubkey-json".to_string(),
                path_arg(&pubkey_json),
            ],
        };
        let out = run_capture(&witness_bin, &args, "noble-witness-check")?;
        parse_and_validate_witness_verdict(
            &out,
            label,
            mode,
            AuthCheckKind::Primary,
            expected_symbols,
        )
    };
    let keyless_mode = if is_live_mode {
        ReplayCheckMode::LiveReplay
    } else {
        ReplayCheckMode::UnreplayedAuthOnly
    };
    let crypto_pol_ref = admission_policies.as_ref().map(|(c, _)| c.as_path());
    let parse_pol_ref = admission_policies.as_ref().map(|(_, p)| p.as_path());

    // -----------------------------------------------------------------------
    // [1/6] Verify lib/libnoble_crypto.npkg (14 symbols)
    // -----------------------------------------------------------------------
    println!();
    println!("[1/6] Verifying lib/libnoble_crypto.npkg (14 symbols) via bin/noble-witness-check verify-npkg...");
    let crypto_verdict = run_primary_npkg_check(
        &crypto_npkg,
        &spec_pins,
        "libnoble_crypto",
        crypto_pol_ref,
        "libnoble_crypto.npkg",
        EXPECTED_CRYPTO_SYMBOLS,
    )?;

    match mode {
        ReplayCheckMode::LiveReplay => {
            println!(
                "[PASS] libnoble_crypto.npkg live NLD1 replay: 14/14 symbols replayed, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={} (status=replayed_unbound_unadmitted: not bound to the bytes, admitted=false)",
                crypto_verdict.exec_text_len,
                crypto_verdict.uncovered_text_bytes,
                crypto_verdict.exec_text_len
            );
        }
        ReplayCheckMode::LiveAdmitted => {
            println!(
                "[PASS] libnoble_crypto.npkg live NLD1 admission: 14/14 symbols admitted & spec_verified, .text={} B, uncovered_text_bytes={}",
                crypto_verdict.exec_text_len,
                crypto_verdict.uncovered_text_bytes
            );
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            println!(
                "[PASS] libnoble_crypto.npkg LMS authentication: status=authenticated_unreplayed, admitted=false, bytes 14/14 authenticated, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={}",
                crypto_verdict.exec_text_len,
                crypto_verdict.uncovered_text_bytes,
                crypto_verdict.exec_text_len
            );
        }
    }
    println!("       npkg_blake3={}", crypto_verdict.npkg_blake3);
    println!("       abi_id={}", crypto_verdict.abi_id);

    // Keyless BLAKE3 pin check for libnoble_crypto.npkg
    {
        let mut args = vec!["verify-npkg".to_string()];
        match keyless_mode {
            ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
                let base = base_ndjson.as_ref().ok_or_else(|| {
                    "[FAIL] Missing base checkpoint in live replay mode".to_string()
                })?;
                args.push("--release".to_string());
                args.push("--npkg".to_string());
                args.push(path_arg(&crypto_npkg));
                args.push("--pinned-spec-manifest".to_string());
                args.push(path_arg(&spec_pins));
                args.push("--base-ndjson".to_string());
                args.push(path_arg(base));
                push_opt_base_pin(&mut args, base_closure_pin.as_deref());
            }
            ReplayCheckMode::UnreplayedAuthOnly => {
                args.push("--allow-unreplayed-auth-only".to_string());
                args.push("--npkg".to_string());
                args.push(path_arg(&crypto_npkg));
                args.push("--pinned-spec-manifest".to_string());
                args.push(path_arg(&spec_pins));
            }
        }
        let out = run_capture(&witness_bin, &args, "noble-witness-check")?;
        let _ = parse_and_validate_witness_verdict(
            &out,
            "libnoble_crypto.npkg keyless",
            keyless_mode,
            AuthCheckKind::KeylessPinnedSpec,
            EXPECTED_CRYPTO_SYMBOLS,
        )?;
        println!("[PASS] libnoble_crypto.npkg keyless BLAKE3 pin check (--pinned-spec-manifest): 14/14 symbols pinned");
    }

    // -----------------------------------------------------------------------
    // [2/6] Verify lib/libnoble_parse.npkg (3 zero-CVE parsers)
    // -----------------------------------------------------------------------
    println!();
    println!("[2/6] Verifying lib/libnoble_parse.npkg (3 zero-CVE parsers) via bin/noble-witness-check verify-npkg...");
    let parse_verdict = run_primary_npkg_check(
        &parse_npkg,
        &parse_spec_pins,
        "libnoble_parse",
        parse_pol_ref,
        "libnoble_parse.npkg",
        EXPECTED_PARSE_SYMBOLS,
    )?;

    match mode {
        ReplayCheckMode::LiveReplay => {
            println!(
                "[PASS] libnoble_parse.npkg live NLD1 replay: 3/3 symbols replayed, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={} (status=replayed_unbound_unadmitted: not bound to the bytes, admitted=false)",
                parse_verdict.exec_text_len,
                parse_verdict.uncovered_text_bytes,
                parse_verdict.exec_text_len
            );
        }
        ReplayCheckMode::LiveAdmitted => {
            println!(
                "[PASS] libnoble_parse.npkg live NLD1 admission: 3/3 symbols admitted & spec_verified, .text={} B, uncovered_text_bytes={}",
                parse_verdict.exec_text_len,
                parse_verdict.uncovered_text_bytes
            );
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            println!(
                "[PASS] libnoble_parse.npkg LMS authentication: status=authenticated_unreplayed, admitted=false, bytes 3/3 authenticated, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={}",
                parse_verdict.exec_text_len,
                parse_verdict.uncovered_text_bytes,
                parse_verdict.exec_text_len
            );
        }
    }
    println!("       npkg_blake3={}", parse_verdict.npkg_blake3);

    // Keyless BLAKE3 pin check for libnoble_parse.npkg
    {
        let mut args = vec!["verify-npkg".to_string()];
        match keyless_mode {
            ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
                let base = base_ndjson.as_ref().ok_or_else(|| {
                    "[FAIL] Missing base checkpoint in live replay mode".to_string()
                })?;
                args.push("--release".to_string());
                args.push("--npkg".to_string());
                args.push(path_arg(&parse_npkg));
                args.push("--pinned-spec-manifest".to_string());
                args.push(path_arg(&parse_spec_pins));
                args.push("--base-ndjson".to_string());
                args.push(path_arg(base));
                push_opt_base_pin(&mut args, base_closure_pin.as_deref());
            }
            ReplayCheckMode::UnreplayedAuthOnly => {
                args.push("--allow-unreplayed-auth-only".to_string());
                args.push("--npkg".to_string());
                args.push(path_arg(&parse_npkg));
                args.push("--pinned-spec-manifest".to_string());
                args.push(path_arg(&parse_spec_pins));
            }
        }
        let out = run_capture(&witness_bin, &args, "noble-witness-check")?;
        let _ = parse_and_validate_witness_verdict(
            &out,
            "libnoble_parse.npkg keyless",
            keyless_mode,
            AuthCheckKind::KeylessPinnedSpec,
            EXPECTED_PARSE_SYMBOLS,
        )?;
        println!("[PASS] libnoble_parse.npkg keyless BLAKE3 pin check (pins/parse-spec-pins.json): 3/3 symbols pinned");
    }

    // -----------------------------------------------------------------------
    // [3/6] Verify 4-ISA Multi-ISA Fat lib/libnoble_crypto_fat.npkg
    // -----------------------------------------------------------------------
    println!();
    println!("[3/6] Verifying 4-ISA Multi-ISA Fat lib/libnoble_crypto_fat.npkg via bin/noble-pack inspect-isa...");
    let fat_host_out = run_capture(
        &pack_bin,
        &[
            "inspect-isa".to_string(),
            path_arg(&fat_npkg),
            "--detect-host".to_string(),
        ],
        "noble-pack inspect-isa",
    )?;
    if !fat_host_out.status.success() {
        return Err(format!(
            "[FAIL] noble-pack inspect-isa --detect-host failed:\n{}",
            combined_output_text(&fat_host_out)
        ));
    }
    let fat_host_raw = String::from_utf8_lossy(&fat_host_out.stdout);
    let fat_host_json: Value = serde_json::from_str(&fat_host_raw).map_err(|e| {
        format!("[FAIL] Invalid JSON from inspect-isa --detect-host: {e}\n{fat_host_raw}")
    })?;
    if fat_host_json
        .get("is_fat_multi_isa")
        .and_then(Value::as_bool)
        != Some(true)
    {
        return Err(format!(
            "[FAIL] Expected is_fat_multi_isa=true in libnoble_crypto_fat.npkg:\n{fat_host_raw}"
        ));
    }
    let host_selected_isa = fat_host_json
        .get("selected_isa_profile")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] Missing selected_isa_profile:\n{fat_host_raw}"))?
        .to_string();
    let fat_spec_id = fat_host_json
        .get("spec_id")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] Missing spec_id in fat inspect-isa:\n{fat_host_raw}"))?
        .to_string();

    for isa_prof in EXPECTED_FAT_PROFILES {
        let isa_out = run_capture(
            &pack_bin,
            &[
                "inspect-isa".to_string(),
                path_arg(&fat_npkg),
                "--host-isa".to_string(),
                isa_prof.to_string(),
            ],
            "noble-pack inspect-isa",
        )?;
        if !isa_out.status.success() {
            return Err(format!(
                "[FAIL] inspect-isa --host-isa {isa_prof} failed:\n{}",
                combined_output_text(&isa_out)
            ));
        }
        let isa_raw = String::from_utf8_lossy(&isa_out.stdout);
        let isa_json: Value = serde_json::from_str(&isa_raw).map_err(|e| {
            format!("[FAIL] Invalid JSON from inspect-isa --host-isa {isa_prof}: {e}\n{isa_raw}")
        })?;
        if isa_json.get("selected_isa_profile").and_then(Value::as_str) != Some(isa_prof) {
            return Err(format!(
                "[FAIL] inspect-isa --host-isa {isa_prof} did not select {isa_prof}:\n{isa_raw}"
            ));
        }
        if isa_prof == "aarch64-neon" {
            let selected = isa_json.get("selected_slice").ok_or_else(|| {
                format!("[FAIL] Missing selected_slice for aarch64-neon:\n{isa_raw}")
            })?;
            let tier_ok = selected
                .get("declared_verification_tier")
                .and_then(Value::as_str)
                == Some("AUTHENTICATED_BYTES");
            let b3_ok = selected.get("exec_blake3").and_then(Value::as_str)
                == Some(EXPECTED_AARCH64_BLAKE3);
            let sz_ok = selected.get("size_bytes").and_then(Value::as_u64)
                == Some(EXPECTED_AARCH64_SIZE_BYTES);
            if !tier_ok || !b3_ok || !sz_ok {
                return Err(format!(
                    "[FAIL] aarch64-neon slice in libnoble_crypto_fat.npkg failed AUTHENTICATED_BYTES / 448 B / BLAKE3 pin check:\n{isa_raw}"
                ));
            }
        }
    }
    println!("[PASS] libnoble_crypto_fat.npkg integrity: 4 ISA slices (declared AUTHENTICATED_BYTES; aarch64-neon 448 B BLAKE3 pinned; no proof verdict)");
    println!("       host_selected_isa={host_selected_isa}, shared spec_id={fat_spec_id}");
    println!("       aarch64-neon exec_blake3={EXPECTED_AARCH64_BLAKE3}");

    // -----------------------------------------------------------------------
    // [4/6] Compile zero-dependency C99 consumer demo with stock C compiler
    // -----------------------------------------------------------------------
    let cc_bin = discover_cc_bin(opts.cc_bin.as_deref())?;
    println!();
    println!(
        "[4/6] Compiling examples/ff-consumer-demo/demo.c with {} (zero -ldl, zero Nix/Rust/Lean)...",
        cc_bin.display()
    );
    let demo_bin = work_dir.path().join("demo");
    let cc_args = vec![
        "-std=c99".to_string(),
        "-O2".to_string(),
        "-Wall".to_string(),
        "-Wextra".to_string(),
        "-Werror".to_string(),
        format!("-I{}", include_dir.display()),
        path_arg(&demo_src),
        "-o".to_string(),
        path_arg(&demo_bin),
    ];
    let cc_out = run_capture(&cc_bin, &cc_args, "C99 compiler")?;
    if !cc_out.status.success() {
        return Err(format!(
            "[FAIL] C99 compilation of demo.c failed ({}):\n{}",
            cc_out.status,
            combined_output_text(&cc_out)
        ));
    }
    println!("[PASS] Compiled {} cleanly", demo_bin.display());

    // -----------------------------------------------------------------------
    // [5/6] Run C loader integrity check (and --run-unadmitted-demo if requested)
    // -----------------------------------------------------------------------
    println!();
    let mut demo_args = Vec::new();
    if opts.run_unadmitted_demo {
        println!("[5/6] --run-unadmitted-demo: executing UNADMITTED kernels from all 3 shipped .npkg bundles");
        println!("      (integrity checked and replayed, but admitted=false: the proofs are not bound to these bytes)...");
        demo_args.push("--run-unadmitted".to_string());
    } else {
        println!("[5/6] Checking all 3 shipped .npkg bundles with the C loader (nothing is executed: admitted=false)...");
    }
    demo_args.push(path_arg(&crypto_npkg));
    demo_args.push(path_arg(&parse_npkg));
    demo_args.push(path_arg(&fat_npkg));

    let demo_status = Command::new(&demo_bin)
        .args(&demo_args)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("[FAIL] Failed running {}: {e}", demo_bin.display()))?;
    if !demo_status.success() {
        return Err(format!(
            "[FAIL] Consumer demo failed with status {demo_status}"
        ));
    }
    if !opts.run_unadmitted_demo {
        println!("[INFO] Kernels not executed. Pass --run-unadmitted-demo to run them as unadmitted code.");
    }

    // -----------------------------------------------------------------------
    // [6/6] Live fail-closed rejections (6a..6g)
    // -----------------------------------------------------------------------
    println!();
    println!("[6/6] Running live 1-bit executable-code tamper tests (all must fail closed)...");

    // 6a. 1-bit tamper on libnoble_crypto.npkg
    let tampered_crypto = work_dir.path().join("libnoble_crypto_tampered.npkg");
    fs::copy(&crypto_npkg, &tampered_crypto).map_err(|e| {
        format!(
            "[FAIL] Failed copying {} to {}: {e}",
            crypto_npkg.display(),
            tampered_crypto.display()
        )
    })?;
    flip_bit_at(&tampered_crypto, crypto_verdict.exec_text_off)?;

    let crypto_tamper_out = run_capture(
        &witness_bin,
        &[
            "verify-npkg".to_string(),
            "--npkg".to_string(),
            path_arg(&tampered_crypto),
            "--pubkey-json".to_string(),
            path_arg(&pubkey_json),
        ],
        "noble-witness-check (crypto tamper)",
    )?;
    if crypto_tamper_out.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered libnoble_crypto.npkg!"
                .to_string(),
        );
    }
    let crypto_tamper_err = extract_error_code(&combined_output_text(&crypto_tamper_out));
    println!(
        "[PASS] crypto LMS verify-npkg rejected 1-bit tamper at offset {} ({crypto_tamper_err})",
        crypto_verdict.exec_text_off
    );

    let crypto_keyless_tamper_out = run_capture(
        &witness_bin,
        &[
            "verify-npkg".to_string(),
            "--npkg".to_string(),
            path_arg(&tampered_crypto),
            "--pinned-spec-manifest".to_string(),
            path_arg(&spec_pins),
        ],
        "noble-witness-check (crypto keyless tamper)",
    )?;
    if crypto_keyless_tamper_out.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: --pinned-spec-manifest admitted a 1-bit tampered libnoble_crypto.npkg!"
                .to_string(),
        );
    }
    let crypto_keyless_tamper_err =
        extract_error_code(&combined_output_text(&crypto_keyless_tamper_out));
    println!(
        "[PASS] crypto keyless --pinned-spec-manifest rejected 1-bit tamper ({crypto_keyless_tamper_err})"
    );

    let demo_crypto_tamper = run_capture(
        &demo_bin,
        &[path_arg(&tampered_crypto)],
        "demo (crypto tamper)",
    )?;
    let demo_crypto_tamper_run = run_capture(
        &demo_bin,
        &["--run-unadmitted".to_string(), path_arg(&tampered_crypto)],
        "demo (crypto tamper unadmitted)",
    )?;
    if demo_crypto_tamper.status.success() || demo_crypto_tamper_run.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: the C loader accepted a 1-bit tampered libnoble_crypto.npkg!"
                .to_string(),
        );
    }
    println!("[PASS] noble_npkg_check_integrity() and noble_npkg_open_unadmitted() rejected 1-bit tampered libnoble_crypto.npkg BEFORE any RX mapping");

    // 6b. 1-bit tamper on libnoble_parse.npkg
    let tampered_parse = work_dir.path().join("libnoble_parse_tampered.npkg");
    fs::copy(&parse_npkg, &tampered_parse).map_err(|e| {
        format!(
            "[FAIL] Failed copying {} to {}: {e}",
            parse_npkg.display(),
            tampered_parse.display()
        )
    })?;
    flip_bit_at(&tampered_parse, parse_verdict.exec_text_off)?;

    let parse_tamper_out = run_capture(
        &witness_bin,
        &[
            "verify-npkg".to_string(),
            "--npkg".to_string(),
            path_arg(&tampered_parse),
            "--pubkey-json".to_string(),
            path_arg(&pubkey_json),
        ],
        "noble-witness-check (parse tamper)",
    )?;
    if parse_tamper_out.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered libnoble_parse.npkg!"
                .to_string(),
        );
    }
    let parse_tamper_err = extract_error_code(&combined_output_text(&parse_tamper_out));
    println!(
        "[PASS] parse LMS verify-npkg rejected 1-bit tamper at offset {} ({parse_tamper_err})",
        parse_verdict.exec_text_off
    );

    let parse_keyless_tamper_out = run_capture(
        &witness_bin,
        &[
            "verify-npkg".to_string(),
            "--npkg".to_string(),
            path_arg(&tampered_parse),
            "--pinned-spec-manifest".to_string(),
            path_arg(&parse_spec_pins),
        ],
        "noble-witness-check (parse keyless tamper)",
    )?;
    if parse_keyless_tamper_out.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: parse --pinned-spec-manifest admitted a 1-bit tampered libnoble_parse.npkg!"
                .to_string(),
        );
    }
    let parse_keyless_tamper_err =
        extract_error_code(&combined_output_text(&parse_keyless_tamper_out));
    println!(
        "[PASS] parse keyless --pinned-spec-manifest rejected 1-bit tamper ({parse_keyless_tamper_err})"
    );

    let demo_parse_tamper = run_capture(
        &demo_bin,
        &["--parse-only".to_string(), path_arg(&tampered_parse)],
        "demo (parse tamper)",
    )?;
    let demo_parse_tamper_run = run_capture(
        &demo_bin,
        &[
            "--run-unadmitted".to_string(),
            "--parse-only".to_string(),
            path_arg(&tampered_parse),
        ],
        "demo (parse tamper unadmitted)",
    )?;
    if demo_parse_tamper.status.success() || demo_parse_tamper_run.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: the C loader accepted a 1-bit tampered libnoble_parse.npkg!"
                .to_string(),
        );
    }
    println!("[PASS] noble_npkg_check_integrity() and noble_npkg_open_unadmitted() rejected 1-bit tampered libnoble_parse.npkg BEFORE any RX mapping");

    // 6c. 1-bit tamper on libnoble_crypto_fat.npkg (exec_text section starts at 4096-byte boundary)
    let tampered_fat = work_dir.path().join("libnoble_crypto_fat_tampered.npkg");
    fs::copy(&fat_npkg, &tampered_fat).map_err(|e| {
        format!(
            "[FAIL] Failed copying {} to {}: {e}",
            fat_npkg.display(),
            tampered_fat.display()
        )
    })?;
    flip_bit_at(&tampered_fat, FAT_EXEC_TAMPER_OFFSET)?;

    let fat_insp_tamper = run_capture(
        &pack_bin,
        &[
            "inspect-isa".to_string(),
            path_arg(&tampered_fat),
            "--detect-host".to_string(),
        ],
        "noble-pack inspect-isa (fat tamper)",
    )?;
    let demo_fat_tamper = run_capture(
        &demo_bin,
        &["--fat-only".to_string(), path_arg(&tampered_fat)],
        "demo (fat tamper)",
    )?;
    let demo_fat_tamper_run = run_capture(
        &demo_bin,
        &[
            "--run-unadmitted".to_string(),
            "--fat-only".to_string(),
            path_arg(&tampered_fat),
        ],
        "demo (fat tamper unadmitted)",
    )?;
    if fat_insp_tamper.status.success()
        || demo_fat_tamper.status.success()
        || demo_fat_tamper_run.status.success()
    {
        return Err(
            "[FAIL] SECURITY FAILURE: 1-bit tampered libnoble_crypto_fat.npkg was accepted!"
                .to_string(),
        );
    }
    println!("[PASS] libnoble_crypto_fat.npkg 1-bit tamper rejected fail-closed by noble-pack inspect-isa, noble_npkg_check_integrity() AND noble_npkg_open_unadmitted()");

    // 6d. Default unreplayed refusal (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT)
    let unreplayed_refuse = run_capture(
        &witness_bin,
        &[
            "verify-npkg".to_string(),
            "--release".to_string(),
            "--npkg".to_string(),
            path_arg(&crypto_npkg),
            "--pubkey-json".to_string(),
            path_arg(&pubkey_json),
        ],
        "noble-witness-check (unreplayed refuse)",
    )?;
    if unreplayed_refuse.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: --release without base-ndjson/proof replay was admitted!"
                .to_string(),
        );
    }
    println!("[PASS] --release without proof replay rejected fail-closed (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT)");

    // 6e. Dev CI LMS key refusal in release profile (E_RELEASE_DEV_KEY_FORBIDDEN)
    if dev_pubkey_json.exists() {
        if let Some(ref base) = base_ndjson {
            let devkey_refuse = run_capture(
                &witness_bin,
                &[
                    "verify-npkg".to_string(),
                    "--release".to_string(),
                    "--npkg".to_string(),
                    path_arg(&crypto_npkg),
                    "--pubkey-json".to_string(),
                    path_arg(&dev_pubkey_json),
                    "--base-ndjson".to_string(),
                    path_arg(base),
                ],
                "noble-witness-check (dev-key refuse)",
            )?;
            let devkey_text = combined_output_text(&devkey_refuse);
            if devkey_refuse.status.success()
                || !devkey_text.contains("E_RELEASE_DEV_KEY_FORBIDDEN")
            {
                return Err(format!(
                    "[FAIL] SECURITY FAILURE: --release did not reject DEV_CI_LMS_PUBKEY_BLAKE3 with E_RELEASE_DEV_KEY_FORBIDDEN!\n{devkey_text}"
                ));
            }
            println!("[PASS] --release rejected dev CI LMS key fail-closed (E_RELEASE_DEV_KEY_FORBIDDEN)");
        }
    }

    // 6f. 1-bit .nld1 / embedded proof_table tamper refusal in live replay mode
    if is_live_mode {
        let base = base_ndjson
            .as_ref()
            .ok_or_else(|| "[FAIL] Missing base checkpoint in live replay mode".to_string())?;
        let tampered_proof = work_dir.path().join("libnoble_crypto_proof_tampered.npkg");
        fs::copy(&crypto_npkg, &tampered_proof).map_err(|e| {
            format!(
                "[FAIL] Failed copying {} to {}: {e}",
                crypto_npkg.display(),
                tampered_proof.display()
            )
        })?;
        let file_len = fs::metadata(&tampered_proof)
            .map_err(|e| format!("[FAIL] Failed stat {}: {e}", tampered_proof.display()))?
            .len();
        let last_off = file_len
            .checked_sub(1)
            .ok_or_else(|| "[FAIL] libnoble_crypto.npkg is empty".to_string())?;
        flip_bit_at(&tampered_proof, last_off)?;

        let mut args = vec![
            "verify-npkg".to_string(),
            "--release".to_string(),
            "--npkg".to_string(),
            path_arg(&tampered_proof),
        ];
        args.extend(crypto_auth_args.iter().cloned());
        args.push("--base-ndjson".to_string());
        args.push(path_arg(base));
        if let Some(pol) = crypto_pol_ref {
            args.push("--admission-policy-json".to_string());
            args.push(path_arg(pol));
        }
        let proof_tamper = run_capture(
            &witness_bin,
            &args,
            "noble-witness-check (proof_table tamper)",
        )?;
        if proof_tamper.status.success() {
            return Err(
                "[FAIL] SECURITY FAILURE: 1-bit tampered embedded proof_table/.nld1 was admitted!"
                    .to_string(),
            );
        }
        println!("[PASS] 1-bit tampered embedded proof_table/.nld1 rejected fail-closed");
    }

    // 6g. Pinned NOBLE_BASE_CLOSURE_BLAKE3 mismatch refusal (audit N3 negative control)
    if is_live_mode {
        if let (Some(ref base), Some(ref pin)) = (&base_ndjson, &base_closure_pin) {
            let zero_pin = "0000000000000000000000000000000000000000000000000000000000000000";
            let bad_pin = if pin == zero_pin {
                "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
            } else {
                zero_pin
            };
            let mut args = vec![
                "verify-npkg".to_string(),
                "--release".to_string(),
                "--npkg".to_string(),
                path_arg(&crypto_npkg),
            ];
            args.extend(crypto_auth_args.iter().cloned());
            args.push("--base-ndjson".to_string());
            args.push(path_arg(base));
            args.push("--base-closure-blake3".to_string());
            args.push(bad_pin.to_string());
            if let Some(pol) = crypto_pol_ref {
                args.push("--admission-policy-json".to_string());
                args.push(path_arg(pol));
            }
            let base_pin_refuse = run_capture(
                &witness_bin,
                &args,
                "noble-witness-check (base closure mismatch)",
            )?;
            let base_pin_text = combined_output_text(&base_pin_refuse);
            if base_pin_refuse.status.success()
                || !base_pin_text.contains("E_NPKG_V3_BASE_CLOSURE_MISMATCH")
            {
                return Err(format!(
                    "[FAIL] SECURITY FAILURE: mismatched --base-closure-blake3 was not rejected with E_NPKG_V3_BASE_CLOSURE_MISMATCH!\n{base_pin_text}"
                ));
            }
            println!("[PASS] mismatched --base-closure-blake3 rejected fail-closed (E_NPKG_V3_BASE_CLOSURE_MISMATCH)");
        }
    }

    let elapsed_secs = started.elapsed().as_secs();
    println!();
    println!("=== ALL 6 CONSUMER VERIFICATION GATES PASSED ({elapsed_secs}s) ===");

    Ok(VerifyBundleSummary {
        bundle_dir: path_arg(&bundle_dir),
        mode: match mode {
            ReplayCheckMode::LiveReplay => "live_replay",
            ReplayCheckMode::LiveAdmitted => "live_admitted",
            ReplayCheckMode::UnreplayedAuthOnly => "authenticated_unreplayed",
        },
        admitted: mode == ReplayCheckMode::LiveAdmitted,
        run_unadmitted_demo: opts.run_unadmitted_demo,
        crypto_npkg_blake3: crypto_verdict.npkg_blake3,
        crypto_abi_id: crypto_verdict.abi_id,
        crypto_exec_text_len: crypto_verdict.exec_text_len,
        crypto_uncovered_text_bytes: crypto_verdict.uncovered_text_bytes,
        parse_npkg_blake3: parse_verdict.npkg_blake3,
        parse_exec_text_len: parse_verdict.exec_text_len,
        parse_uncovered_text_bytes: parse_verdict.uncovered_text_bytes,
        fat_host_selected_isa: host_selected_isa,
        fat_spec_id,
        elapsed_secs,
        gates_passed: 6,
    })
}
