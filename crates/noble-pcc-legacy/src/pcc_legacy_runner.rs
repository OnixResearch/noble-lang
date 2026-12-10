#![forbid(unsafe_code)]
//! Legacy Pre-ReleaseChecker Lean Sandbox, Dual-Kernel Recheck, and Base-`.olean` Cache Engine
//! extracted from `noble-pcc::pcc_elf` into `noble-pcc-legacy`.
//!
//! Canonical release verification in `noble-pcc` runs exclusively through `noble_pcc::release`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

use serde::{Deserialize, Serialize};

use noble_pcc::pcc_elf::{
    apply_scrubbed_lean_env,
    apply_scrubbed_lean_env_with_paths, create_exclusive_private_sandbox_dir,
    create_unique_private_sandbox_root, current_effective_uid, normalize_hash_64_hex,
    resolve_and_verify_independent_kernel_tools, set_mode_checked, LeanTrustOptions, PccElfError,
};
use crate::pcc_linked_core::VerifiedOleanBytes;

/// Legacy `.olean` bytes + BLAKE3 wrapper for pre-ReleaseChecker diagnostic cache paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacyOleanBytes {
    bytes: Vec<u8>,
    blake3: String,
}

impl LegacyOleanBytes {
    pub fn from_authenticated_bytes(
        bytes: Vec<u8>,
        expected_blake3: &str,
        err_code: &'static str,
        context: &str,
    ) -> Result<Self, PccElfError> {
        let expected = normalize_hash_64_hex(expected_blake3, context)?;
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if actual != expected {
            return Err(PccElfError::new(
                err_code,
                format!("{context}: blake3 mismatch (expected {expected}, got {actual})"),
            ));
        }
        Ok(Self {
            bytes,
            blake3: actual,
        })
    }

    pub fn from_private_sandbox_build(path: &Path) -> Result<Self, PccElfError> {
        let meta = fs::symlink_metadata(path).map_err(|e| {
            PccElfError::new("E_PCC_OLEAN_IO", format!("failed inspecting `{}`: {e}", path.display()))
        })?;
        if !meta.file_type().is_file() {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_SYMLINK_FORBIDDEN",
                format!("non-regular olean `{}`", path.display()),
            ));
        }
        let bytes = fs::read(path).map_err(|e| {
            PccElfError::new("E_PCC_OLEAN_IO", format!("failed reading `{}`: {e}", path.display()))
        })?;
        let blake3 = blake3::hash(&bytes).to_hex().to_string();
        Ok(Self { bytes, blake3 })
    }

    pub fn from_verified(v: &VerifiedOleanBytes) -> Self {
        Self {
            bytes: v.as_bytes().to_vec(),
            blake3: v.blake3().to_string(),
        }
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn blake3(&self) -> &str {
        &self.blake3
    }
}
use crate::pcc_store_world_cli::write_unique_exclusive_tmp;
use noble_ssa::ir::blake3_domain;

pub struct SubprocessOutput {
    pub exit_code: Option<i32>,
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
    pub elapsed_ms: u64,
}

/// Runs a subprocess with hard wall-clock timeout and non-blocking stdout/stderr pipe draining.
pub fn run_command_with_timeout(
    cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<SubprocessOutput, PccElfError> {
    run_command_with_timeout_capped(cmd, timeout_ms, label, None)
}

/// Runs a subprocess with hard wall-clock timeout and optional bounded stdout/stderr cap.
pub fn run_command_with_timeout_capped(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
    max_stream_bytes: Option<usize>,
) -> Result<SubprocessOutput, PccElfError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed spawning `{label}`: {e}"),
        )
    })?;

    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let cap_out = max_stream_bytes;
    let cap_err = max_stream_bytes;

    fn read_stream<R: std::io::Read>(pipe: &mut Option<R>, cap: Option<usize>) -> (Vec<u8>, bool) {
        let mut buf = Vec::new();
        let mut overflow = false;
        if let Some(p) = pipe {
            if let Some(limit) = cap {
                let mut chunk = [0u8; 8192];
                loop {
                    match p.read(&mut chunk) {
                        Ok(0) => break,
                        Ok(n) => {
                            if buf.len().saturating_add(n) > limit {
                                overflow = true;
                                break;
                            }
                            buf.extend_from_slice(&chunk[..n]);
                        }
                        Err(_) => break,
                    }
                }
            } else {
                let _ = p.read_to_end(&mut buf);
            }
        }
        (buf, overflow)
    }

    let stdout_handle = thread::spawn(move || read_stream(&mut stdout_pipe, cap_out));
    let stderr_handle = thread::spawn(move || read_stream(&mut stderr_pipe, cap_err));

    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed waiting on `{label}`: {e}"),
                ));
            }
        }
    };

    let elapsed_ms = start.elapsed().as_millis() as u64;
    let (stdout_bytes, stdout_overflow) = stdout_handle.join().unwrap_or_default();
    let (stderr_bytes, stderr_overflow) = stderr_handle.join().unwrap_or_default();
    if let Some(limit) = max_stream_bytes {
        if stdout_overflow || stderr_overflow {
            return Err(PccElfError::new(
                "E_PCC_OUTPUT_LIMIT_EXCEEDED",
                format!("`{label}` exceeded maximum output size of {limit} bytes"),
            ));
        }
    }
    let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
    let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

    let Some(st) = status else {
        let combined = format!("{stdout}{stderr}");
        return Err(PccElfError::new(
            "E_PCC_LEAN_TIMEOUT",
            format!("`{label}` exceeded hard timeout of {timeout_ms} ms"),
        )
        .with_lean_details(
            elapsed_ms,
            Vec::new(),
            if combined.is_empty() {
                None
            } else {
                Some(combined)
            },
        ));
    };

    Ok(SubprocessOutput {
        exit_code: st.code(),
        success: st.success(),
        stdout,
        stderr,
        elapsed_ms,
    })
}

pub struct LeanSandbox {
    pub root: PathBuf,
    pub cwd: PathBuf,
    pub home: PathBuf,
    pub tmp: PathBuf,
    pub src: PathBuf,
    pub src_snapshot: PathBuf,
    pub build_stage: PathBuf,
    pub staged_base: PathBuf,
    pub staged_callees: PathBuf,
    pub out_olean: PathBuf,
}



impl LeanSandbox {
    pub fn create(tag: &str) -> Result<Self, PccElfError> {
        let root =
            create_unique_private_sandbox_root(&std::env::temp_dir(), &format!("noble_pcc_{tag}"))?;
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src = root.join("src");
        let src_snapshot = root.join("src_snapshot");
        let build_stage = root.join("build_stage");
        let staged_base = root.join("staged_base");
        let staged_callees = root.join("staged_callees");
        let out_olean = root.join("out_olean");
        let init_res: Result<(), PccElfError> = (|| {
            for dir in [
                &cwd,
                &home,
                &tmp,
                &src,
                &src_snapshot,
                &build_stage,
                &staged_base,
                &staged_callees,
                &out_olean,
            ] {
                create_exclusive_private_sandbox_dir(dir)?;
            }
            set_mode_checked(&cwd, 0o700)?;
            set_mode_checked(&home, 0o500)?;
            set_mode_checked(&tmp, 0o700)?;
            Ok(())
        })();
        if let Err(err) = init_res {
            for dir in [
                &cwd,
                &home,
                &src,
                &src_snapshot,
                &build_stage,
                &staged_base,
                &staged_callees,
                &out_olean,
                &root,
            ] {
                let _ = set_mode_checked(dir, 0o700);
            }
            let _ = fs::remove_dir_all(&root);
            return Err(err);
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src,
            src_snapshot,
            build_stage,
            staged_base,
            staged_callees,
            out_olean,
        })
    }

    pub fn apply_sanitized_env(&self, cmd: &mut Command, lean_bin: &Path, olean_dir: Option<&Path>) {
        apply_scrubbed_lean_env(cmd, lean_bin, &self.cwd, &self.home, &self.tmp, olean_dir);
    }
}

impl Drop for LeanSandbox {
    fn drop(&mut self) {
        for dir in [
            &self.cwd,
            &self.home,
            &self.tmp,
            &self.src,
            &self.src_snapshot,
            &self.build_stage,
            &self.staged_base,
            &self.staged_callees,
            &self.out_olean,
            &self.root,
        ] {
            let _ = set_mode_checked(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Strict pure-kernel axiom allowlist (`["propext", "Classical.choice", "Quot.sound"]`).
pub fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

/// Parse `#print axioms <theorem_name>` output and enforce STRICT pure-kernel axioms
/// (`⊆ ["propext", "Classical.choice", "Quot.sound"]`, `0 sorryAx`, `0` native axioms).
pub fn parse_and_validate_pure_kernel_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let prefix_dep = format!("'{theorem_name}' depends on axioms: [");
    let prefix_none = format!("'{theorem_name}' does not depend on any axioms");
    for line in stdout.lines() {
        let t = line.trim();
        if t == prefix_none {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&prefix_dep) {
            let Some(inner) = rest.strip_suffix(']') else {
                return Err(PccElfError::new(
                    "E_PCC_AXIOM_AUDIT_FAILED",
                    format!("malformed `#print axioms` line: `{t}`"),
                ));
            };
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let forbidden: Vec<String> = axioms
                .iter()
                .filter(|a| !is_pure_kernel_axiom(a))
                .cloned()
                .collect();
            if !forbidden.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!(
                        "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                        forbidden.join(", ")
                    ),
                ));
            }
            return Ok(axioms);
        }
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}

/// Parse `nanoda_bin` stdout for `Checked N declarations with no errors` (`N > 0`).
pub fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Single canonical `leanexport` NDJSON closure auditor shared by `pcc_leaf`, `pcc_linked`,
/// `pcc_store_world`, and `pcc_store_world_regalloc`.
pub fn inspect_pure_export_closure(
    export_path: &Path,
    required_theorems: &[&str],
) -> Result<(String, usize, String, Vec<String>), PccElfError> {
    use std::io::{BufRead as _, BufReader};
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output: {e}"),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    for (line_idx, line_res) in BufReader::new(raw_bytes.as_slice()).lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("NDJSON read error line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(ver) = item
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(|v| v.as_str())
        {
            format_version = Some(ver.to_string());
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                    if let Some(prefix) = names.get(&pre_id) {
                        if let Some(tail) = part
                            .get("str")
                            .and_then(|v| v.as_str())
                            .map(ToString::to_string)
                            .or_else(|| {
                                part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string())
                            })
                        {
                            let full = if prefix.is_empty() {
                                tail
                            } else {
                                format!("{prefix}.{tail}")
                            };
                            names.insert(index, full);
                        }
                    }
                }
            }
        }
        for kind in ["axiom", "thm"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|o| o.get("name"))
                .and_then(|v| v.as_u64())
            {
                if let Some(name) = names.get(&id) {
                    if kind == "axiom" {
                        axioms.insert(name.clone());
                    } else {
                        found_theorems.insert(name.clone());
                    }
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;
    for &req in required_theorems {
        if !found_theorems.contains(req) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{req}`"),
            ));
        }
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|a| !is_pure_kernel_axiom(a))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "export closure declares forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }
    let ordered: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    Ok((format_version, exported_bytes, export_blake3, ordered))
}

/// Validate `leanchecker-paranoid --fresh --verbose <mod_name>` stdout/stderr sentinel and
/// zero diagnostic error tokens (Invariant #6).
pub fn validate_leanchecker_paranoid_output(
    mod_name: &str,
    stdout: &str,
    stderr: &str,
) -> Result<(), String> {
    let expected_sentinel = format!("replaying {mod_name} with --fresh");
    if !stdout.contains(&expected_sentinel) {
        return Err(format!(
            "missing expected leanchecker-paranoid sentinel `{expected_sentinel}`"
        ));
    }
    let combined_lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in [
        "error:",
        "unknown module",
        "unknown constant",
        "unknown declaration",
        "panic",
    ] {
        if combined_lower.contains(forbidden) {
            return Err(format!(
                "leanchecker-paranoid output contained unexpected diagnostic `{forbidden}`"
            ));
        }
    }
    Ok(())
}

pub struct SharedDualKernelParams<'a> {
    pub lean_bin: &'a Path,
    pub olean_paths: &'a [&'a Path],
    pub mod_name: &'a str,
    pub required_theorems: &'a [&'a str],
    pub sandbox: &'a LeanSandbox,
    pub timeout_ms: u64,
    pub paranoid_timeout_ms: u64,
    pub run_paranoid: bool,
    pub leanexport_max_bytes: Option<usize>,
    pub trust: &'a LeanTrustOptions,
}

pub struct SharedDualKernelOutput {
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
}

/// Canonical shared dual-kernel independent re-checker (`leanexport` + strict 8 MiB `nanoda_bin` +
/// optional `leanchecker-paranoid --fresh --verbose`) used by `pcc_leaf`, `pcc_linked`,
/// `pcc_store_world`, and `pcc_store_world_regalloc`.
pub fn run_shared_dual_kernel_recheck(
    params: &SharedDualKernelParams<'_>,
) -> Result<SharedDualKernelOutput, PccElfError> {
    const STRICT_NANODA_STACK_BYTES: u64 = 8_388_608;
    let SharedDualKernelParams {
        lean_bin,
        olean_paths,
        mod_name,
        required_theorems,
        sandbox,
        timeout_ms,
        paranoid_timeout_ms,
        run_paranoid,
        leanexport_max_bytes,
        trust,
    } = *params;
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for &req in required_theorems {
        exp_cmd.arg(req);
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let exp_out = run_command_with_timeout_capped(
        exp_cmd,
        timeout_ms,
        "leanexport",
        leanexport_max_bytes,
    )?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("leanexport failed (exit {:?})", exp_out.exit_code),
        )
        .with_lean_details(
            exp_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", exp_out.stdout, exp_out.stderr)),
        ));
    }
    fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
        PccElfError::new("E_PCC_TEMP_IO", format!("failed writing export file: {e}"))
    })?;

    let (format_version, exported_bytes, export_blake3, axioms) =
        inspect_pure_export_closure(&export_path, required_theorems)?;

    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": STRICT_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg).unwrap_or_default(),
    )
    .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", format!("failed writing nanoda cfg: {e}")))?;

    let mut nan_cmd = Command::new(&ind_tools.nanoda_bin);
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let nan_out = run_command_with_timeout(nan_cmd, timeout_ms, "nanoda_bin (8 MiB stack)")?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "nanoda_bin (8 MiB stack) rejected export (exit {:?})",
                nan_out.exit_code
            ),
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    }
    let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "nanoda_bin exited 0 without `Checked N declarations with no errors` sentinel",
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    };

    let (leanchecker_paranoid_passed, leanchecker_paranoid_ms) = if run_paranoid {
        let mut lc_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
        lc_cmd.args(["--fresh", "--verbose", mod_name]);
        apply_scrubbed_lean_env_with_paths(
            &mut lc_cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            olean_paths,
        );
        let lc_out = run_command_with_timeout(
            lc_cmd,
            paranoid_timeout_ms,
            "leanchecker-paranoid --fresh",
        )?;
        if !lc_out.success || lc_out.exit_code != Some(0) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!(
                    "leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?})",
                    lc_out.exit_code
                ),
            )
            .with_lean_details(
                lc_out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
            ));
        }
        if let Err(reason) =
            validate_leanchecker_paranoid_output(mod_name, &lc_out.stdout, &lc_out.stderr)
        {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!(
                    "leanchecker-paranoid --fresh sentinel/diagnostic check failed for `{mod_name}`: {reason}"
                ),
            )
            .with_lean_details(
                lc_out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
            ));
        }
        (true, lc_out.elapsed_ms)
    } else {
        (false, 0)
    };

    Ok(SharedDualKernelOutput {
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: STRICT_NANODA_STACK_BYTES,
        leanchecker_paranoid_passed,
        leanchecker_paranoid_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
    })
}

// ============================================================================
// Shared Zero-TOCTOU Base-`.olean` Closure Compilation, Manifest & Staging
// ============================================================================

/// Cryptographic sidecar manifest (`base-oleans-manifest.json`) authenticating every base
/// semantics `.olean` in a cache directory against `semantics_blake3` and `lean_binary_sha256`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaseOleansManifest {
    pub schema: String,
    pub semantics_blake3: String,
    pub lean_binary_sha256: String,
    pub modules: BTreeMap<String, String>,
    pub manifest_blake3: String,
}

/// Parameterization for a base Lean semantics `.olean` closure (`pcc_linked`, `pcc_store_world`).
#[derive(Clone, Copy, Debug)]
pub struct BaseOleanClosureSpec<'a> {
    pub manifest_filename: &'a str,
    pub manifest_schema: &'a str,
    pub manifest_domain: &'a str,
    pub cache_prefix: &'a str,
    pub modules: &'a [&'a str],
    pub build_timeout_ms: u64,
}

/// Compute canonical domain-separated BLAKE3 over `BaseOleansManifest` fields.
pub fn compute_base_oleans_manifest_blake3_for(
    schema: &str,
    domain: &str,
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    modules: &BTreeMap<String, String>,
) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(schema.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_binary_sha256.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(modules.len() as u64).to_le_bytes());
    for (k, v) in modules {
        buf.extend_from_slice(k.as_bytes());
        buf.push(0);
        buf.extend_from_slice(v.as_bytes());
        buf.push(0);
    }
    blake3_domain(domain, &buf)
}

/// Verify compiled-in semantics closure pin (and optional `--expected-source-closure`).
/// Fails closed with `E_PCC_SEMANTICS_PIN_MISMATCH` unless `trust.allow_unpinned_semantics`.
pub fn verify_semantics_closure_pin(
    label: &str,
    pin_name: &str,
    semantics_blake3: &str,
    compiled_in_pin: &str,
    trust: &LeanTrustOptions,
) -> Result<bool, PccElfError> {
    if let Some(ref explicit) = trust.expected_source_closure {
        let norm = explicit.trim().to_ascii_lowercase();
        if norm.len() != 64 || !norm.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "invalid --expected-source-closure digest `{explicit}` (expected 64 hex chars)"
                ),
            ));
        }
        if semantics_blake3 != norm {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "{label} semantics_blake3 ({semantics_blake3}) disagrees with --expected-source-closure ({norm})"
                ),
            ));
        }
    }
    let matches_pin = semantics_blake3 == compiled_in_pin;
    if !matches_pin && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "{label} semantics_blake3 ({semantics_blake3}) disagrees with compiled-in {pin_name} ({compiled_in_pin}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }
    Ok(matches_pin)
}

/// Enforce optional `--require-pinned-oleans` / `--expected-olean-blake3` expectations on a
/// single module hash fail-closed with `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`.
pub fn check_pinned_olean_expectations(
    mod_name: &str,
    actual_hash: &str,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let has_pins = !trust.expected_olean_blake3.is_empty();
    if trust.require_pinned_oleans && !has_pins {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }
    if has_pins {
        let Some(expected_hash) = trust.expected_olean_blake3.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!("expected_olean_blake3 pin table missing module `{mod_name}`"),
            ));
        };
        if actual_hash != expected_hash {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!(
                    "module `{mod_name}.olean` BLAKE3 ({actual_hash}) disagrees with pinned expected BLAKE3 ({expected_hash})"
                ),
            ));
        }
    }
    Ok(())
}

/// Materialize exact in-memory `sources` for `modules` into private `snapshot_dir` (`0o400` files
/// inside `0o500` dir) for zero-TOCTOU cold Lean compilation.
pub fn materialize_readonly_source_snapshot(
    modules: &[&str],
    sources: &BTreeMap<String, Vec<u8>>,
    snapshot_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(snapshot_dir, 0o700)?;
    for &mod_name in modules {
        let bytes = sources.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory source snapshot missing `{mod_name}`"),
            )
        })?;
        let dst = snapshot_dir.join(format!("{mod_name}.lean"));
        fs::write(&dst, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing pinned source snapshot {}: {e}", dst.display()),
            )
        })?;
        set_mode_checked(&dst, 0o400)?;
    }
    set_mode_checked(snapshot_dir, 0o500)?;
    Ok(())
}

/// Stage ONLY already-verified in-memory `LegacyOleanBytes` for `modules` into private
/// `staged_base_dir` (`0o400` files, optionally locking `staged_base_dir` to `0o500`).
pub fn stage_verified_oleans_into_dir(
    modules: &[&str],
    verified_oleans: &BTreeMap<String, LegacyOleanBytes>,
    staged_base_dir: &Path,
    lock_dir: bool,
) -> Result<(), PccElfError> {
    set_mode_checked(staged_base_dir, 0o700)?;
    for &mod_name in modules {
        let verified = verified_oleans.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("verified base `.olean` map missing module `{mod_name}`"),
            )
        })?;
        let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
        fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&staged_path, 0o400)?;
    }
    if lock_dir {
        set_mode_checked(staged_base_dir, 0o500)?;
    }
    Ok(())
}

/// Read one regular non-symlink `.olean` file from `olean_dir`, authenticate its raw bytes
/// against `recorded_hash` into `LegacyOleanBytes`, and enforce external `trust` pins.
pub fn read_regular_olean_authenticated(
    olean_dir: &Path,
    mod_name: &str,
    recorded_hash: &str,
    trust: &LeanTrustOptions,
) -> Result<LegacyOleanBytes, PccElfError> {
    let olean_path = olean_dir.join(format!("{mod_name}.olean"));
    let meta = fs::symlink_metadata(&olean_path).map_err(|_| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("base `.olean` cache missing `{mod_name}.olean` listed in manifest"),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "base `.olean` {} must be a regular non-symlink file",
                olean_path.display()
            ),
        ));
    }
    let bytes = fs::read(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("failed reading `{}`: {e}", olean_path.display()),
        )
    })?;
    let verified = LegacyOleanBytes::from_authenticated_bytes(
        bytes,
        recorded_hash,
        "E_PCC_OLEAN_CACHE_TAMPERED",
        &format!("tampered base `.olean` `{mod_name}.olean`"),
    )?;
    check_pinned_olean_expectations(mod_name, verified.blake3(), trust)?;
    Ok(verified)
}

/// Parameters for `compile_and_publish_base_module_in_sandbox`.
pub struct CompileBaseModuleParams<'a> {
    pub mod_name: &'a str,
    pub lean_bin: &'a Path,
    pub sandbox: &'a LeanSandbox,
    pub olean_dir: &'a Path,
    pub timeout_ms: u64,
    pub trust: &'a LeanTrustOptions,
    pub enforce_pinned_table: bool,
}

/// Compile one base semantics `.lean` module strictly inside private `sandbox.build_stage` from
/// `sandbox.src_snapshot`, authenticate into `LegacyOleanBytes`, check optional external pins,
/// lock `0o400` in `sandbox.build_stage`, and atomically publish a copy to `olean_dir`.
pub fn compile_and_publish_base_module_in_sandbox(
    params: &CompileBaseModuleParams<'_>,
) -> Result<LegacyOleanBytes, PccElfError> {
    let CompileBaseModuleParams {
        mod_name,
        lean_bin,
        sandbox,
        olean_dir,
        timeout_ms,
        trust,
        enforce_pinned_table,
    } = *params;
    let src_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
    let olean_path = olean_dir.join(format!("{mod_name}.olean"));
    let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
    let private_tmp_olean = sandbox.build_stage.join(format!(
        ".{mod_name}.olean.compile.{}.{}",
        std::process::id(),
        TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut cmd = Command::new(lean_bin);
    cmd.arg("-R")
        .arg(&sandbox.src_snapshot)
        .arg("-o")
        .arg(&private_tmp_olean)
        .arg(&src_path);
    apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[sandbox.build_stage.as_path()],
    );
    let out = run_command_with_timeout_capped(
        cmd,
        timeout_ms,
        &format!("lean -o {mod_name}.olean"),
        None,
    )?;
    if !out.success || out.exit_code != Some(0) {
        let _ = fs::remove_file(&private_tmp_olean);
        return Err(PccElfError::new(
            "E_PCC_PROOF_LIB_BUILD_FAILED",
            format!(
                "failed compiling `{mod_name}.lean` into private sandbox build_stage (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(
            out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", out.stdout, out.stderr)),
        ));
    }
    let verified = LegacyOleanBytes::from_private_sandbox_build(&private_tmp_olean)?;
    if let Some(expected_hash) = trust
        .expected_olean_blake3
        .get(mod_name)
        .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
    {
        if !verified.blake3().eq_ignore_ascii_case(expected_hash.trim()) {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(PccElfError::new(
                "E_RELEASE_BASE_TAMPERED",
                format!(
                    "cold-built module `{mod_name}.olean` BLAKE3 ({}) disagrees with pinned expected BLAKE3 ({})",
                    verified.blake3(),
                    expected_hash.trim()
                ),
            ));
        }
    }
    if enforce_pinned_table {
        if let Err(err) = check_pinned_olean_expectations(mod_name, verified.blake3(), trust) {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(err);
        }
    }
    fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
        let _ = fs::remove_file(&private_tmp_olean);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed staging compiled dependency `{mod_name}.olean`: {e}"),
        )
    })?;
    set_mode_checked(&build_stage_olean, 0o400)?;
    let pub_tmp = write_unique_exclusive_tmp(
        olean_dir,
        &format!("{mod_name}.olean"),
        verified.as_bytes(),
    )?;
    fs::rename(&pub_tmp, &olean_path).map_err(|e| {
        let _ = fs::remove_file(&pub_tmp);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed moving `{mod_name}.olean` into cache: {e}"),
        )
    })?;
    Ok(verified)
}

/// Verify `base-oleans-manifest.json` and read EVERY base `.olean` in `spec.modules` ONCE into
/// `LegacyOleanBytes` fail-closed.
pub fn verify_and_read_shared_base_oleans_manifest(
    spec: &BaseOleanClosureSpec<'_>,
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<(BaseOleansManifest, BTreeMap<String, LegacyOleanBytes>), PccElfError> {
    let manifest_path = olean_dir.join(spec.manifest_filename);
    let manifest_meta = fs::symlink_metadata(&manifest_path).map_err(|_| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "missing cryptographic base `.olean` manifest {} (refusing bare/unmanifested `.olean` files)",
                manifest_path.display()
            ),
        )
    })?;
    if manifest_meta.file_type().is_symlink() || !manifest_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "base `.olean` manifest {} must be a regular non-symlink file",
                manifest_path.display()
            ),
        ));
    }
    let raw = fs::read_to_string(&manifest_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("failed reading base `.olean` manifest {}: {e}", manifest_path.display()),
        )
    })?;
    let manifest: BaseOleansManifest = serde_json::from_str(&raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("malformed base `.olean` manifest {}: {e}", manifest_path.display()),
        )
    })?;
    let expected_manifest_hash = compute_base_oleans_manifest_blake3_for(
        spec.manifest_schema,
        spec.manifest_domain,
        &manifest.semantics_blake3,
        &manifest.lean_binary_sha256,
        &manifest.modules,
    );
    if manifest.schema != spec.manifest_schema
        || manifest.semantics_blake3 != expected_semantics_blake3
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.manifest_blake3 != expected_manifest_hash
        || manifest.modules.len() != spec.modules.len()
    {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "base `.olean` manifest at {} failed semantics_blake3/lean_binary_sha256/integrity check (expected semantics={}, manifest semantics={})",
                manifest_path.display(),
                expected_semantics_blake3,
                manifest.semantics_blake3
            ),
        ));
    }
    let mut verified_map: BTreeMap<String, LegacyOleanBytes> = BTreeMap::new();
    for &mod_name in spec.modules {
        let Some(recorded_hash) = manifest.modules.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("base `.olean` manifest missing module `{mod_name}`"),
            ));
        };
        let verified = read_regular_olean_authenticated(olean_dir, mod_name, recorded_hash, trust)?;
        verified_map.insert(mod_name.to_string(), verified);
    }
    Ok((manifest, verified_map))
}

/// Parameters for `ensure_shared_base_closure_oleans`.
pub struct EnsureBaseClosureOleansParams<'a> {
    pub spec: &'a BaseOleanClosureSpec<'a>,
    pub source_snapshot: &'a BTreeMap<String, Vec<u8>>,
    pub lean_bin: &'a Path,
    pub lean_binary_sha256: &'a str,
    pub semantics_blake3: &'a str,
    pub explicit_olean_dir: Option<&'a Path>,
    pub is_registering: bool,
    pub sandbox: &'a LeanSandbox,
    pub trust: &'a LeanTrustOptions,
}

/// Shared warm-authentication / cold-sandbox-build driver for `pcc_linked` and `pcc_store_world`
/// base `.olean` closures.
pub fn ensure_shared_base_closure_oleans(
    params: &EnsureBaseClosureOleansParams<'_>,
) -> Result<(BTreeMap<String, LegacyOleanBytes>, bool), PccElfError> {
    let EnsureBaseClosureOleansParams {
        spec,
        source_snapshot,
        lean_bin,
        lean_binary_sha256,
        semantics_blake3,
        explicit_olean_dir,
        is_registering,
        sandbox,
        trust,
    } = *params;
    let olean_dir = match explicit_olean_dir {
        Some(p) => {
            fs::create_dir_all(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating olean dir {}: {e}", p.display()),
                )
            })?;
            fs::canonicalize(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed canonicalizing olean dir {}: {e}", p.display()),
                )
            })?
        }
        None => {
            let root = resolve_private_olean_cache_root()?;
            let lean_tag = &lean_binary_sha256[..lean_binary_sha256.len().min(12)];
            let dir = root.join(format!("{}_{}_{lean_tag}", spec.cache_prefix, &semantics_blake3[..16]));
            fs::create_dir_all(&dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating private olean cache dir {}: {e}", dir.display()),
                )
            })?;
            set_mode_checked(&dir, 0o700)?;
            fs::canonicalize(&dir).unwrap_or(dir)
        }
    };

    let manifest_path = olean_dir.join(spec.manifest_filename);
    let has_any_existing_olean = spec
        .modules
        .iter()
        .any(|m| fs::symlink_metadata(olean_dir.join(format!("{m}.olean"))).is_ok());
    let has_warm_cache = fs::symlink_metadata(&manifest_path).is_ok() || has_any_existing_olean;
    let has_external_base_pins =
        trust.require_pinned_oleans && !trust.expected_olean_blake3.is_empty();

    if trust.require_pinned_oleans && trust.expected_olean_blake3.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }

    if has_warm_cache {
        if has_external_base_pins {
            let (_manifest, verified_map) = verify_and_read_shared_base_oleans_manifest(
                spec,
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, true));
        }
        if is_registering {
            if explicit_olean_dir.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_REGISTER_UNPINNED_BASE_CACHE",
                    format!(
                        "--register-store refuses unpinned warm --olean-dir `{}`; pass an empty --olean-dir for a clean cold build or supply --require-pinned-oleans with explicit --expected-olean-blake3 pins",
                        olean_dir.display()
                    ),
                ));
            }
        } else if explicit_olean_dir.is_some() {
            if !trust.allow_unpinned_base_cache {
                return Err(PccElfError::new(
                    "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                    format!(
                        "refusing unpinned warm --olean-dir `{}` pre-elaboration; pass an empty --olean-dir for a clean cold build, supply --require-pinned-oleans --expected-olean-blake3 <MOD=HEX,...>, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                        olean_dir.display()
                    ),
                ));
            }
            let (_manifest, verified_map) = verify_and_read_shared_base_oleans_manifest(
                spec,
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, false));
        } else if trust.allow_unpinned_base_cache {
            let (_manifest, verified_map) = verify_and_read_shared_base_oleans_manifest(
                spec,
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, false));
        }
    }

    materialize_readonly_source_snapshot(spec.modules, source_snapshot, &sandbox.src_snapshot)?;
    let mut modules: BTreeMap<String, String> = BTreeMap::new();
    let mut verified_map: BTreeMap<String, LegacyOleanBytes> = BTreeMap::new();
    for &mod_name in spec.modules {
        let verified = compile_and_publish_base_module_in_sandbox(&CompileBaseModuleParams {
            mod_name,
            lean_bin,
            sandbox,
            olean_dir: &olean_dir,
            timeout_ms: spec.build_timeout_ms,
            trust,
            enforce_pinned_table: true,
        })?;
        modules.insert(mod_name.to_string(), verified.blake3().to_string());
        verified_map.insert(mod_name.to_string(), verified);
    }

    let manifest_blake3 = compute_base_oleans_manifest_blake3_for(
        spec.manifest_schema,
        spec.manifest_domain,
        semantics_blake3,
        lean_binary_sha256,
        &modules,
    );
    let manifest = BaseOleansManifest {
        schema: spec.manifest_schema.to_string(),
        semantics_blake3: semantics_blake3.to_string(),
        lean_binary_sha256: lean_binary_sha256.to_string(),
        modules,
        manifest_blake3,
    };
    let manifest_json = serde_json::to_string_pretty(&manifest).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing base olean manifest: {e}"),
        )
    })?;
    let manifest_payload = format!("{manifest_json}\n");
    let tmp_manifest = write_unique_exclusive_tmp(
        &olean_dir,
        spec.manifest_filename,
        manifest_payload.as_bytes(),
    )?;
    fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_manifest);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed renaming base olean manifest into place: {e}"),
        )
    })?;
    Ok((verified_map, true))
}

// ============================================================================
// GPU-HW-49B: Pure Safe Rust SHA-256 + Pinned Lean Binary & Anchor Verification
// ============================================================================


/// Ensures a persistent external cache directory exists (allowing concurrent `AlreadyExists`
/// races strictly for external cache roots; the caller MUST immediately verify ownership,
/// non-symlink type, and `0o700` permissions via `verify_private_cache_dir`).
/// NEVER use this for private build/consumer sandboxes!
pub fn ensure_existing_cache_dir(dir: &Path) -> Result<(), PccElfError> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    match builder.create(dir) {
        Ok(()) => {
            set_mode_checked(dir, 0o700)?;
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
        Err(e) => Err(PccElfError::new(
            "E_PCC_CACHE_IO",
            format!("failed creating private 0700 cache dir {}: {e}", dir.display()),
        )),
    }
}

/// Verifies `path` is a real directory (NEVER a symlink), owned by `expected_uid`,
/// with `mode & 0o077 == 0` (`0700` or stricter).
pub fn verify_private_cache_dir(path: &Path, expected_uid: u32) -> Result<(), PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_CACHE_IO",
            format!("failed inspecting cache directory {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_SYMLINK_FORBIDDEN",
            format!(
                "refusing symlinked PCC `.olean` cache directory: {}",
                path.display()
            ),
        ));
    }
    if !meta.is_dir() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_INSECURE_PERMS",
            format!(
                "PCC `.olean` cache path is not a regular directory: {}",
                path.display()
            ),
        ));
    }
    #[cfg(unix)]
    {
        if meta.uid() != expected_uid {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "PCC `.olean` cache directory {} owned by uid {} (expected current uid {expected_uid})",
                    path.display(),
                    meta.uid()
                ),
            ));
        }
        let mode = meta.mode() & 0o7777;
        if (mode & 0o077) != 0 {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "PCC `.olean` cache directory {} has insecure mode {:04o} (must satisfy mode & 0o077 == 0, e.g. 0700)",
                    path.display(),
                    mode
                ),
            ));
        }
    }
    Ok(())
}

/// Resolves the private `0700` user-owned `.olean` cache root (NEVER `/tmp`!).
///
/// Priority:
/// 1. `$NOBLE_PCC_CACHE_DIR` (if set and non-empty; verified `0700`, `uid == euid`, not symlink!)
/// 2. `$XDG_CACHE_HOME/noble-pcc-olean`
/// 3. `$HOME/.cache/noble-pcc-olean`
pub fn resolve_private_olean_cache_root() -> Result<PathBuf, PccElfError> {
    let uid = current_effective_uid()?;
    let root = if let Some(explicit) = std::env::var_os("NOBLE_PCC_CACHE_DIR")
        .filter(|v| !v.is_empty())
    {
        PathBuf::from(explicit)
    } else if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(xdg).join("noble-pcc-olean")
    } else if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(home).join(".cache").join("noble-pcc-olean")
    } else {
        return Err(PccElfError::new(
            "E_PCC_CACHE_IO",
            "cannot resolve private 0700 .olean cache dir: set NOBLE_PCC_CACHE_DIR, XDG_CACHE_HOME, or HOME (shared /tmp cache is forbidden)",
        ));
    };

    match fs::symlink_metadata(&root) {
        Ok(_) => {
            // Existing directory: NEVER silently chmod; fail closed on symlink or bad perms!
            verify_private_cache_dir(&root, uid)?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if let Some(parent) = root.parent() {
                if !parent.as_os_str().is_empty() && !parent.exists() {
                    fs::create_dir_all(parent).map_err(|ce| {
                        PccElfError::new(
                            "E_PCC_CACHE_IO",
                            format!(
                                "failed creating parent dir {} for private .olean cache: {ce}",
                                parent.display()
                            ),
                        )
                    })?;
                }
            }
            ensure_existing_cache_dir(&root)?;
            verify_private_cache_dir(&root, uid)?;
        }
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed inspecting cache root {}: {e}", root.display()),
            ));
        }
    }

    Ok(root)
}

