#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::util::{find_in_path, repo_root, run_capture, sha256_hex};

const FORBIDDEN_PATHS: [&str; 3] = ["/home/", "/Users/", "/tmp/"];

#[derive(Debug, Clone)]
pub struct VaultRecord {
    pub path: PathBuf,
    pub basename: String,
    pub stem: String,
    pub raw: Vec<u8>,
    pub sha256_16: String,
    pub idem_key: String,
    pub status: String,
    pub doc_id: String,
    pub seq: String,
}

fn usage() -> &'static str {
    "\
Usage:
  cargo xtask sync-mneme-vault [OPTIONS]

Options:
  --workspace <dir>      Target Mneme workspace root
                         (default: ${MNEME_WORKSPACE:-$HOME/.local/share/mneme})
  --scope <scope>        Mneme scope (default: project:noble)
  --project <name>       Shorthand for --scope project:<name>
  --actor <actor>        Mneme actor label (default: noble-vault-sync)
  --vault-dir <dir>      Source AsciiDoc vault directory
                         (default: <repo_root>/docs/vault)
  --mneme-bin <path>     Explicit path to `mneme` binary (default: auto-detect)
  --dry-run              Run `mneme document import --dry-run` with 0 vault writes
  --check-hygiene-only   Run built-in hygiene checks only without invoking `mneme`
  -h, --help             Show this help text
"
}

fn is_valid_asciidoc_title(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("= ") else {
        return false;
    };
    matches!(rest.chars().next(), Some(ch) if !ch.is_whitespace())
}

fn is_noble_scope_header(line: &str) -> bool {
    let Some(rest) = line.strip_prefix(":scope:") else {
        return false;
    };
    let trimmed_start = rest.trim_start_matches([' ', '\t']);
    if trimmed_start.len() == rest.len() {
        return false;
    }
    let Some(after_noble) = trimmed_start.strip_prefix("noble") else {
        return false;
    };
    after_noble.chars().all(|c| c == ' ' || c == '\t')
}

/// Validate AsciiDoc content against Noble's Mneme vault hygiene invariants.
pub fn check_hygiene_text(text: &str) -> Vec<String> {
    let mut errors = Vec::new();
    let lines: Vec<&str> = text.lines().collect();

    let first_non_empty = lines.iter().position(|line| !line.trim().is_empty());
    match first_non_empty {
        None => {
            errors.push("file is empty".to_string());
        }
        Some(idx) => {
            if !is_valid_asciidoc_title(lines[idx]) {
                errors.push(format!(
                    "line {}: missing valid AsciiDoc title ('= <Title>')",
                    idx + 1
                ));
            }
            let mut has_scope_header = false;
            for line in &lines[idx + 1..] {
                if line.trim().is_empty() {
                    break;
                }
                if line.starts_with("//") {
                    continue;
                }
                if is_noble_scope_header(line) {
                    has_scope_header = true;
                    break;
                }
            }
            if !has_scope_header {
                errors.push(
                    "missing ':scope: noble' attribute in AsciiDoc document header".to_string(),
                );
            }
        }
    }

    for (idx, line) in lines.iter().enumerate() {
        for forbidden in FORBIDDEN_PATHS {
            if line.contains(forbidden) {
                errors.push(format!(
                    "line {}: forbidden host-local path '{}'",
                    idx + 1,
                    forbidden
                ));
            }
        }
    }

    errors
}

fn check_hygiene_file(path: &Path) -> Result<(Vec<String>, Vec<u8>), String> {
    let raw = fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    match std::str::from_utf8(&raw) {
        Ok(text) => Ok((check_hygiene_text(text), raw)),
        Err(exc) => Ok((vec![format!("not valid UTF-8: {exc}")], raw)),
    }
}

fn collect_adoc_files(vault_dir: &Path) -> Result<Vec<PathBuf>, String> {
    if !vault_dir.is_dir() {
        return Err(format!("Vault directory not found: {}", vault_dir.display()));
    }
    let mut files = Vec::new();
    let entries = fs::read_dir(vault_dir)
        .map_err(|e| format!("failed to read vault directory {}: {e}", vault_dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|e| format!("failed to inspect entry in {}: {e}", vault_dir.display()))?;
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("adoc") {
            files.push(path);
        }
    }
    files.sort();
    if files.is_empty() {
        return Err(format!(
            "no *.adoc files found in vault directory: {}",
            vault_dir.display()
        ));
    }
    Ok(files)
}

/// Audit all `*.adoc` files in `vault_dir` and return their content-addressed records.
pub fn check_vault_dir(vault_dir: &Path) -> Result<Vec<VaultRecord>, String> {
    let adoc_files = collect_adoc_files(vault_dir)?;
    let mut records = Vec::with_capacity(adoc_files.len());
    let mut hygiene_failures: Vec<(String, Vec<String>)> = Vec::new();

    for fpath in adoc_files {
        let basename = fpath
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("non-UTF-8 vault filename: {}", fpath.display()))?
            .to_string();
        let stem = fpath
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("non-UTF-8 vault file stem: {}", fpath.display()))?
            .to_string();
        let (errs, raw) = check_hygiene_file(&fpath)?;
        let digest_full = sha256_hex(&raw);
        let digest16 = digest_full[..16].to_string();
        let idem_key = format!("noble-vault:{stem}:{digest16}");
        let status = if errs.is_empty() {
            "hygiene-ok".to_string()
        } else {
            hygiene_failures.push((basename.clone(), errs));
            "hygiene-fail".to_string()
        };
        records.push(VaultRecord {
            path: fpath,
            basename,
            stem,
            raw,
            sha256_16: digest16,
            idem_key,
            status,
            doc_id: "-".to_string(),
            seq: "-".to_string(),
        });
    }

    if !hygiene_failures.is_empty() {
        let mut msg = String::from(
            "HYGIENE GATE FAILED (fail-closed; zero Mneme imports executed):\n",
        );
        for (basename, errs) in hygiene_failures {
            for err in errs {
                msg.push_str(&format!("  - {basename}: {err}\n"));
            }
        }
        return Err(msg.trim_end().to_string());
    }

    Ok(records)
}

/// In-process Mneme vault hygiene check used by `check-tcb-hygiene` Gate 7.
pub fn check_hygiene_only(root: &Path) -> Result<(), String> {
    let vault_dir = root.join("docs").join("vault");
    let _records = check_vault_dir(&vault_dir)?;
    Ok(())
}

fn is_executable_file(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(path)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_mneme_bin(explicit: Option<&str>) -> Result<PathBuf, String> {
    if let Some(p) = explicit.filter(|s| !s.is_empty()) {
        let pb = PathBuf::from(p);
        if is_executable_file(&pb) {
            return Ok(pb);
        }
        return Err(format!(
            "mneme binary not found or not executable: {}",
            pb.display()
        ));
    }
    if let Ok(env_bin) = env::var("MNEME_BIN") {
        if !env_bin.is_empty() {
            let pb = PathBuf::from(env_bin);
            if is_executable_file(&pb) {
                return Ok(pb);
            }
            return Err(format!(
                "MNEME_BIN is set but not executable: {}",
                pb.display()
            ));
        }
    }
    if let Some(found) = find_in_path("mneme") {
        return Ok(found);
    }
    if let Ok(home) = env::var("HOME") {
        let nix_prof = PathBuf::from(home).join(".nix-profile/bin/mneme");
        if is_executable_file(&nix_prof) {
            return Ok(nix_prof);
        }
    }
    let sys_bin = PathBuf::from("/run/current-system/sw/bin/mneme");
    if is_executable_file(&sys_bin) {
        return Ok(sys_bin);
    }
    Err("mneme binary not found (install mneme or pass --mneme-bin <path>)".to_string())
}

fn mneme_status(mneme_bin: &Path, workspace: &Path) -> Result<Value, String> {
    let prog = mneme_bin.to_string_lossy().to_string();
    let ws = workspace.to_string_lossy().to_string();
    let out = run_capture(&prog, &["workspace", "status", &ws], None, &BTreeMap::new())?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!(
            "'mneme workspace status' failed (rc={}): {}",
            out.status
                .code()
                .map_or_else(|| "signal".to_string(), |c| c.to_string()),
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout)
        .map_err(|e| format!("invalid JSON from 'mneme workspace status': {e}"))
}

fn print_table(rows: &[VaultRecord]) {
    let headers = [
        "FILE",
        "SHA256(16)",
        "IDEMPOTENCY KEY",
        "STATUS",
        "DOC_ID",
        "SEQ",
    ];
    let table_rows: Vec<[&str; 6]> = rows
        .iter()
        .map(|r| {
            [
                r.basename.as_str(),
                r.sha256_16.as_str(),
                r.idem_key.as_str(),
                r.status.as_str(),
                r.doc_id.as_str(),
                r.seq.as_str(),
            ]
        })
        .collect();

    let mut widths = [0usize; 6];
    for (i, h) in headers.iter().enumerate() {
        widths[i] = h.len();
    }
    for row in &table_rows {
        for (i, cell) in row.iter().enumerate() {
            if cell.len() > widths[i] {
                widths[i] = cell.len();
            }
        }
    }

    let format_row = |cols: &[&str; 6]| -> String {
        cols.iter()
            .enumerate()
            .map(|(i, col)| format!("{:<width$}", col, width = widths[i]))
            .collect::<Vec<_>>()
            .join("  ")
    };

    println!("{}", format_row(&headers));
    let sep = widths
        .iter()
        .map(|w| "-".repeat(*w))
        .collect::<Vec<_>>()
        .join("  ");
    println!("{sep}");
    for row in &table_rows {
        println!("{}", format_row(row));
    }
}

struct DryRunRestoreGuard {
    active: bool,
    dir_existed_before: bool,
    file_existed_before: bool,
    working_noble_dir: PathBuf,
    staged_path: PathBuf,
    original_bytes: Option<Vec<u8>>,
}

impl Drop for DryRunRestoreGuard {
    fn drop(&mut self) {
        if !self.active {
            return;
        }
        let restore_res: std::io::Result<()> = if self.file_existed_before {
            if let Some(orig) = &self.original_bytes {
                fs::write(&self.staged_path, orig)
            } else {
                Ok(())
            }
        } else if self.staged_path.exists() {
            fs::remove_file(&self.staged_path)
        } else {
            Ok(())
        };
        if let Err(e) = restore_res {
            eprintln!(
                "warning: failed to restore dry-run staged file {}: {e}",
                self.staged_path.display()
            );
        }
        if !self.dir_existed_before && self.working_noble_dir.is_dir() {
            let _ = fs::remove_dir(&self.working_noble_dir);
        }
    }
}

fn json_display(val: Option<&Value>) -> String {
    match val {
        Some(Value::String(s)) => s.clone(),
        Some(Value::Number(n)) => n.to_string(),
        Some(Value::Bool(b)) => b.to_string(),
        Some(Value::Null) | None => "None".to_string(),
        Some(other) => other.to_string(),
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let root = repo_root()?;
    let default_ws = env::var("MNEME_WORKSPACE").unwrap_or_else(|_| {
        let home = env::var("HOME").unwrap_or_default();
        format!("{home}/.local/share/mneme")
    });
    let mut workspace = PathBuf::from(default_ws);
    let mut scope = "project:noble".to_string();
    let mut actor = "noble-vault-sync".to_string();
    let mut vault_dir = root.join("docs").join("vault");
    let mut mneme_bin_arg: Option<String> = None;
    let mut dry_run = false;
    let mut check_hygiene_only_flag = false;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "--workspace" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--workspace' requires a value".to_string())?;
                workspace = PathBuf::from(val);
                i += 2;
            }
            "--scope" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--scope' requires a value".to_string())?;
                scope = val.clone();
                i += 2;
            }
            "--project" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--project' requires a value".to_string())?;
                scope = if val.contains(':') {
                    val.clone()
                } else {
                    format!("project:{val}")
                };
                i += 2;
            }
            "--actor" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--actor' requires a value".to_string())?;
                actor = val.clone();
                i += 2;
            }
            "--vault-dir" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--vault-dir' requires a value".to_string())?;
                vault_dir = PathBuf::from(val);
                i += 2;
            }
            "--mneme-bin" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "Option '--mneme-bin' requires a value".to_string())?;
                mneme_bin_arg = Some(val.clone());
                i += 2;
            }
            "--dry-run" => {
                dry_run = true;
                i += 1;
            }
            "--check-hygiene-only" => {
                check_hygiene_only_flag = true;
                i += 1;
            }
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            other => {
                return Err(format!("Unknown option: {other} (use --help for usage)"));
            }
        }
    }

    if !vault_dir.is_dir() {
        return Err(format!("Vault directory not found: {}", vault_dir.display()));
    }
    let vault_dir = fs::canonicalize(&vault_dir)
        .map_err(|e| format!("failed to canonicalize {}: {e}", vault_dir.display()))?;

    // Phase 1: Built-in Hygiene Gate (fail closed before touching Mneme workspace)
    let mut records = check_vault_dir(&vault_dir)?;

    if check_hygiene_only_flag {
        print_table(&records);
        println!();
        println!(
            "Summary: checked={} hygiene_passed={} mode=check-hygiene-only",
            records.len(),
            records.len()
        );
        return Ok(());
    }

    let mneme_bin = resolve_mneme_bin(mneme_bin_arg.as_deref())?;
    if !workspace.is_dir() || !workspace.join("ledger.sqlite3").is_file() {
        return Err(format!(
            "Mneme workspace not initialized at: {} (run 'mneme workspace init <dir>')",
            workspace.display()
        ));
    }
    let workspace = fs::canonicalize(&workspace)
        .map_err(|e| format!("failed to canonicalize {}: {e}", workspace.display()))?;

    // Phase 2: Idempotent Mneme Import Loop
    let before_status = mneme_status(&mneme_bin, &workspace)?;
    let mut prev_seq = before_status
        .get("sequence")
        .and_then(Value::as_i64)
        .unwrap_or(0);
    let working_noble_dir = workspace.join("working").join("noble");

    let mut imported_count = 0usize;
    let mut replayed_count = 0usize;
    let mut validated_count = 0usize;

    let mneme_prog = mneme_bin.to_string_lossy().to_string();
    let ws_str = workspace.to_string_lossy().to_string();

    for rec in &mut records {
        let logical_path = format!("noble/{}", rec.basename);
        let staged_path = working_noble_dir.join(&rec.basename);

        let dir_existed_before = working_noble_dir.is_dir();
        let file_existed_before = staged_path.exists();
        let mut original_bytes: Option<Vec<u8>> = None;
        let mut wrote_staged = false;

        if dry_run {
            if file_existed_before {
                original_bytes = Some(
                    fs::read(&staged_path)
                        .map_err(|e| format!("failed to read {}: {e}", staged_path.display()))?,
                );
            }
            if !file_existed_before || original_bytes.as_deref() != Some(rec.raw.as_slice()) {
                fs::create_dir_all(&working_noble_dir).map_err(|e| {
                    format!("failed to create {}: {e}", working_noble_dir.display())
                })?;
                fs::write(&staged_path, &rec.raw)
                    .map_err(|e| format!("failed to stage {}: {e}", staged_path.display()))?;
                wrote_staged = true;
            }
        } else {
            fs::create_dir_all(&working_noble_dir)
                .map_err(|e| format!("failed to create {}: {e}", working_noble_dir.display()))?;
            let needs_write = if file_existed_before {
                fs::read(&staged_path).ok().as_deref() != Some(rec.raw.as_slice())
            } else {
                true
            };
            if needs_write {
                fs::write(&staged_path, &rec.raw)
                    .map_err(|e| format!("failed to stage {}: {e}", staged_path.display()))?;
            }
        }

        let _guard = DryRunRestoreGuard {
            active: dry_run && wrote_staged,
            dir_existed_before,
            file_existed_before,
            working_noble_dir: working_noble_dir.clone(),
            staged_path: staged_path.clone(),
            original_bytes,
        };

        let mut cmd_args: Vec<&str> = vec![
            "document",
            "import",
            "--scope",
            &scope,
            "--actor",
            &actor,
            "--idempotency-key",
            &rec.idem_key,
        ];
        if dry_run {
            cmd_args.push("--dry-run");
        }
        cmd_args.push(&ws_str);
        cmd_args.push(&logical_path);

        let out = run_capture(&mneme_prog, &cmd_args, None, &BTreeMap::new())?;
        drop(_guard);

        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let stdout = String::from_utf8_lossy(&out.stdout);
            let detail = if !stderr.trim().is_empty() {
                stderr.trim()
            } else {
                stdout.trim()
            };
            return Err(format!(
                "mneme document import failed for {} (rc={}): {detail}",
                rec.basename,
                out.status
                    .code()
                    .map_or_else(|| "signal".to_string(), |c| c.to_string()),
            ));
        }

        let stdout = String::from_utf8_lossy(&out.stdout);
        let res: Value = serde_json::from_str(&stdout).map_err(|e| {
            format!(
                "invalid JSON from mneme document import for {}: {e}",
                rec.basename
            )
        })?;

        if dry_run {
            let valid = res.get("valid").and_then(Value::as_bool) == Some(true);
            let diags = res
                .get("diagnostics")
                .and_then(Value::as_array)
                .map(|a| a.as_slice())
                .unwrap_or(&[]);
            if !valid || !diags.is_empty() {
                return Err(format!(
                    "mneme dry-run validation failed for {}: valid={} diagnostics={:?}",
                    rec.basename,
                    json_display(res.get("valid")),
                    diags
                ));
            }
            rec.status = "dry-run-ok".to_string();
            rec.doc_id = res
                .get("documentId")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or("-")
                .to_string();
            rec.seq = "-".to_string();
            validated_count += 1;
        } else {
            let seq = res.get("sequence").and_then(Value::as_i64).unwrap_or(0);
            if seq > prev_seq {
                rec.status = "imported".to_string();
                prev_seq = seq;
                imported_count += 1;
            } else {
                rec.status = "replayed".to_string();
                replayed_count += 1;
            }
            rec.doc_id = res
                .get("documentId")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or("-")
                .to_string();
            rec.seq = seq.to_string();
        }
    }

    let after_status = mneme_status(&mneme_bin, &workspace)?;
    if dry_run
        && (after_status.get("revision") != before_status.get("revision")
            || after_status.get("sequence") != before_status.get("sequence"))
    {
        return Err("dry-run unexpectedly mutated workspace revision or sequence".to_string());
    }

    print_table(&records);
    println!();
    let mode = if dry_run { "dry-run" } else { "import" };
    println!(
        "Summary: mode={mode} files_checked={} imported={imported_count} replayed={replayed_count} validated={validated_count}",
        records.len()
    );
    println!(
        "Workspace: scope={scope} actor={actor} revision={} sequence={} records={} blobs={}",
        json_display(after_status.get("revision")),
        json_display(after_status.get("sequence")),
        json_display(after_status.get("recordCount")),
        json_display(after_status.get("blobCount")),
    );

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::TempDirGuard;

    #[test]
    fn valid_vault_note_passes_hygiene() {
        let doc = "= Noble Test Note\n// Leading header comment\n:scope: noble\n\nBody text.\n";
        assert!(check_hygiene_text(doc).is_empty());
    }

    #[test]
    fn missing_title_and_empty_file_rejected() {
        let empty_errs = check_hygiene_text("   \n\n");
        assert!(empty_errs.iter().any(|e| e.contains("file is empty")));

        let bad_title = "Not a title\n:scope: noble\n\nBody.\n";
        let errs = check_hygiene_text(bad_title);
        assert!(errs.iter().any(|e| e.contains("missing valid AsciiDoc title")));
    }

    #[test]
    fn missing_scope_header_rejected() {
        let doc = "= Valid Title\n:author: noble\n\n:scope: noble\n";
        let errs = check_hygiene_text(doc);
        assert!(errs.iter().any(|e| e.contains("missing ':scope: noble'")));
    }

    #[test]
    fn forbidden_host_local_paths_rejected() {
        for forbidden in ["/home/", "/Users/", "/tmp/"] {
            let doc = format!(
                "= Valid Title\n:scope: noble\n\nPath leak: {forbidden}secret/file.txt\n"
            );
            let errs = check_hygiene_text(&doc);
            assert!(
                errs.iter()
                    .any(|e| e.contains(&format!("forbidden host-local path '{forbidden}'"))),
                "expected error for {forbidden}, got {errs:?}"
            );
        }
    }

    #[test]
    fn check_vault_dir_fails_closed_on_dirty_note() {
        let tmp = TempDirGuard::new("xtask-mneme-test").expect("temp dir");
        fs::write(
            tmp.path().join("00-good.adoc"),
            "= Good Note\n:scope: noble\n\nClean content.\n",
        )
        .expect("write good");
        assert!(check_vault_dir(tmp.path()).is_ok());

        fs::write(
            tmp.path().join("01-bad.adoc"),
            "= Bad Note\n:scope: noble\n\nLeaked /home/alice/path\n",
        )
        .expect("write bad");
        let err = check_vault_dir(tmp.path()).expect_err("must reject host-local path");
        assert!(err.contains("01-bad.adoc"));
        assert!(err.contains("/home/"));
    }

    #[test]
    fn repo_docs_vault_passes_hygiene_only() {
        let root = repo_root().expect("repo root");
        check_hygiene_only(&root).expect("docs/vault hygiene must pass");
    }
}
