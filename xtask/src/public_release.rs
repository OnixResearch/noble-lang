#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::util::repo_root;

/// Required root governance & release documents for public-release admission.
pub const REQUIRED_GOVERNANCE_FILES: &[&str] = &[
    "LICENSE",
    "NOTICE",
    "SECURITY.md",
    "CONTRIBUTING.md",
    "CHANGELOG.md",
];

/// Directories and files scanned for private infrastructure/username/IP leaks
/// by `cargo xtask check-public-release`.
pub const PUBLIC_LEAK_SCAN_ROOTS: &[&str] = &["README.md", "docs", "crates", "tools"];

/// Docs scanned by Gate 16 (`check-docs-sync`) for private infrastructure leaks.
pub const DOCS_SYNC_LEAK_PATHS: &[&str] = &[
    "README.md",
    "docs/SCOPE_CARD.md",
    "docs/QUICKSTART.md",
];

/// Docs synchronized against live Verus / Lean / TCB-ceiling counts in Gate 16.
pub const DOCS_SYNC_METRIC_PATHS: &[&str] = &["README.md", "docs/SCOPE_CARD.md"];

/// Private host and username substrings forbidden across all public repo trees
/// (`README.md`, `docs/`, `crates/`, `tools/`). Constructed via `concat!` so the
/// scanner source itself contains zero contiguous tokens.
pub const PRIVATE_HOST_USER_PATTERNS: &[(&str, &str)] = &[
    ("private-username", concat!("brit", "tonr")),
    ("private-host-a3", concat!("asp", "en3")),
    ("private-host-a1", concat!("asp", "en1")),
    ("private-host-spark", concat!("spa", "rk-")),
    ("private-host-desktop", concat!("brit", "ton-desktop")),
];

/// Private host, username, and LAN-IP substrings forbidden in public docs and tools
/// (`README.md`, `docs/`, `tools/`, and Gate 16).
pub const PRIVATE_LEAK_PATTERNS: &[(&str, &str)] = &[
    ("private-username", concat!("brit", "tonr")),
    ("private-host-a3", concat!("asp", "en3")),
    ("private-host-a1", concat!("asp", "en1")),
    ("private-host-spark", concat!("spa", "rk-")),
    ("private-host-desktop", concat!("brit", "ton-desktop")),
    ("private-lan-ip", concat!("172.", "16.2.")),
];

/// Live ground-truth metrics verified by Gate 16 (`check-docs-sync`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveDocsMetrics {
    pub verus_obligations: usize,
    pub verus_spec_fns: usize,
    pub verus_consts: usize,
    pub lean_file_count: usize,
    pub pcc_prod_loc_ceiling: usize,
}

/// Summary produced by `check_public_release_files`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicReleaseReport {
    pub governance_files_checked: usize,
    pub cargo_license: String,
    pub leak_scan_files_checked: usize,
}

/// Format a non-negative integer with US thousands commas (`16396` -> `"16,396"`).
pub fn format_with_commas(n: usize) -> String {
    let raw = n.to_string();
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len() + raw.len() / 3);
    for (idx, &b) in bytes.iter().enumerate() {
        let remaining = bytes.len() - idx;
        if idx > 0 && remaining % 3 == 0 {
            out.push(',');
        }
        out.push(b as char);
    }
    out
}

fn contains_token_with_non_digit_bounds(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(needle) {
        let start = from + rel;
        let end = start + needle.len();
        let prev_ok = start == 0 || !bytes[start - 1].is_ascii_digit();
        let next_ok = end == bytes.len() || !bytes[end].is_ascii_digit();
        if prev_ok && next_ok {
            return true;
        }
        from = start + 1;
    }
    false
}

/// Check whether `line` contains `n` as either plain digits (`16396`) or
/// comma-formatted digits (`16,396`) bounded by non-digit characters.
pub fn line_contains_number(line: &str, n: usize) -> bool {
    let plain = n.to_string();
    if contains_token_with_non_digit_bounds(line, &plain) {
        return true;
    }
    let formatted = format_with_commas(n);
    formatted != plain && contains_token_with_non_digit_bounds(line, &formatted)
}

fn scan_patterns_text(
    rel_path: &str,
    text: &str,
    patterns: &[(&str, &str)],
) -> Vec<String> {
    let mut hits = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        let lower = line.to_ascii_lowercase();
        for &(label, pat) in patterns {
            if lower.contains(pat) {
                hits.push(format!(
                    "E_PRIVATE_LEAK: {rel_path}:{}: forbidden {label} token detected",
                    idx + 1
                ));
            }
        }
    }
    hits
}

/// Scan UTF-8 text for forbidden private hostnames, usernames, or LAN IP prefixes.
pub fn scan_private_leaks_text(rel_path: &str, text: &str) -> Vec<String> {
    scan_patterns_text(rel_path, text, PRIVATE_LEAK_PATTERNS)
}

/// Scan UTF-8 crate source text for forbidden private hostnames or usernames
/// (permits RFC 1918 PVH/QEMU guest-subnet test fixtures under `crates/`).
pub fn scan_private_host_user_text(rel_path: &str, text: &str) -> Vec<String> {
    scan_patterns_text(rel_path, text, PRIVATE_HOST_USER_PATTERNS)
}

/// Collect live ground-truth Verus and Lean counts from `root`.
pub fn collect_live_docs_metrics(
    root: &Path,
    pcc_prod_loc_ceiling: usize,
) -> Result<LiveDocsMetrics, String> {
    let pins_path = root.join("scripts/verus-reviewed-properties.json");
    let raw = fs::read_to_string(&pins_path)
        .map_err(|e| format!("failed to read {}: {e}", pins_path.display()))?;
    let val: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid JSON in {}: {e}", pins_path.display()))?;

    let verus_obligations = val
        .get("functions")
        .and_then(Value::as_object)
        .map(serde_json::Map::len)
        .ok_or_else(|| "scripts/verus-reviewed-properties.json missing `functions` object".to_string())?;
    let verus_spec_fns = val
        .get("spec_fns")
        .and_then(Value::as_object)
        .map(serde_json::Map::len)
        .ok_or_else(|| "scripts/verus-reviewed-properties.json missing `spec_fns` object".to_string())?;
    let verus_consts = val
        .get("consts")
        .and_then(Value::as_object)
        .map(serde_json::Map::len)
        .ok_or_else(|| "scripts/verus-reviewed-properties.json missing `consts` object".to_string())?;

    if verus_obligations == 0 || verus_spec_fns == 0 || verus_consts == 0 {
        return Err(format!(
            "scripts/verus-reviewed-properties.json has zero count (functions={verus_obligations}, spec_fns={verus_spec_fns}, consts={verus_consts})"
        ));
    }

    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let mut lean_files = Vec::new();
    crate::util::walk_files(&proofs_dir, &mut lean_files)?;
    let lean_file_count = lean_files
        .iter()
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
        .count();
    if lean_file_count == 0 {
        return Err(format!(
            "found zero .lean files under {}",
            proofs_dir.display()
        ));
    }

    Ok(LiveDocsMetrics {
        verus_obligations,
        verus_spec_fns,
        verus_consts,
        lean_file_count,
        pcc_prod_loc_ceiling,
    })
}

/// Verify a single canonical doc (`README.md` or `docs/SCOPE_CARD.md`) matches
/// live Verus counts, `.lean` file count, and `noble-pcc` prod LOC ceiling.
pub fn check_doc_sync_text(
    rel_path: &str,
    text: &str,
    metrics: &LiveDocsMetrics,
) -> Vec<String> {
    let mut errs = Vec::new();

    let obl_plain = format!("{}/{}", metrics.verus_obligations, metrics.verus_obligations);
    let obl_comma = format!(
        "{}/{}",
        format_with_commas(metrics.verus_obligations),
        format_with_commas(metrics.verus_obligations)
    );
    let has_obligations = text.lines().any(|line| {
        contains_token_with_non_digit_bounds(line, &obl_plain)
            || (obl_comma != obl_plain && contains_token_with_non_digit_bounds(line, &obl_comma))
    });
    if !has_obligations {
        errs.push(format!(
            "E_DOCS_SYNC_DRIFT: {rel_path}: missing live Verus obligation ratio `{obl_plain}`"
        ));
    }

    let has_spec_fns = text.lines().any(|line| {
        line.to_ascii_lowercase().contains("spec_fns")
            && line_contains_number(line, metrics.verus_spec_fns)
    });
    if !has_spec_fns {
        errs.push(format!(
            "E_DOCS_SYNC_DRIFT: {rel_path}: missing live Verus `spec_fns` count `{}`",
            metrics.verus_spec_fns
        ));
    }

    let has_consts = text.lines().any(|line| {
        let lower = line.to_ascii_lowercase();
        (lower.contains("const") && (lower.contains("spec_fns") || lower.contains("pub const")))
            && line_contains_number(line, metrics.verus_consts)
    });
    if !has_consts {
        errs.push(format!(
            "E_DOCS_SYNC_DRIFT: {rel_path}: missing live Verus `consts` count `{}`",
            metrics.verus_consts
        ));
    }

    let has_lean_count = text.lines().any(|line| {
        line.to_ascii_lowercase().contains(".lean")
            && line_contains_number(line, metrics.lean_file_count)
    });
    if !has_lean_count {
        errs.push(format!(
            "E_DOCS_SYNC_DRIFT: {rel_path}: missing live `.lean` file count `{}`",
            metrics.lean_file_count
        ));
    }

    let has_pcc_ceiling = text.lines().any(|line| {
        let lower = line.to_ascii_lowercase();
        (lower.contains("noble-pcc") || lower.contains("ceiling"))
            && line_contains_number(line, metrics.pcc_prod_loc_ceiling)
    });
    if !has_pcc_ceiling {
        errs.push(format!(
            "E_DOCS_SYNC_DRIFT: {rel_path}: missing live `noble-pcc` prod LOC ceiling `{}`",
            format_with_commas(metrics.pcc_prod_loc_ceiling)
        ));
    }

    errs
}

/// Gate 16 implementation: verifies docs metric synchronization and zero
/// private host/username/IP leaks in `README.md`, `docs/SCOPE_CARD.md`, and `docs/QUICKSTART.md`.
pub fn check_docs_sync_at(
    root: &Path,
    pcc_prod_loc_ceiling: usize,
) -> Result<(LiveDocsMetrics, usize), Vec<String>> {
    let metrics = collect_live_docs_metrics(root, pcc_prod_loc_ceiling).map_err(|e| vec![e])?;
    let mut errors = Vec::new();
    let mut checked_docs = 0usize;

    let mut texts: BTreeMap<&str, String> = BTreeMap::new();
    for &rel in DOCS_SYNC_LEAK_PATHS {
        let path = root.join(rel);
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) => {
                errors.push(format!("E_DOCS_SYNC_MISSING: {rel}: unreadable ({e})"));
                continue;
            }
        };
        if meta.file_type().is_symlink() || !meta.is_file() {
            errors.push(format!(
                "E_DOCS_SYNC_MISSING: {rel}: must be a regular non-symlink file"
            ));
            continue;
        }
        match fs::read_to_string(&path) {
            Ok(content) => {
                checked_docs += 1;
                errors.extend(scan_private_leaks_text(rel, &content));
                texts.insert(rel, content);
            }
            Err(e) => {
                errors.push(format!("E_DOCS_SYNC_MISSING: {rel}: failed reading UTF-8 ({e})"));
            }
        }
    }

    for &rel in DOCS_SYNC_METRIC_PATHS {
        if let Some(content) = texts.get(rel) {
            errors.extend(check_doc_sync_text(rel, content, &metrics));
        }
    }

    if errors.is_empty() {
        Ok((metrics, checked_docs))
    } else {
        Err(errors)
    }
}

fn rel_str(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

fn collect_public_scan_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let meta = fs::symlink_metadata(dir)
        .map_err(|e| format!("required scan path {} unreadable: {e}", dir.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "symlink encountered under public-release scan path: {}",
            dir.display()
        ));
    }
    if meta.is_file() {
        out.push(dir.to_path_buf());
        return Ok(());
    }
    if !meta.is_dir() {
        return Err(format!(
            "scan path {} is neither file nor directory",
            dir.display()
        ));
    }

    let mut entries = Vec::new();
    for entry in fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?
    {
        let entry =
            entry.map_err(|e| format!("read_dir {} entry failed: {e}", dir.display()))?;
        entries.push(entry.path());
    }
    entries.sort();

    for path in entries {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(name, "target" | ".git" | "node_modules") {
            continue;
        }
        let emeta = fs::symlink_metadata(&path)
            .map_err(|e| format!("symlink_metadata {} failed: {e}", path.display()))?;
        if emeta.file_type().is_symlink() {
            return Err(format!(
                "symlink encountered under public-release scan path: {}",
                path.display()
            ));
        }
        if emeta.is_dir() {
            collect_public_scan_files(&path, out)?;
        } else if emeta.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

/// Extract the first non-empty `license = "..."` value from `Cargo.toml`.
pub fn parse_cargo_toml_license(cargo_toml: &str) -> Option<String> {
    for raw_line in cargo_toml.lines() {
        let line = raw_line.split('#').next().unwrap_or(raw_line).trim();
        let Some(rest) = line.strip_prefix("license") else {
            continue;
        };
        let rest = rest.trim_start();
        let Some(after_eq) = rest.strip_prefix('=') else {
            continue;
        };
        let val = after_eq.trim();
        if let Some(inner) = val.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            let trimmed = inner.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }
    None
}

/// Verify public-release governance files, `Cargo.toml` license field, and
/// zero private host/username/LAN-IP strings across `README.md`, `docs/`, `crates/`, `tools/`.
pub fn check_public_release_files(root: &Path) -> Result<PublicReleaseReport, Vec<String>> {
    let mut errors = Vec::new();
    let mut governance_checked = 0usize;

    for &rel in REQUIRED_GOVERNANCE_FILES {
        let path = root.join(rel);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    errors.push(format!(
                        "E_PUBLIC_RELEASE_GOVERNANCE: {rel}: must be a regular non-symlink file"
                    ));
                    continue;
                }
                match fs::read_to_string(&path) {
                    Ok(content) => {
                        if content.trim().is_empty() {
                            errors.push(format!(
                                "E_PUBLIC_RELEASE_GOVERNANCE: {rel}: required governance file is empty"
                            ));
                        } else {
                            governance_checked += 1;
                            errors.extend(scan_private_leaks_text(rel, &content));
                        }
                    }
                    Err(e) => {
                        errors.push(format!(
                            "E_PUBLIC_RELEASE_GOVERNANCE: {rel}: unreadable UTF-8 ({e})"
                        ));
                    }
                }
            }
            Err(_) => {
                errors.push(format!(
                    "E_PUBLIC_RELEASE_GOVERNANCE: missing required root file `{rel}`"
                ));
            }
        }
    }

    let cargo_path = root.join("Cargo.toml");
    let cargo_license = match fs::read_to_string(&cargo_path) {
        Ok(src) => match parse_cargo_toml_license(&src) {
            Some(lic) => lic,
            None => {
                errors.push(
                    "E_PUBLIC_RELEASE_LICENSE: Cargo.toml missing non-empty `license = \"...\"` field"
                        .to_string(),
                );
                String::new()
            }
        },
        Err(e) => {
            errors.push(format!(
                "E_PUBLIC_RELEASE_LICENSE: failed to read Cargo.toml ({e})"
            ));
            String::new()
        }
    };

    let mut scan_files = Vec::new();
    for &scan_root in PUBLIC_LEAK_SCAN_ROOTS {
        let path = root.join(scan_root);
        if let Err(e) = collect_public_scan_files(&path, &mut scan_files) {
            errors.push(format!("E_PUBLIC_RELEASE_SCAN: {e}"));
        }
    }
    scan_files.sort();
    scan_files.dedup();

    let mut leak_scan_files_checked = 0usize;
    for path in &scan_files {
        let bytes = match fs::read(path) {
            Ok(b) => b,
            Err(e) => {
                errors.push(format!(
                    "E_PUBLIC_RELEASE_SCAN: failed reading {}: {e}",
                    rel_str(root, path)
                ));
                continue;
            }
        };
        if bytes.contains(&0) {
            // Skip binary fixtures (e.g., .npkg, .so, .png, .wasm).
            continue;
        }
        let Ok(text) = std::str::from_utf8(&bytes) else {
            continue;
        };
        leak_scan_files_checked += 1;
        let rel = rel_str(root, path);
        if rel.starts_with("crates/") {
            errors.extend(scan_private_host_user_text(&rel, text));
        } else {
            errors.extend(scan_private_leaks_text(&rel, text));
        }
    }

    if errors.is_empty() {
        Ok(PublicReleaseReport {
            governance_files_checked: governance_checked,
            cargo_license,
            leak_scan_files_checked,
        })
    } else {
        Err(errors)
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    if let Some(first) = args.first() {
        if first == "-h" || first == "--help" {
            println!(
                "\
Usage: cargo xtask check-public-release

Verifies public-release readiness fail-closed:
  1. Required root governance files (LICENSE, NOTICE, SECURITY.md, CONTRIBUTING.md, CHANGELOG.md) exist and are non-empty.
  2. Root Cargo.toml declares a non-empty `license = \"...\"` field.
  3. Zero private host/username/LAN-IP leaks across README.md, docs/, crates/, and tools/.
  4. All 17/17 static TCB hygiene, admission-binding & docs-sync gates (`cargo xtask check-tcb-hygiene`)."
            );
            return Ok(());
        }
        return Err(format!(
            "unknown argument `{first}` for check-public-release"
        ));
    }

    let root = repo_root()?;
    let report = match check_public_release_files(&root) {
        Ok(r) => r,
        Err(errs) => {
            for e in &errs {
                eprintln!("[PUBLIC-RELEASE FAIL] {e}");
            }
            return Err(format!(
                "check-public-release failed with {} violation(s)",
                errs.len()
            ));
        }
    };

    println!(
        "[PUBLIC-RELEASE PASS] Governance files clean ({}/{} present & non-empty)",
        report.governance_files_checked,
        REQUIRED_GOVERNANCE_FILES.len()
    );
    println!(
        "[PUBLIC-RELEASE PASS] Cargo.toml license declared (`{}`)",
        report.cargo_license
    );
    println!(
        "[PUBLIC-RELEASE PASS] Zero private host/username/LAN-IP leaks across {} text files in README.md, docs/, crates/, tools/",
        report.leak_scan_files_checked
    );

    crate::hygiene::run_check_tcb_hygiene(&[])?;
    println!("PUBLIC_RELEASE_GATE_PASSED");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::TempDirGuard;

    fn write_file(path: &Path, content: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(path, content).expect("write fixture file");
    }

    fn seed_valid_public_release_tree(root: &Path) {
        for &gov in REQUIRED_GOVERNANCE_FILES {
            write_file(&root.join(gov), &format!("# {gov}\nValid governance text.\n"));
        }
        write_file(
            &root.join("Cargo.toml"),
            "[workspace]\nmembers = []\n\n[workspace.package]\nlicense = \"Apache-2.0\"\n",
        );
        write_file(
            &root.join("README.md"),
            "Verus: `2,366` verified, `699/699` obligations, `654` `spec_fns`, `394` `pub const`s.\n\
             Lean: `238` `.lean` files.\n\
             TCB: `noble-pcc` `16,394 <= 16,396` prod LOC.\n",
        );
        write_file(
            &root.join("docs/SCOPE_CARD.md"),
            "Verus: `699/699` named obligations, `654` `spec_fns`, `394` `pub const`s.\n\
             Lean 4.35 (`238` `.lean` files).\n\
             `noble-pcc` `16,394` (ratchet ceiling `16,396`).\n",
        );
        write_file(
            &root.join("docs/QUICKSTART.md"),
            "# Quickstart\nClean public quickstart.\n",
        );
        write_file(&root.join("crates/demo/src/lib.rs"), "pub fn ok() -> u32 { 1 }\n");
        write_file(&root.join("tools/demo/README.md"), "# Demo Tool\nClean docs.\n");
    }

    #[test]
    fn public_release_check_passes_on_clean_synthetic_tree() {
        let tmp = TempDirGuard::new("xtask-pub-release-pass").expect("temp dir");
        seed_valid_public_release_tree(tmp.path());

        let report = check_public_release_files(tmp.path()).expect("clean tree must pass");
        assert_eq!(report.governance_files_checked, REQUIRED_GOVERNANCE_FILES.len());
        assert_eq!(report.cargo_license, "Apache-2.0");
        assert!(report.leak_scan_files_checked >= 5);
    }

    #[test]
    fn public_release_check_fails_on_missing_or_empty_governance_and_missing_license() {
        let tmp = TempDirGuard::new("xtask-pub-release-gov-fail").expect("temp dir");
        seed_valid_public_release_tree(tmp.path());

        fs::remove_file(tmp.path().join("SECURITY.md")).expect("remove SECURITY.md");
        write_file(&tmp.path().join("NOTICE"), "   \n\t\n");
        write_file(
            &tmp.path().join("Cargo.toml"),
            "[workspace]\nmembers = []\n# license = \"Apache-2.0\"\n",
        );

        let errs = check_public_release_files(tmp.path()).expect_err("must fail closed");
        assert!(
            errs.iter().any(|e| e.contains("SECURITY.md")),
            "expected missing SECURITY.md error, got {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("NOTICE") && e.contains("empty")),
            "expected empty NOTICE error, got {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("E_PUBLIC_RELEASE_LICENSE")),
            "expected missing Cargo.toml license error, got {errs:?}"
        );
    }

    #[test]
    fn public_release_check_catches_all_private_leak_patterns_across_trees() {
        for &(label, pat) in PRIVATE_LEAK_PATTERNS {
            let tmp = TempDirGuard::new("xtask-pub-release-leak").expect("temp dir");
            seed_valid_public_release_tree(tmp.path());

            let upper = pat.to_ascii_uppercase();
            write_file(
                &tmp.path().join("tools/demo/README.md"),
                &format!("Accidental host reference: {upper}/workspace\n"),
            );

            let errs = check_public_release_files(tmp.path())
                .expect_err("private leak must fail closed");
            assert!(
                errs.iter()
                    .any(|e| e.contains("E_PRIVATE_LEAK") && e.contains(label)),
                "expected E_PRIVATE_LEAK for {label}, got {errs:?}"
            );
        }

        // `crates/` must catch all private host/username leaks while permitting
        // RFC 1918 PVH guest-subnet test fixtures.
        let tmp = TempDirGuard::new("xtask-pub-release-crates-leak").expect("temp dir");
        seed_valid_public_release_tree(tmp.path());
        write_file(
            &tmp.path().join("crates/demo/src/lib.rs"),
            &format!("pub const GUEST: &str = \"{}54\";\n", concat!("172.", "16.2.")),
        );
        assert!(check_public_release_files(tmp.path()).is_ok());

        for &(label, pat) in PRIVATE_HOST_USER_PATTERNS {
            write_file(
                &tmp.path().join("crates/demo/src/lib.rs"),
                &format!("pub const LEAK: &str = \"{pat}\";\n"),
            );
            let errs = check_public_release_files(tmp.path())
                .expect_err("host/username leak in crates/ must fail closed");
            assert!(
                errs.iter()
                    .any(|e| e.contains("E_PRIVATE_LEAK") && e.contains(label)),
                "expected E_PRIVATE_LEAK for {label} in crates/, got {errs:?}"
            );
        }
    }

    #[test]
    fn docs_sync_detects_verus_lean_ceiling_drift_and_private_leaks() {
        let metrics = LiveDocsMetrics {
            verus_obligations: 699,
            verus_spec_fns: 654,
            verus_consts: 394,
            lean_file_count: 238,
            pcc_prod_loc_ceiling: 16_396,
        };

        let clean = "\
Verus: `699/699` obligations, `654` `spec_fns`, `394` `pub const`s.
Lean: `238` `.lean` files.
Ratchet: `noble-pcc` `16,394 <= 16,396` prod LOC.
";
        assert!(check_doc_sync_text("README.md", clean, &metrics).is_empty());

        let drifted = "\
Verus: `694/694` obligations, `649` `spec_fns`, `391` `pub const`s.
Lean: `237` `.lean` files.
Ratchet: `noble-pcc` `16,394 <= 16,500` prod LOC.
";
        let errs = check_doc_sync_text("README.md", drifted, &metrics);
        assert_eq!(errs.len(), 5, "all 5 drifted metrics must report: {errs:?}");

        let leaked = format!("Host: {}\n", concat!("asp", "en3"));
        let leak_errs = scan_private_leaks_text("docs/QUICKSTART.md", &leaked);
        assert_eq!(leak_errs.len(), 1);
        assert!(leak_errs[0].contains("E_PRIVATE_LEAK"));
    }

    #[test]
    fn format_with_commas_formats_correctly() {
        assert_eq!(format_with_commas(0), "0");
        assert_eq!(format_with_commas(999), "999");
        assert_eq!(format_with_commas(1_000), "1,000");
        assert_eq!(format_with_commas(16_396), "16,396");
        assert_eq!(format_with_commas(1_234_567), "1,234,567");
    }
}
