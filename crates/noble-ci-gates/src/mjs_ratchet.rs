#![forbid(unsafe_code)]
//! JavaScript stop-adding ratchet (`mjs-ratchet`).
//!
//! Counts tracked `*.mjs` files via `git ls-files '*.mjs'`, fails closed if the
//! count exceeds the downward ceiling, and verifies every tracked `.mjs` file
//! belongs to the audited website closure (`docs/website-js-closure.json`).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::cli_arg_val;

/// Default downward `.mjs` file ceiling (exact audited website JS closure: 29 files).
pub const DEFAULT_MJS_CEILING: usize = 29;
pub const WEBSITE_JS_CLOSURE_REL: &str = "docs/website-js-closure.json";
pub const WEBSITE_JS_CLOSURE_SCHEMA: &str = "noble-website-js-closure/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MjsRatchetReport {
    pub count: usize,
    pub ceiling: usize,
    pub headroom: usize,
    pub closure_size: Option<usize>,
}

/// Evaluate the `.mjs` stop-adding ratchet against an explicit list of paths.
pub fn check_mjs_count(paths: &[String], ceiling: usize) -> Result<MjsRatchetReport, String> {
    let count = paths.len();
    if count > ceiling {
        return Err(format!(
            "E_MJS_RATCHET_EXCEEDED: tracked .mjs file count is {count}, exceeding ceiling {ceiling} (+{}). Port new tooling to Rust instead of adding .mjs files.",
            count - ceiling
        ));
    }
    Ok(MjsRatchetReport {
        count,
        ceiling,
        headroom: ceiling - count,
        closure_size: None,
    })
}

/// Load the audited website `.mjs` allowlist from `docs/website-js-closure.json`.
pub fn load_website_closure_paths(closure_path: &Path) -> Result<BTreeSet<String>, String> {
    let raw = fs::read_to_string(closure_path).map_err(|e| {
        format!(
            "E_MJS_CLOSURE_MISSING: failed reading website JS closure {}: {e}",
            closure_path.display()
        )
    })?;
    let val: Value = serde_json::from_str(&raw).map_err(|e| {
        format!(
            "E_MJS_CLOSURE_PARSE: invalid JSON in {}: {e}",
            closure_path.display()
        )
    })?;
    let schema = val.get("schema").and_then(Value::as_str);
    if schema != Some(WEBSITE_JS_CLOSURE_SCHEMA) {
        return Err(format!(
            "E_MJS_CLOSURE_SCHEMA: expected `{WEBSITE_JS_CLOSURE_SCHEMA}`, got {schema:?}"
        ));
    }
    let files = val
        .get("files")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_MJS_CLOSURE_SCHEMA: missing `files` array".to_string())?;
    let mut allowed = BTreeSet::new();
    for (idx, item) in files.iter().enumerate() {
        let p = item
            .get("path")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| {
                format!("E_MJS_CLOSURE_SCHEMA: files[{idx}] missing non-empty `path`")
            })?;
        if !allowed.insert(p.to_string()) {
            return Err(format!(
                "E_MJS_CLOSURE_SCHEMA: duplicate path `{p}` in {}",
                closure_path.display()
            ));
        }
    }
    if let Some(declared_total) = val
        .get("summary")
        .and_then(|s| s.get("total_mjs_files"))
        .and_then(Value::as_u64)
    {
        if declared_total as usize != allowed.len() {
            return Err(format!(
                "E_MJS_CLOSURE_SCHEMA: summary.total_mjs_files ({declared_total}) != files.len() ({})",
                allowed.len()
            ));
        }
    }
    if allowed.is_empty() {
        return Err("E_MJS_CLOSURE_SCHEMA: website closure is empty".to_string());
    }
    Ok(allowed)
}

/// Evaluate both the `.mjs` downward ceiling and strict containment in the audited website closure.
pub fn check_mjs_against_closure(
    paths: &[String],
    allowed_closure: &BTreeSet<String>,
    ceiling: usize,
) -> Result<MjsRatchetReport, String> {
    let mut report = check_mjs_count(paths, ceiling)?;
    let forbidden: Vec<&str> = paths
        .iter()
        .map(String::as_str)
        .filter(|p| !allowed_closure.contains(*p))
        .collect();
    if !forbidden.is_empty() {
        return Err(format!(
            "E_MJS_OUTSIDE_WEBSITE_CLOSURE: {} tracked .mjs file(s) are outside {}: {}",
            forbidden.len(),
            WEBSITE_JS_CLOSURE_REL,
            forbidden.join(", ")
        ));
    }
    report.closure_size = Some(allowed_closure.len());
    Ok(report)
}

/// List git-tracked `*.mjs` files under `repo_root`, optionally excluding path prefixes.
pub fn list_tracked_mjs_files(
    repo_root: &Path,
    exclude_prefixes: &[String],
) -> Result<Vec<String>, String> {
    let out = Command::new("git")
        .current_dir(repo_root)
        .args(["ls-files", "*.mjs"])
        .output()
        .map_err(|e| format!("E_MJS_RATCHET_GIT: failed running `git ls-files`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "E_MJS_RATCHET_GIT: `git ls-files *.mjs` exited with {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8(out.stdout)
        .map_err(|_| "E_MJS_RATCHET_UTF8: non-UTF-8 output from git ls-files".to_string())?;
    let mut files: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .filter(|line| {
            !exclude_prefixes
                .iter()
                .any(|prefix| line.starts_with(prefix.as_str()))
        })
        .map(ToOwned::to_owned)
        .collect();
    files.sort();
    Ok(files)
}

pub fn run_mjs_ratchet_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let ceiling = match cli_arg_val(args, "--max") {
        Some(raw) => raw
            .parse::<usize>()
            .map_err(|_| format!("invalid --max value `{raw}`"))?,
        None => DEFAULT_MJS_CEILING,
    };
    let closure_path = cli_arg_val(args, "--closure")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join(WEBSITE_JS_CLOSURE_REL));
    let mut exclude_prefixes = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--exclude-prefix" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--exclude-prefix requires a value".to_string())?;
            exclude_prefixes.push(val.clone());
            i += 2;
        } else {
            i += 1;
        }
    }

    let files = list_tracked_mjs_files(repo_root, &exclude_prefixes)?;
    let closure = load_website_closure_paths(&closure_path)?;
    let report = check_mjs_against_closure(&files, &closure, ceiling)?;
    println!(
        "{}",
        serde_json::json!({
            "schema": "noble-mjs-ratchet/v1",
            "status": "ok",
            "tracked_mjs_count": report.count,
            "ceiling": report.ceiling,
            "headroom": report.headroom,
            "website_closure_verified": true,
            "website_closure_size": report.closure_size,
            "exclude_prefixes": exclude_prefixes,
        })
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ratchet_passes_at_or_below_ceiling_and_fails_above() {
        let two = vec!["a.mjs".to_string(), "b.mjs".to_string()];
        let ok = check_mjs_count(&two, 2).expect("at ceiling must pass");
        assert_eq!(ok.count, 2);
        assert_eq!(ok.headroom, 0);

        let ok2 = check_mjs_count(&two, 5).expect("below ceiling must pass");
        assert_eq!(ok2.headroom, 3);

        let err = check_mjs_count(&two, 1).expect_err("above ceiling must fail closed");
        assert!(err.contains("E_MJS_RATCHET_EXCEEDED"));
    }

    #[test]
    fn closure_check_rejects_non_website_mjs_even_below_ceiling() {
        let allowed: BTreeSet<String> = ["tools/site.mjs", "tools/site.test.mjs"]
            .into_iter()
            .map(ToOwned::to_owned)
            .collect();
        let ok_paths = vec!["tools/site.mjs".to_string()];
        let ok = check_mjs_against_closure(&ok_paths, &allowed, 29)
            .expect("subset of website closure must pass");
        assert_eq!(ok.closure_size, Some(2));

        let bad_paths = vec![
            "tools/site.mjs".to_string(),
            "tools/noble-spec-dossier/blake3.mjs".to_string(),
        ];
        let err = check_mjs_against_closure(&bad_paths, &allowed, 29)
            .expect_err("non-website .mjs must fail closed even when count <= ceiling");
        assert!(err.contains("E_MJS_OUTSIDE_WEBSITE_CLOSURE"));
        assert!(err.contains("tools/noble-spec-dossier/blake3.mjs"));
    }
}
