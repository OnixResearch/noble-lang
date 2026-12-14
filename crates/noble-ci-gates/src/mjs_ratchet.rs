#![forbid(unsafe_code)]
//! JavaScript stop-adding ratchet (`mjs-ratchet`).
//!
//! Counts tracked `*.mjs` files via `git ls-files '*.mjs'` and fails closed if
//! the count exceeds the downward ceiling.

use std::path::Path;
use std::process::Command;

use crate::cli_arg_val;

/// Default downward `.mjs` file ceiling (ratcheted down after JS Phase 2A deletion of `scripts/*.mjs`).
pub const DEFAULT_MJS_CEILING: usize = 114;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MjsRatchetReport {
    pub count: usize,
    pub ceiling: usize,
    pub headroom: usize,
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
    })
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
    let report = check_mjs_count(&files, ceiling)?;
    println!(
        "{}",
        serde_json::json!({
            "schema": "noble-mjs-ratchet/v1",
            "status": "ok",
            "tracked_mjs_count": report.count,
            "ceiling": report.ceiling,
            "headroom": report.headroom,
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
}
