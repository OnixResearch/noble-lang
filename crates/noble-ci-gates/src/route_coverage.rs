#![forbid(unsafe_code)]
//! Lean closure helpers and route-coverage verdict classifiers (`noble-pcc-route-coverage/v1`).
//!
//! The Option A reflective `verify-store-world-regalloc-pcc` verifier (`noble-pcc-legacy`) has
//! been retired from `main` (archived intact on `origin/legacy`); Option B release certification
//! runs through `noble-pcc`. This module retains the Lean dependency closure analyzer and
//! fail-closed verdict classification helpers used across `noble-ci-gates`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::{cli_arg_val, cli_has_flag, resolve_noble_binary};

/// Strip Lean block comments `/- ... -/` and line comments `-- ...` (matching JS regex).
pub fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'-' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                break;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().unwrap_or('\0');
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn local_imports(proofs_dir: &Path, module: &str) -> Result<Vec<String>, String> {
    let path = proofs_dir.join(format!("{module}.lean"));
    let src = fs::read_to_string(&path)
        .map_err(|e| format!("failed reading Lean module {}: {e}", path.display()))?;
    let cleaned = strip_lean_comments(&src);
    let mut out = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("import") {
            let Some(first_ws) = rest.chars().next() else {
                continue;
            };
            if !first_ws.is_whitespace() {
                continue;
            }
            let ident_rest = rest.trim_start();
            let ident: String = ident_rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            if !ident.is_empty() && proofs_dir.join(format!("{ident}.lean")).is_file() {
                out.push(ident);
            }
        }
    }
    Ok(out)
}

pub(crate) fn closure_of(proofs_dir: &Path, root: &str) -> Result<Vec<String>, String> {
    let mut order = Vec::new();
    let mut seen = BTreeSet::new();
    fn visit(
        proofs_dir: &Path,
        mod_name: &str,
        seen: &mut BTreeSet<String>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        if !seen.insert(mod_name.to_string()) {
            return Ok(());
        }
        for dep in local_imports(proofs_dir, mod_name)? {
            visit(proofs_dir, &dep, seen, order)?;
        }
        order.push(mod_name.to_string());
        Ok(())
    }
    visit(proofs_dir, root, &mut seen, &mut order)?;
    Ok(order)
}

/// Extract a non-empty error code from JSON (`code` falling through to `error_code` when
/// `code` is missing, `null`, non-string, or empty/whitespace).
pub fn extract_nonempty_error_code(val: &Value) -> Option<String> {
    val.get("code")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| {
            val.get("error_code")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .map(ToOwned::to_owned)
}

/// Classify a non-verified verifier run into either a definite rejection verdict
/// (`Some(error_code)`) or `None` (unfinished: timed out, killed by signal / `status: None`,
/// missing or empty `error_code`).
pub fn classify_rejected_verdict(
    exit_code: Option<i32>,
    stopped: Option<&str>,
    ver_json: Option<&Value>,
    detail: &str,
) -> Option<String> {
    if stopped == Some("timeout") || exit_code.is_none() {
        return None;
    }
    let error_code = ver_json.and_then(extract_nonempty_error_code)?;
    let detail_lower = detail.to_ascii_lowercase();
    if detail.contains("(exit None)") || detail_lower.contains("timed out") {
        return None;
    }
    Some(error_code)
}

/// Execute `noble-ci-gates route-coverage`.
pub fn run_route_coverage_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if cli_has_flag(args, "--state") {
        return Err("--state removed: a saved verdict is not a fresh route check".to_string());
    }
    let check = cli_has_flag(args, "--check");
    let only = cli_arg_val(args, "--only");
    let lean_bin = cli_arg_val(args, "--lean-bin").map(PathBuf::from);
    let olean_dir = cli_arg_val(args, "--olean-dir").map(PathBuf::from);

    let (Some(lean_bin), Some(_olean_dir)) = (lean_bin, olean_dir) else {
        return Err("--lean-bin <lean> and --olean-dir <cache dir> are required".to_string());
    };
    if !lean_bin.is_file() {
        return Err(format!("missing binary {}", lean_bin.display()));
    }
    if only.is_some() && check {
        return Err(
            "--only cannot be combined with --check (the ledger covers every kernel)".to_string(),
        );
    }

    let _noble_lower = resolve_noble_binary(
        cli_arg_val(args, "--noble-lower").map(PathBuf::from),
        repo_root,
        "noble-lower",
    )?;

    Err(
        "E_LEGACY_VERIFIER_RETIRED: Option A reflective route-coverage (`verify-store-world-regalloc-pcc`) has been retired from main and archived on origin/legacy; Option B certification uses `noble-pcc`"
            .to_string(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_comment_stripper_handles_line_and_block_comments() {
        let src = "/- import Fake1 -/\n-- import Fake2\nimport NobleBaseDefs\n  import X86_64MemSem -- trailing\n";
        let cleaned = strip_lean_comments(src);
        assert!(!cleaned.contains("Fake1"));
        assert!(!cleaned.contains("Fake2"));
        assert!(cleaned.contains("import NobleBaseDefs"));
        assert!(cleaned.contains("import X86_64MemSem"));
    }

    #[test]
    fn error_code_extraction_and_verdict_classification_fail_closed() {
        let null_code = serde_json::json!({
            "code": null,
            "error_code": "E_PCC_REGALLOC_ALLOC_MAP_INVALID"
        });
        assert_eq!(
            extract_nonempty_error_code(&null_code).as_deref(),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID")
        );

        let empty_err = serde_json::json!({ "error_code": "   " });
        assert_eq!(extract_nonempty_error_code(&empty_err), None);
        assert_eq!(
            classify_rejected_verdict(Some(1), None, Some(&empty_err), ""),
            None
        );

        assert_eq!(
            classify_rejected_verdict(None, None, Some(&null_code), ""),
            None
        );

        assert_eq!(
            classify_rejected_verdict(Some(1), None, Some(&null_code), "bad alloc map").as_deref(),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID")
        );
    }
}
