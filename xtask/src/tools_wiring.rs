#![forbid(unsafe_code)]
//! Static & optional compile-time anti-drift wiring gate (`cargo xtask check-tools-wiring`).
//!
//! Ensures built engines never silently drift out of `flake.nix`,
//! `workflows/noble-self-dogfood-100x-rsi.ncl`, workspace CLIs, or standalone `tools/` crates.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::util::{repo_root, run_capture};

pub const TOOLS_WIRING_SCHEMA_V1: &str = "noble.tools-wiring-audit.v1";
pub const TOOLS_WIRING_TRUST_ROLE: &str = "static_tools_wiring_audit";

pub const FLAKE_HOTT_CHECK_ATTR: &str = "lean-tk-hott-transport-twolevel";

pub const REQUIRED_HOTT_LEAN_MODULES: &[&str] = &[
    "NobleUnivalentTransportSem",
    "NobleOptPathGroupoidSem",
    "NobleTwoLevelSpecSem",
];

pub const WORKFLOW_SELF_RSI_REL: &str = "workflows/noble-self-dogfood-100x-rsi.ncl";

pub const REQUIRED_WORKFLOW_COMMANDS: &[&str] = &[
    "dogfood-gate",
    "evolve-passes",
    "rep-transport-rsi",
    "opt-path-groupoid",
    "rsi-eval",
    "rsi-market-hotswap",
    "distill-feedback",
];

pub const REQUIRED_WORKFLOW_NODES: &[&str] = &[
    "freeze_self_specs_and_dogfood_gate",
    "fastvc_and_valence_prefilter",
    "compiler_tv_evolve_hott_and_lower",
    "execd_pku_eval_and_market_hotswap",
    "condition_pareto_and_soundness",
    "promote_hotswap_and_distill_hints",
    "fail_closed_rsi_denied",
    "merge_self_rsi_receipt",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CliWiringSpec {
    pub rel_path: &'static str,
    pub required_subcommands: &'static [&'static str],
}

pub const REQUIRED_CLI_WIRING: &[CliWiringSpec] = &[
    CliWiringSpec {
        rel_path: "crates/noble-lower/src/main.rs",
        required_subcommands: &[
            "evolve-passes",
            "rep-transport-rsi",
            "opt-path-groupoid",
            "pack-multi-target",
        ],
    },
    CliWiringSpec {
        rel_path: "crates/noble-tools/src/bin/noble.rs",
        required_subcommands: &["dogfood-gate", "two-level-guard"],
    },
    CliWiringSpec {
        rel_path: "tools/noble-execd/src/bin/noble-exec.rs",
        required_subcommands: &["rsi-eval", "snapshot-clone-probe"],
    },
    CliWiringSpec {
        rel_path: "tools/noble-iroh-store/src/main.rs",
        required_subcommands: &["rsi-market-hotswap"],
    },
    CliWiringSpec {
        rel_path: "tools/noble-prod-stack/src/main.rs",
        required_subcommands: &["rsi-hotswap-demo"],
    },
];

pub const STANDALONE_TOOL_MANIFESTS: &[&str] = &[
    "tools/noble-execd/Cargo.toml",
    "tools/noble-iroh-store/Cargo.toml",
    "tools/noble-prod-stack/Cargo.toml",
    "tools/noble-pack/Cargo.toml",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ToolsWiringArgs {
    build_tools: bool,
    json: bool,
    help: bool,
}

/// Per-check audit outcome (ZERO `Deserialize` derive).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WiringCheckOutcome {
    pub check_id: String,
    pub ok: bool,
    pub detail: String,
    pub failures: Vec<String>,
}

/// Top-level anti-drift wiring audit report (ZERO `Deserialize` derive).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ToolsWiringReport {
    pub schema: String,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub ok: bool,
    pub build_tools_checked: bool,
    pub checks: Vec<WiringCheckOutcome>,
    pub failures: Vec<String>,
}

fn usage() -> &'static str {
    "Usage: cargo xtask check-tools-wiring [--build-tools] [--json]\n\
     \n\
     Statically audits anti-drift wiring across flake.nix, workflows/noble-self-dogfood-100x-rsi.ncl,\n\
     workspace CLIs, and standalone tools/ crates (strictly fail-closed on missing hooks).\n\
     \n\
     Flags:\n\
       --build-tools   Also run `cargo --offline check` on core standalone tools/ crates\n\
       --json          Emit structured JSON report (`noble.tools-wiring-audit.v1`)\n\
       -h, --help      Print this help message\n"
}

fn parse_args(args: &[String]) -> Result<ToolsWiringArgs, String> {
    let mut build_tools = false;
    let mut json = false;
    let mut help = false;

    for arg in args {
        match arg.as_str() {
            "--build-tools" => build_tools = true,
            "--json" => json = true,
            "-h" | "--help" => help = true,
            other => {
                return Err(format!(
                    "unknown argument `{other}` for check-tools-wiring\n\n{}",
                    usage()
                ));
            }
        }
    }

    Ok(ToolsWiringArgs {
        build_tools,
        json,
        help,
    })
}

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_nix_attr_word(haystack: &str, attr: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(attr) {
        let idx = from + rel;
        let end = idx + attr.len();
        let prev_ok = idx == 0 || !(is_ascii_ident_byte(bytes[idx - 1]) || bytes[idx - 1] == b'-');
        let next_ok =
            end == bytes.len() || !(is_ascii_ident_byte(bytes[end]) || bytes[end] == b'-');
        if prev_ok && next_ok {
            return true;
        }
        from = idx + 1;
    }
    false
}

fn strip_hash_line_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with('#') {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

/// Strip Rust `//` and nested `/* ... */` comments while preserving string literals verbatim.
pub fn strip_rust_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;

    while i < n {
        let ch = chars[i];
        // Line comment.
        if ch == '/' && i + 1 < n && chars[i + 1] == '/' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment.
        if ch == '/' && i + 1 < n && chars[i + 1] == '*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r"..." / r#"..."# / br#"..."#.
        if (ch == 'r' || (ch == 'b' && i + 1 < n && chars[i + 1] == 'r'))
            && (i == 0 || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_'))
        {
            let mut j = i + if ch == 'b' { 2 } else { 1 };
            let mut hashes = 0usize;
            while j < n && chars[j] == '#' {
                hashes += 1;
                j += 1;
            }
            if j < n && chars[j] == '"' {
                for c in &chars[i..=j] {
                    out.push(*c);
                }
                j += 1;
                while j < n {
                    let c = chars[j];
                    out.push(c);
                    if c == '"' {
                        let mut matched = 0usize;
                        while matched < hashes
                            && j + 1 + matched < n
                            && chars[j + 1 + matched] == '#'
                        {
                            matched += 1;
                        }
                        if matched == hashes {
                            for k in 1..=matched {
                                out.push(chars[j + k]);
                            }
                            j += matched + 1;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Normal string literal.
        if ch == '"' {
            out.push(ch);
            i += 1;
            while i < n {
                let c = chars[i];
                out.push(c);
                if c == '\\' {
                    i += 1;
                    if i < n {
                        out.push(chars[i]);
                        i += 1;
                    }
                    continue;
                }
                i += 1;
                if c == '"' {
                    break;
                }
            }
            continue;
        }
        // Character literal (do not consume lifetimes like `'static`).
        if ch == '\'' {
            if i + 2 < n && chars[i + 1] == '\\' {
                let mut j = i + 2;
                let mut steps = 0usize;
                while j < n && chars[j] != '\n' && chars[j] != '\'' && steps < 8 {
                    j += 1;
                    steps += 1;
                }
                if j < n && chars[j] == '\'' {
                    for c in &chars[i..=j] {
                        out.push(*c);
                    }
                    i = j + 1;
                    continue;
                }
            } else if i + 2 < n && chars[i + 1] != '\n' && chars[i + 1] != '\'' && chars[i + 2] == '\''
            {
                out.push(chars[i]);
                out.push(chars[i + 1]);
                out.push(chars[i + 2]);
                i += 3;
                continue;
            }
        }

        out.push(ch);
        i += 1;
    }

    out
}

fn extract_nix_attr_brace_block<'a>(src: &'a str, attr: &str) -> Option<&'a str> {
    let mut offset = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if let Some(after_attr) = trimmed.strip_prefix(attr) {
            let after_attr_trim = after_attr.trim_start();
            if let Some(after_eq) = after_attr_trim.strip_prefix('=') {
                if after_eq.trim_start().starts_with("mkLeanTripleKernelCheck") {
                    let tail = &src[offset..];
                    let open = tail.find('{')?;
                    let bytes = tail.as_bytes();
                    let mut depth = 0usize;
                    let mut in_str = false;
                    let mut escaped = false;
                    let mut i = open;
                    while i < bytes.len() {
                        let b = bytes[i];
                        if in_str {
                            if escaped {
                                escaped = false;
                            } else if b == b'\\' {
                                escaped = true;
                            } else if b == b'"' {
                                in_str = false;
                            }
                        } else if b == b'"' {
                            in_str = true;
                        } else if b == b'{' {
                            depth += 1;
                        } else if b == b'}' {
                            depth = depth.saturating_sub(1);
                            if depth == 0 {
                                return Some(&tail[open..=i]);
                            }
                        }
                        i += 1;
                    }
                    return None;
                }
            }
        }
        offset += line.len();
    }
    None
}

fn extract_flake_checks_body(flake_src: &str) -> Option<&str> {
    let marker = "checks.${system}";
    let start = flake_src.find(marker)?;
    let after_marker = &flake_src[start + marker.len()..];
    let eq_pos = after_marker.find('=')?;
    let after_eq = &after_marker[eq_pos + 1..];
    let open_brace = after_eq.find('{')?;
    let body_start = start + marker.len() + eq_pos + 1 + open_brace + 1;
    let rest = &flake_src[body_start..];

    let mut offset = 0usize;
    for line in rest.split_inclusive('\n') {
        if line.trim() == "};" {
            return Some(&rest[..offset]);
        }
        offset += line.len();
    }
    None
}

/// Pure static audit of `flake.nix` HoTT triple-kernel registration.
pub fn audit_flake_hott_wiring(flake_src: &str) -> WiringCheckOutcome {
    let cleaned = strip_hash_line_comments(flake_src);
    let mut failures = Vec::new();

    match extract_nix_attr_brace_block(&cleaned, FLAKE_HOTT_CHECK_ATTR) {
        None => {
            failures.push(format!(
                "E_TOOLS_WIRING_FLAKE: `{FLAKE_HOTT_CHECK_ATTR} = mkLeanTripleKernelCheck {{ ... }}` missing from flake.nix"
            ));
        }
        Some(block) => {
            for mod_name in REQUIRED_HOTT_LEAN_MODULES {
                let needle = format!("name = \"{mod_name}\";");
                if !block.contains(&needle) {
                    failures.push(format!(
                        "E_TOOLS_WIRING_FLAKE: `{FLAKE_HOTT_CHECK_ATTR}` missing HoTT Lean module `{mod_name}`"
                    ));
                }
            }
        }
    }

    match extract_flake_checks_body(&cleaned) {
        None => {
            failures.push(
                "E_TOOLS_WIRING_FLAKE: could not locate `checks.${system}` block in flake.nix"
                    .to_string(),
            );
        }
        Some(checks_body) => {
            if !contains_nix_attr_word(checks_body, FLAKE_HOTT_CHECK_ATTR) {
                failures.push(format!(
                    "E_TOOLS_WIRING_FLAKE: `{FLAKE_HOTT_CHECK_ATTR}` not exported in `checks.${{system}}`"
                ));
            }
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: "flake_hott_triple_kernel".to_string(),
        ok,
        detail: if ok {
            format!(
                "flake.nix registers `{FLAKE_HOTT_CHECK_ATTR}` covering all {} HoTT Lean modules and exports it in checks.${{system}}",
                REQUIRED_HOTT_LEAN_MODULES.len()
            )
        } else {
            format!("{} flake.nix wiring failure(s)", failures.len())
        },
        failures,
    }
}

/// Pure static audit of `workflows/noble-self-dogfood-100x-rsi.ncl`.
pub fn audit_workflow_dag_source(dag_src: &str) -> WiringCheckOutcome {
    let mut failures = Vec::new();
    let code_lines = strip_hash_line_comments(dag_src);

    for forbidden_host_prefix in ["/home/", "/Users/", "/nix/store/"] {
        if dag_src.contains(forbidden_host_prefix) {
            failures.push(format!(
                "E_TOOLS_WIRING_DAG_HOST_PATH: `{WORKFLOW_SELF_RSI_REL}` contains forbidden host path `{forbidden_host_prefix}`"
            ));
        }
    }

    if code_lines.contains(":-pass") {
        failures.push(format!(
            "E_TOOLS_WIRING_DAG_PERMISSIVE: `{WORKFLOW_SELF_RSI_REL}` contains permissive `:-pass` default"
        ));
    }

    for node in REQUIRED_WORKFLOW_NODES {
        let quoted = format!("\"{node}\"");
        if !code_lines.contains(&quoted) {
            failures.push(format!(
                "E_TOOLS_WIRING_DAG_NODE: `{WORKFLOW_SELF_RSI_REL}` missing required DAG node `{node}`"
            ));
        }
    }

    for cmd in REQUIRED_WORKFLOW_COMMANDS {
        if !code_lines.contains(cmd) {
            failures.push(format!(
                "E_TOOLS_WIRING_DAG_CMD: `{WORKFLOW_SELF_RSI_REL}` missing required wired CLI subcommand `{cmd}`"
            ));
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: "workflow_self_rsi_dag_static".to_string(),
        ok,
        detail: if ok {
            format!(
                "{WORKFLOW_SELF_RSI_REL} wires all {} CLI stages across {} nodes with zero host paths or permissive stubs",
                REQUIRED_WORKFLOW_COMMANDS.len(),
                REQUIRED_WORKFLOW_NODES.len()
            )
        } else {
            format!("{} workflow DAG static wiring failure(s)", failures.len())
        },
        failures,
    }
}

/// Pure static audit of a Rust CLI source file for required quoted subcommand dispatch hooks.
pub fn audit_cli_source(
    rel_path: &str,
    src: &str,
    required_subcommands: &[&str],
) -> WiringCheckOutcome {
    let code = strip_rust_comments(src);
    let mut failures = Vec::new();

    for subcmd in required_subcommands {
        let quoted = format!("\"{subcmd}\"");
        if !code.contains(&quoted) {
            failures.push(format!(
                "E_TOOLS_WIRING_CLI_MISSING: `{rel_path}` missing CLI subcommand hook `{subcmd}`"
            ));
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: format!("cli_wiring:{rel_path}"),
        ok,
        detail: if ok {
            format!(
                "{rel_path} exposes all {} required subcommand(s): {}",
                required_subcommands.len(),
                required_subcommands.join(", ")
            )
        } else {
            format!("{} missing CLI hook(s) in {rel_path}", failures.len())
        },
        failures,
    }
}

fn run_nickel_typecheck(root: &Path) -> WiringCheckOutcome {
    let wf_path = root.join(WORKFLOW_SELF_RSI_REL);
    let wf_arg = wf_path.to_string_lossy().to_string();
    match run_capture("nickel", &["typecheck", &wf_arg], Some(root), &BTreeMap::new()) {
        Err(e) => WiringCheckOutcome {
            check_id: "workflow_self_rsi_nickel_typecheck".to_string(),
            ok: false,
            detail: "nickel binary unavailable or failed to execute".to_string(),
            failures: vec![format!("E_TOOLS_WIRING_NICKEL: {e}")],
        },
        Ok(out) if out.status.success() => WiringCheckOutcome {
            check_id: "workflow_self_rsi_nickel_typecheck".to_string(),
            ok: true,
            detail: format!("`nickel typecheck {WORKFLOW_SELF_RSI_REL}` passed"),
            failures: Vec::new(),
        },
        Ok(out) => {
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let msg = if !stderr.is_empty() { stderr } else { stdout };
            WiringCheckOutcome {
                check_id: "workflow_self_rsi_nickel_typecheck".to_string(),
                ok: false,
                detail: format!("`nickel typecheck {WORKFLOW_SELF_RSI_REL}` failed"),
                failures: vec![format!(
                    "E_TOOLS_WIRING_NICKEL: nickel typecheck failed for {WORKFLOW_SELF_RSI_REL}: {msg}"
                )],
            }
        }
    }
}

fn resolve_build_tools_target_dir() -> PathBuf {
    match env::var_os("CARGO_TARGET_DIR") {
        Some(v) if !v.is_empty() => PathBuf::from(v),
        _ => env::temp_dir().join("noble-cargo-target"),
    }
}

fn run_standalone_tools_check(root: &Path) -> WiringCheckOutcome {
    let target_dir = resolve_build_tools_target_dir();
    let mut env_map = BTreeMap::new();
    env_map.insert(
        "CARGO_TARGET_DIR".to_string(),
        target_dir.to_string_lossy().to_string(),
    );

    let mut failures = Vec::new();
    let mut checked = 0usize;

    for manifest_rel in STANDALONE_TOOL_MANIFESTS {
        let manifest_path = root.join(manifest_rel);
        if !manifest_path.is_file() {
            failures.push(format!(
                "E_TOOLS_WIRING_BUILD_MISSING: standalone tool manifest missing: {manifest_rel}"
            ));
            continue;
        }
        let manifest_arg = manifest_path.to_string_lossy().to_string();
        match run_capture(
            "cargo",
            &["--offline", "check", "--manifest-path", &manifest_arg],
            Some(root),
            &env_map,
        ) {
            Err(e) => failures.push(format!(
                "E_TOOLS_WIRING_BUILD_SPAWN: failed to run cargo check for {manifest_rel}: {e}"
            )),
            Ok(out) if out.status.success() => {
                checked += 1;
            }
            Ok(out) => {
                let stderr = String::from_utf8_lossy(&out.stderr);
                let tail: Vec<&str> = stderr.lines().rev().take(12).collect();
                let summary: Vec<&str> = tail.into_iter().rev().collect();
                failures.push(format!(
                    "E_TOOLS_WIRING_BUILD_FAIL: `cargo --offline check --manifest-path {manifest_rel}` failed:\n{}",
                    summary.join("\n")
                ));
            }
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: "standalone_tools_cargo_check".to_string(),
        ok,
        detail: if ok {
            format!(
                "all {checked}/{} standalone tools/ crates passed `cargo --offline check`",
                STANDALONE_TOOL_MANIFESTS.len()
            )
        } else {
            format!(
                "{checked}/{} standalone tools/ crates passed ({} failure(s))",
                STANDALONE_TOOL_MANIFESTS.len(),
                failures.len()
            )
        },
        failures,
    }
}

/// Run the full anti-drift wiring audit over `root`.
pub fn audit_repo_tools_wiring(root: &Path, build_tools: bool) -> ToolsWiringReport {
    let mut checks = Vec::new();

    // 1. flake.nix HoTT triple-kernel registration.
    let flake_path = root.join("flake.nix");
    match fs::read_to_string(&flake_path) {
        Ok(src) => checks.push(audit_flake_hott_wiring(&src)),
        Err(e) => checks.push(WiringCheckOutcome {
            check_id: "flake_hott_triple_kernel".to_string(),
            ok: false,
            detail: "failed to read flake.nix".to_string(),
            failures: vec![format!("E_TOOLS_WIRING_IO: failed to read flake.nix: {e}")],
        }),
    }

    // 2. workflows/noble-self-dogfood-100x-rsi.ncl static wiring + nickel typecheck.
    let wf_path = root.join(WORKFLOW_SELF_RSI_REL);
    match fs::read_to_string(&wf_path) {
        Ok(src) => checks.push(audit_workflow_dag_source(&src)),
        Err(e) => checks.push(WiringCheckOutcome {
            check_id: "workflow_self_rsi_dag_static".to_string(),
            ok: false,
            detail: format!("failed to read {WORKFLOW_SELF_RSI_REL}"),
            failures: vec![format!(
                "E_TOOLS_WIRING_IO: failed to read {WORKFLOW_SELF_RSI_REL}: {e}"
            )],
        }),
    }
    checks.push(run_nickel_typecheck(root));

    // 3. CLI wiring across workspace & standalone tools/ binaries.
    for spec in REQUIRED_CLI_WIRING {
        let cli_path = root.join(spec.rel_path);
        match fs::read_to_string(&cli_path) {
            Ok(src) => checks.push(audit_cli_source(
                spec.rel_path,
                &src,
                spec.required_subcommands,
            )),
            Err(e) => checks.push(WiringCheckOutcome {
                check_id: format!("cli_wiring:{}", spec.rel_path),
                ok: false,
                detail: format!("failed to read {}", spec.rel_path),
                failures: vec![format!(
                    "E_TOOLS_WIRING_IO: failed to read {}: {e}",
                    spec.rel_path
                )],
            }),
        }
    }

    // 4. Optional standalone tools/ offline compile check.
    if build_tools {
        checks.push(run_standalone_tools_check(root));
    }

    let mut failures = Vec::new();
    for c in &checks {
        failures.extend(c.failures.iter().cloned());
    }
    let ok = failures.is_empty();

    ToolsWiringReport {
        schema: TOOLS_WIRING_SCHEMA_V1.to_string(),
        trust_role: TOOLS_WIRING_TRUST_ROLE.to_string(),
        execution_admitted: false,
        ok,
        build_tools_checked: build_tools,
        checks,
        failures,
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let parsed = parse_args(args)?;
    if parsed.help {
        print!("{}", usage());
        return Ok(());
    }

    let root = repo_root()?;
    let report = audit_repo_tools_wiring(&root, parsed.build_tools);

    if parsed.json {
        let rendered = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("failed to serialize tools-wiring report JSON: {e}"))?;
        println!("{rendered}");
    } else {
        for check in &report.checks {
            let tag = if check.ok { "PASS" } else { "FAIL" };
            println!("[TOOLS-WIRING {tag}] {}: {}", check.check_id, check.detail);
            for f in &check.failures {
                println!("  -> {f}");
            }
        }
        if report.ok {
            println!("ALL_TOOLS_WIRING_CHECKS_PASSED");
        }
    }

    if report.ok {
        Ok(())
    } else {
        Err(format!(
            "tools-wiring anti-drift check failed ({} violation(s))",
            report.failures.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_flake_fixture() -> String {
        r#"
{
  outputs = { self, nixpkgs }:
    let
      lean-tk-hott-transport-twolevel = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-hott-transport-twolevel";
        modules = [
          { name = "NobleUnivalentTransportSem"; minDecls = 2000; theorems = []; }
          { name = "NobleOptPathGroupoidSem"; minDecls = 1600; theorems = []; }
          { name = "NobleTwoLevelSpecSem"; minDecls = 950; theorems = []; }
        ];
      };
    in
    {
      checks.${system} = {
        inherit
          lean-tk-hott-transport-twolevel
          ;
      };
    };
}
"#
        .to_string()
    }

    fn valid_dag_fixture() -> String {
        r#"
# Clean DAG fixture
let nodes = [
  "freeze_self_specs_and_dogfood_gate",
  "fastvc_and_valence_prefilter",
  "compiler_tv_evolve_hott_and_lower",
  "execd_pku_eval_and_market_hotswap",
  "condition_pareto_and_soundness",
  "promote_hotswap_and_distill_hints",
  "fail_closed_rsi_denied",
  "merge_self_rsi_receipt",
] in
let cmds = [
  "noble dogfood-gate --json",
  "noble-lower evolve-passes --json",
  "noble-lower rep-transport-rsi --json",
  "noble-lower opt-path-groupoid --json",
  "noble-exec rsi-eval --json",
  "noble-iroh-store rsi-market-hotswap --json",
  "noble-workflow-tools self-rsi distill-feedback",
] in
{ nodes = nodes, cmds = cmds }
"#
        .to_string()
    }

    #[test]
    fn flake_wiring_audit_passes_valid_and_rejects_missing_module_or_unexported() {
        let valid = valid_flake_fixture();
        let ok = audit_flake_hott_wiring(&valid);
        assert!(ok.ok, "expected valid flake fixture to pass: {ok:?}");

        // Dropping one HoTT module fails closed.
        let missing_mod = valid.replace("NobleTwoLevelSpecSem", "OtherMod");
        let err_mod = audit_flake_hott_wiring(&missing_mod);
        assert!(!err_mod.ok);
        assert!(err_mod
            .failures
            .iter()
            .any(|f| f.contains("NobleTwoLevelSpecSem")));

        // Dropping export from checks.${system} fails closed.
        let unexported = valid.replace(
            "inherit\n          lean-tk-hott-transport-twolevel",
            "inherit",
        );
        let err_exp = audit_flake_hott_wiring(&unexported);
        assert!(!err_exp.ok);
        assert!(err_exp
            .failures
            .iter()
            .any(|f| f.contains("not exported in `checks.${system}`")));
    }

    #[test]
    fn workflow_dag_audit_passes_valid_and_rejects_missing_hook_or_comment_spoof() {
        let valid = valid_dag_fixture();
        let ok = audit_workflow_dag_source(&valid);
        assert!(ok.ok, "expected valid DAG fixture to pass: {ok:?}");

        // Removing a required wired command fails closed.
        let missing_cmd = valid.replace("rsi-market-hotswap", "noop-cmd");
        let err_cmd = audit_workflow_dag_source(&missing_cmd);
        assert!(!err_cmd.ok);
        assert!(err_cmd
            .failures
            .iter()
            .any(|f| f.contains("rsi-market-hotswap")));

        // Comment-only mention cannot satisfy the wiring check.
        let comment_only = format!("# rsi-market-hotswap\n{missing_cmd}");
        let err_comment = audit_workflow_dag_source(&comment_only);
        assert!(!err_comment.ok);

        // Permissive `:-pass` fails closed.
        let permissive = format!("{valid}\n# ok\nlet x = \"${{FOO:-pass}}\" in x\n");
        let err_perm = audit_workflow_dag_source(&permissive);
        assert!(!err_perm.ok);
        assert!(err_perm
            .failures
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_DAG_PERMISSIVE")));

        // Host-local path fails closed.
        let host_path = format!("{valid}\nlet p = \"/home/alice/repo\" in p\n");
        let err_host = audit_workflow_dag_source(&host_path);
        assert!(!err_host.ok);
        assert!(err_host
            .failures
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_DAG_HOST_PATH")));
    }

    #[test]
    fn cli_wiring_audit_passes_valid_and_rejects_missing_or_commented_hooks() {
        let ok_src = r#"
fn dispatch(cmd: &str) {
    match cmd {
        "evolve-passes" => {}
        "rep-transport-rsi" => {}
        "opt-path-groupoid" => {}
        "pack-multi-target" => {}
        _ => {}
    }
}
"#;
        let required = &[
            "evolve-passes",
            "rep-transport-rsi",
            "opt-path-groupoid",
            "pack-multi-target",
        ];
        let pass = audit_cli_source("crates/noble-lower/src/main.rs", ok_src, required);
        assert!(pass.ok, "expected valid CLI fixture to pass: {pass:?}");

        // Missing hook fails closed.
        let missing = ok_src.replace("\"opt-path-groupoid\"", "\"other\"");
        let fail_missing = audit_cli_source("crates/noble-lower/src/main.rs", &missing, required);
        assert!(!fail_missing.ok);
        assert!(fail_missing
            .failures
            .iter()
            .any(|f| f.contains("opt-path-groupoid")));

        // Commented-out hook fails closed.
        let commented = ok_src.replace(
            "\"pack-multi-target\" => {}",
            "// \"pack-multi-target\" => {}",
        );
        let fail_comment = audit_cli_source("crates/noble-lower/src/main.rs", &commented, required);
        assert!(!fail_comment.ok);
        assert!(fail_comment
            .failures
            .iter()
            .any(|f| f.contains("pack-multi-target")));
    }

    #[test]
    fn live_repo_flake_and_self_rsi_dag_pass_wiring_audit() {
        let root = repo_root().expect("repo root");
        let flake_src = fs::read_to_string(root.join("flake.nix")).expect("read flake.nix");
        let flake_res = audit_flake_hott_wiring(&flake_src);
        assert!(
            flake_res.ok,
            "live flake.nix must pass HoTT wiring check: {flake_res:?}"
        );

        let dag_src =
            fs::read_to_string(root.join(WORKFLOW_SELF_RSI_REL)).expect("read self-rsi DAG");
        let dag_res = audit_workflow_dag_source(&dag_src);
        assert!(
            dag_res.ok,
            "live self-rsi DAG must pass wiring check: {dag_res:?}"
        );

        let noble_cli_src = fs::read_to_string(root.join("crates/noble-tools/src/bin/noble.rs"))
            .expect("read noble.rs");
        let noble_res = audit_cli_source(
            "crates/noble-tools/src/bin/noble.rs",
            &noble_cli_src,
            &["dogfood-gate", "two-level-guard"],
        );
        assert!(
            noble_res.ok,
            "live noble.rs must pass CLI wiring check: {noble_res:?}"
        );
    }

    #[test]
    fn parse_args_rejects_unknown_flags() {
        let ok = parse_args(&["--build-tools".to_string(), "--json".to_string()])
            .expect("valid flags");
        assert!(ok.build_tools);
        assert!(ok.json);
        assert!(!ok.help);

        let err = parse_args(&["--bogus".to_string()]).expect_err("unknown flag must fail");
        assert!(err.contains("unknown argument `--bogus`"));
    }
}
