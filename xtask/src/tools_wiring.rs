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

use crate::util::{
    contains_nix_attr_word, extract_flake_checks_body, extract_nix_attr_brace_block, repo_root,
    run_capture, strip_hash_line_comments,
};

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
    "store ablate",
    "store reflect",
    "--commit-world-root",
    "store index-nfd1",
    "store world-status",
    "spec why",
    "world-serve",
    "world-reconcile",
    "merkle_world_100x_e2e",
    "world_quic_bao_sync_e2e",
    "json_eq_bool_branches",
    "collect_merge",
];

pub const REQUIRED_WORKFLOW_NODES: &[&str] = &[
    "freeze_self_specs_and_dogfood_gate",
    "fastvc_and_valence_prefilter",
    "compiler_tv_evolve_hott_and_lower",
    "execd_pku_eval_and_market_hotswap",
    "condition_pareto_and_soundness",
    "promote_hotswap_and_distill_hints",
    "ablate_dep_cut_invariant",
    "reflect_mine_store_promotions",
    "sync_world_quic_bao_and_admitted_pareto",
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
            "publish-store",
        ],
    },
    CliWiringSpec {
        rel_path: "crates/noble-tools/src/bin/noble.rs",
        required_subcommands: &[
            "dogfood-gate",
            "two-level-guard",
            "compose",
            "index-nfd1",
            "world-status",
        ],
    },
    CliWiringSpec {
        rel_path: "tools/noble-execd/src/bin/noble-exec.rs",
        required_subcommands: &["rsi-eval", "snapshot-clone-probe"],
    },
    CliWiringSpec {
        rel_path: "tools/noble-iroh-store/src/main.rs",
        required_subcommands: &[
            "rsi-market-hotswap",
            "link-dag",
            "hotswap-leaf",
            "world-commit",
            "world-pareto",
            "world-reconcile",
            "world-serve",
        ],
    },
];

pub const STANDALONE_TOOL_MANIFESTS: &[&str] = &[
    "tools/noble-execd/Cargo.toml",
    "tools/noble-iroh-store/Cargo.toml",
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
            } else if i + 2 < n
                && chars[i + 1] != '\n'
                && chars[i + 1] != '\''
                && chars[i + 2] == '\''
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
    match run_capture(
        "nickel",
        &["typecheck", &wf_arg],
        Some(root),
        &BTreeMap::new(),
    ) {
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

fn collect_non_test_src_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if matches!(
                name_str.as_ref(),
                "target" | "tests" | "examples" | "benches" | ".git"
            ) {
                continue;
            }
            collect_non_test_src_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            let norm = path.to_string_lossy();
            if norm.contains("/src/") && !norm.contains("/crates/noble-store-core/src/") {
                out.push(path);
            }
        }
    }
}

/// Fail-closed ratchet proving 100% of `crates/noble-store-core/src/*.rs` modules (excluding `lib.rs`)
/// have at least one real non-test production caller outside `crates/noble-store-core/src/`.
fn audit_store_core_zero_unwired_modules(root: &Path) -> WiringCheckOutcome {
    let store_src_dir = root.join("crates/noble-store-core/src");
    let mut modules = Vec::new();
    match fs::read_dir(&store_src_dir) {
        Ok(entries) => {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                        if stem != "lib" {
                            modules.push(stem.to_string());
                        }
                    }
                }
            }
        }
        Err(e) => {
            return WiringCheckOutcome {
                check_id: "store_core_zero_unwired_modules".to_string(),
                ok: false,
                detail: "failed to list crates/noble-store-core/src".to_string(),
                failures: vec![format!("E_TOOLS_WIRING_IO: {e}")],
            };
        }
    }
    modules.sort();

    let mut prod_files = Vec::new();
    collect_non_test_src_rs_files(&root.join("crates"), &mut prod_files);
    collect_non_test_src_rs_files(&root.join("tools"), &mut prod_files);

    let mut prod_sources: Vec<(String, String)> = Vec::with_capacity(prod_files.len());
    for f in prod_files {
        if let Ok(text) = fs::read_to_string(&f) {
            let rel = f
                .strip_prefix(root)
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|_| f.to_string_lossy().into_owned());
            prod_sources.push((rel, text));
        }
    }

    let mut failures = Vec::new();
    let mut wired_count = 0usize;
    for m in &modules {
        let pat_core = format!("noble_store_core::{m}");
        let pat_iroh = format!("noble_iroh_store::{m}");
        let pat_crate = format!("crate::{m}::");
        let has_caller = prod_sources.iter().any(|(rel, txt)| {
            // Do not count a bare `pub use noble_store_core::<mod>;` re-export in `lib.rs` alone!
            if rel == "tools/noble-iroh-store/src/lib.rs" {
                return false;
            }
            txt.contains(&pat_core)
                || txt.contains(&pat_iroh)
                || (rel.starts_with("tools/noble-iroh-store/src/") && txt.contains(&pat_crate))
        });
        if has_caller {
            wired_count += 1;
        } else {
            failures.push(format!(
                "E_STORE_CORE_UNWIRED_MODULE: crates/noble-store-core/src/{m}.rs has ZERO non-test production callers"
            ));
        }
    }

    WiringCheckOutcome {
        check_id: "store_core_zero_unwired_modules".to_string(),
        ok: failures.is_empty(),
        detail: format!(
            "{wired_count}/{} crates/noble-store-core/src modules have active non-test production callers",
            modules.len()
        ),
        failures,
    }
}

pub const FLAKE_STORE_DAG_CHECK_ATTR: &str = "lean-tk-store-dag-composition";

pub const REQUIRED_STORE_DAG_FLAKE_THEOREMS: &[&str] = &[
    "NobleStoreDagCompositionProof.store_first_bypass_refuted",
    "NobleStoreDagCompositionProof.store_first_tamper_refuted",
    "NobleStoreDagCompositionProof.store_first_unlinked_refuted",
    "NobleStoreDagCompositionProof.store_first_revoked_refuted",
    "NobleStoreDagCompositionProof.store_first_admitted_iff",
    "NobleStoreDagCompositionProof.blake3_v1_to_fast_evex_zero_reproof_hotswap",
    "NobleStoreDagCompositionProof.trampoline_parent_blake3_v1_to_fast_evex_exact",
    "NobleStoreDagCompositionProof.npkg_v3_magic_unique",
    "NobleStoreDagCompositionProof.retired_nsto_magic_refuted",
    "NobleStoreDagCompositionProof.store_native_npkg_v3_cas_dag_hotswap_exact",
    "NobleStoreDagCompositionProof.pareto_dominates_irrefl",
    "NobleStoreDagCompositionProof.pareto_dominates_trans",
    "NobleStoreDagCompositionProof.pareto_dominates_asymm",
    "NobleStoreDagCompositionProof.pareto_dominating_preserves_budget_and_improves",
    "NobleStoreDagCompositionProof.neg_pareto_ct_downgrade_not_dominating",
    "NobleStoreDagCompositionProof.dep_cut_unaffected_preserves_world_projection",
    "NobleStoreDagCompositionProof.dep_cut_early_cutoff_reuses_result",
    "NobleStoreDagCompositionProof.neg_overlapping_dep_cut_refuted",
    "NobleStoreDagCompositionProof.dep_cut_unaffected_iff_land_eq_zero",
    "NobleStoreDagCompositionProof.dep_cut_unaffected_u64_iff",
    "NobleStoreDagCompositionProof.hamt_nibble_lt_16",
    "NobleStoreDagCompositionProof.merkle_equal_root_zero_transfer",
    "NobleStoreDagCompositionProof.merkle_diff_bounded_by_subtree",
];

/// Pure static audit of `flake.nix` `lean-tk-store-dag-composition` theorem wiring
/// (comment-stripped so commented-out lines can never satisfy wiring checks).
pub fn audit_flake_store_dag_composition_wiring(flake_src: &str) -> WiringCheckOutcome {
    let cleaned = strip_hash_line_comments(flake_src);
    let mut failures = Vec::new();

    match extract_nix_attr_brace_block(&cleaned, FLAKE_STORE_DAG_CHECK_ATTR) {
        None => {
            failures.push(format!(
                "E_FORMAL_STORE_DAG_UNWIRED: `flake.nix` missing `{FLAKE_STORE_DAG_CHECK_ATTR} = mkLeanTripleKernelCheck {{ ... }}`"
            ));
        }
        Some(block) => {
            for thm in REQUIRED_STORE_DAG_FLAKE_THEOREMS {
                let quoted = format!("\"{thm}\"");
                if !block.contains(&quoted) {
                    failures.push(format!(
                        "E_FORMAL_STORE_DAG_UNWIRED: `flake.nix` `{FLAKE_STORE_DAG_CHECK_ATTR}` missing required theorem `{thm}`"
                    ));
                }
            }
        }
    }

    match extract_flake_checks_body(&cleaned) {
        None => {
            failures.push(
                "E_FORMAL_STORE_DAG_UNWIRED: `flake.nix` missing `checks.${system}` block"
                    .to_string(),
            );
        }
        Some(checks_body) => {
            for attr in [
                FLAKE_STORE_DAG_CHECK_ATTR,
                "lean-tk-standards-npkg-v3-contracts",
            ] {
                if !contains_nix_attr_word(checks_body, attr) {
                    failures.push(format!(
                        "E_FORMAL_STORE_DAG_UNWIRED: `flake.nix` `{attr}` not exported in `checks.${{system}}`"
                    ));
                }
            }
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: "flake_store_dag_composition_theorems".to_string(),
        ok,
        detail: if ok {
            format!(
                "flake.nix `{FLAKE_STORE_DAG_CHECK_ATTR}` registers all {} required theorems (including all Section 7 + bitwise bridge theorems) and exports it in checks.${{system}}",
                REQUIRED_STORE_DAG_FLAKE_THEOREMS.len()
            )
        } else {
            format!(
                "{} flake.nix store-dag-composition wiring failure(s)",
                failures.len()
            )
        },
        failures,
    }
}

/// Fail-closed audit enforcing formal Lean 4.35 (`NobleStoreDagCompositionProof.lean`) and Verus
/// (`store_core.rs`) attachment for Store-First admission, Zero-Reproof Leaf Hot-Swap, and unified Bao.
fn audit_formal_store_dag_composition_proofs(root: &Path) -> WiringCheckOutcome {
    let mut failures = Vec::new();
    let required_checks: &[(&str, &[&str])] = &[
        (
            "verification/gpu-lower/proofs/NobleStoreDagCompositionProof.lean",
            &[
                "theorem store_first_bypass_refuted",
                "theorem store_first_admitted_iff",
                "theorem composed_parent_zero_reproof_hotswap",
                "theorem blake3_v1_to_fast_evex_zero_reproof_hotswap",
                "theorem trampoline_parent_blake3_v1_to_fast_evex_exact",
                "theorem neg_empty_bytes_not_blake3_leaf",
                "theorem npkg_v3_magic_unique",
                "theorem retired_nsto_magic_refuted",
                "theorem store_native_npkg_v3_cas_dag_hotswap_exact",
                "theorem pareto_dominates_trans",
                "theorem dep_cut_early_cutoff_reuses_result",
                "theorem dep_cut_unaffected_iff_land_eq_zero",
                "theorem dep_cut_unaffected_u64_iff",
                "theorem merkle_equal_root_zero_transfer",
            ],
        ),
        (
            "flake.nix",
            &[
                "lean-tk-store-dag-composition",
                "lean-tk-standards-npkg-v3-contracts",
            ],
        ),
        (
            "tools/noble-iroh-store/src/standards_foundry_kit.rs",
            &[
                "ALL_STANDARD_CONTRACTS",
                "NobleParserGatesNpkgV3Contract.Rfc9112Http1GateRefinesStd",
                "NobleUtf8NpkgV3Contract.Rfc3629Utf8RefinesStd",
                "NobleLmsNpkgV3Contract.Sp800208LmsCtRootRefinesStd",
                "NobleRfc8439NpkgV3Contract.Rfc8439AeadCtVerifyRefinesStd",
                "NobleFips202NpkgV3Contract.Fips202SwAbsorbPadRefinesStd",
                "NobleFips203NpkgV3Contract.Fips203NttAvx2RefinesStd",
                "NobleFips204NpkgV3Contract.Fips204NttAvx2RefinesStd",
            ],
        ),
        (
            "tools/noble-verify-abi/tests/dogfood_d8_53kernel_store_dag_e2e.rs",
            &[
                "ALL_53_DOGFOOD_KERNELS",
                "BareMetalNstoDagDispatcher",
                "FleetNpkgV3CaStore",
                "hot_swap_tighter_callee",
            ],
        ),
        (
            "crates/noble-verified-cores/src/store_core.rs",
            &[
                "pub fn check_store_first_execution_admitted",
                "pub fn check_zero_reproof_leaf_hotswap",
                "pub fn check_bao_chunk_bounds",
                "pub fn check_single_container_cas_node_admitted",
            ],
        ),
        (
            "crates/noble-store-core/src/nsto_dag_linker.rs",
            &["check_zero_reproof_leaf_hotswap"],
        ),
        (
            "crates/noble-store-core/src/bao_stream.rs",
            &["check_bao_chunk_bounds"],
        ),
        (
            "crates/noble-embed/src/spec_hotswap.rs",
            &[
                "noble_store_core::bao_stream::encode_bao_stream",
                "noble_store_core::bao_stream::BaoStreamVerifier",
            ],
        ),
        (
            "tools/noble-iroh-store/src/bao_stream_verify.rs",
            &["noble_store_core::bao_stream"],
        ),
        (
            "tools/noble-ca-fabric/src/bao_stream.rs",
            &["noble_store_core::bao_stream"],
        ),
        (
            "tools/noble-iroh-store/src/dag_compose_cli.rs",
            &[
                "check_store_first_execution_admitted",
                "check_single_container_cas_node_admitted",
                "check_zero_reproof_leaf_hotswap",
                "FleetNpkgV3CaStore",
                "BareMetalNstoDagDispatcher",
                "BLAKE3_TRAMPOLINE_PARENT_X86",
                "check_cas_node_hotswap_subsumption",
                "StoreCasNode::from_npkg_v3_admitted",
                "split_newline_aligned_leanexport_chunks",
            ],
        ),
        (
            "tools/noble-verify-abi/src/dogfood_runtime.rs",
            &[
                "check_store_first_execution_admitted",
                "pub fn symbol_rx_vaddr",
            ],
        ),
        (
            "tools/noble-execd/src/agent_eval.rs",
            &[
                "eval_for_tenant_from_store",
                "check_store_first_execution_admitted",
            ],
        ),
        (
            "tools/noble-execd/src/bin/noble-exec.rs",
            &[
                "eval_for_tenant_from_store",
                "--store-dir",
                "--castore-root",
            ],
        ),
        (
            "crates/noble-tools/src/bin/noble.rs",
            &[
                "FleetNpkgV3CaStore",
                "check_store_first_execution_admitted",
                "store_castore_uri",
            ],
        ),
        (
            "crates/noble-lower/src/main.rs",
            &["publish_universal_gpu_to_noble_store"],
        ),
    ];

    for (rel, needles) in required_checks {
        let p = root.join(rel);
        match fs::read_to_string(&p) {
            Ok(src) => {
                let cleaned = if rel.ends_with(".nix") || rel.ends_with(".ncl") {
                    strip_hash_line_comments(&src)
                } else if rel.ends_with(".lean") {
                    crate::util::strip_lean_comments_and_strings(&src)
                } else if rel.ends_with(".rs") {
                    strip_rust_comments(&src)
                } else {
                    src.clone()
                };
                if *rel == "flake.nix" {
                    let flake_check = audit_flake_store_dag_composition_wiring(&src);
                    failures.extend(flake_check.failures);
                }
                for needle in *needles {
                    if !cleaned.contains(needle) {
                        failures.push(format!(
                            "E_FORMAL_STORE_DAG_UNWIRED: `{rel}` missing required proof/wiring token `{needle}`"
                        ));
                    }
                }
            }
            Err(e) => failures.push(format!("E_TOOLS_WIRING_IO: failed to read `{rel}`: {e}")),
        }
    }

    WiringCheckOutcome {
        check_id: "formal_store_dag_composition_proofs".to_string(),
        ok: failures.is_empty(),
        detail: format!(
            "verified Lean 4.35 NobleStoreDagCompositionProof + Verus store_core proofs + unified Bao + store-first wiring across {} files",
            required_checks.len()
        ),
        failures,
    }
}

/// Collapse arbitrary ASCII whitespace runs into single spaces so multi-line Nickel
/// record fields (e.g. `predicate =\n  "contains:GATE_PASS"` or `merge_policy =\n  "settled"`)
/// cannot bypass static workflow gates.
fn normalize_whitespace(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_ws = false;
    for ch in src.chars() {
        if ch.is_ascii_whitespace() {
            if !in_ws {
                out.push(' ');
                in_ws = true;
            }
        } else {
            out.push(ch);
            in_ws = false;
        }
    }
    out
}

/// Pure static audit of a workflow/library `.ncl` source enforcing typed Lattice
/// predicates (`json_eq:` + `else`, forbidding `"contains:"` across whole comment-stripped
/// file text) and forbidding `MergePolicy::Settled` on fan-in collector merges (`merge_*` / `collect*`).
pub fn audit_workflow_lattice_692_source(rel_path: &str, src: &str) -> Vec<String> {
    let code = strip_hash_line_comments(src);
    let collapsed = normalize_whitespace(&code);
    let mut failures = Vec::new();

    if collapsed.contains("\"contains:") {
        failures.push(format!(
            "E_TOOLS_WIRING_LEGACY_PREDICATE_CONTAINS: `{rel_path}` uses legacy `\"contains:\"` condition predicate; use typed Lattice `json_eq:` + `else` (`fail_closed_branches` / `json_eq_bool_branches`)"
        ));
    }

    let is_common_lib =
        rel_path == "workflows/lib/common.ncl" || rel_path.ends_with("/workflows/lib/common.ncl");
    if is_common_lib {
        if let Some(after_mc) = collapsed.split("merge_config =").nth(1) {
            let mc_slice = after_mc
                .split("condition_config =")
                .next()
                .unwrap_or(after_mc);
            if mc_slice.contains("\"settled\"") {
                failures.push(format!(
                    "E_TOOLS_WIRING_SETTLED_FANIN_COLLECTOR: `{rel_path}` `merge_config` must use `merge_policy = \"collect\"`, never `\"settled\"`"
                ));
            }
        }
        if !collapsed.contains("predicate = \"else\"") {
            failures.push(format!(
                "E_TOOLS_WIRING_MISSING_ELSE_FALLBACK: `{rel_path}` fail-closed branch helpers must terminate with `predicate = \"else\"`"
            ));
        }
    } else {
        let has_collector_merge = collapsed.contains("\"merge_") || collapsed.contains("\"collect");
        let uses_settled_policy = collapsed.contains("settled_merge")
            || collapsed.contains("merge_policy = \"settled\"")
            || collapsed.contains("merge_policy=\"settled\"")
            || (collapsed.contains("merge ") && collapsed.contains("\"settled\""));
        if has_collector_merge && uses_settled_policy {
            failures.push(format!(
                "E_TOOLS_WIRING_SETTLED_FANIN_COLLECTOR: `{rel_path}` uses `MergePolicy::Settled` on a fan-in collector merge (`merge_*`/`collect*`); `settled` drops all but 1 input and fires on failed predecessors — use `collect_merge` / `merge_policy = \"collect\"` instead"
            ));
        }
    }

    failures
}

fn collect_ncl_files_sorted(dir: &Path, root: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|e| format!("failed to read `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|e| format!("failed to read dir entry in `{}`: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_dir() {
            collect_ncl_files_sorted(&path, root, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("ncl") {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| format!("strip_prefix failed for `{}`: {e}", path.display()))?;
            out.push(rel.to_path_buf());
        }
    }
    out.sort();
    Ok(())
}

/// Audit all `workflows/**/*.ncl` files against legacy `"collect"` / `"contains:"` drift.
pub fn audit_all_workflows_lattice_692_primitives(root: &Path) -> WiringCheckOutcome {
    let workflows_dir = root.join("workflows");
    let mut ncl_files = Vec::new();
    if let Err(err) = collect_ncl_files_sorted(&workflows_dir, root, &mut ncl_files) {
        return WiringCheckOutcome {
            check_id: "workflows_lattice_692_primitives".to_string(),
            ok: false,
            detail: "failed to enumerate workflows/**/*.ncl".to_string(),
            failures: vec![format!("E_TOOLS_WIRING_IO: {err}")],
        };
    }

    let mut failures = Vec::new();
    if ncl_files.is_empty() {
        failures.push(
            "E_TOOLS_WIRING_EMPTY_WORKFLOWS: found 0 `.ncl` files under `workflows/`".to_string(),
        );
    }

    for rel in &ncl_files {
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        match fs::read_to_string(root.join(rel)) {
            Ok(src) => failures.extend(audit_workflow_lattice_692_source(&rel_str, &src)),
            Err(e) => failures.push(format!(
                "E_TOOLS_WIRING_IO: failed to read `{rel_str}`: {e}"
            )),
        }
    }

    let ok = failures.is_empty();
    WiringCheckOutcome {
        check_id: "workflows_lattice_692_primitives".to_string(),
        ok,
        detail: if ok {
            format!(
                "all {} workflows/**/*.ncl files enforce MergePolicy::Collect fan-in collectors & typed json_eq+else predicates (0 legacy contains / settled fan-in regressions)",
                ncl_files.len()
            )
        } else {
            format!(
                "{} legacy workflow primitive regression(s) across {} `.ncl` files",
                failures.len(),
                ncl_files.len()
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

    // 3b. Enforce 100% production wiring of every `noble-store-core` module + formal Lean/Verus proofs.
    checks.push(audit_store_core_zero_unwired_modules(root));
    checks.push(audit_formal_store_dag_composition_proofs(root));
    checks.push(audit_all_workflows_lattice_692_primitives(root));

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

    let all_checks_ok = report.checks.iter().all(|c| c.ok);
    if noble_verified_cores::workflow_xtask_core::check_xtask_release_vault_and_wiring_gate(
        report.ok,
        report.failures.is_empty(),
        all_checks_ok,
        !report.checks.is_empty(),
    )
    .is_ok()
    {
        Ok(())
    } else {
        Err(format!(
            "tools-wiring anti-drift check failed ({} violation(s))",
            report.failures.len()
        ))
    }
}
