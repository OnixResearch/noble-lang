#![forbid(unsafe_code)]
//! Unified `noble-spec-dossier` CLI binary.

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{json, Value};

use noble_spec_dossier::canon::{
    blake3_domain, blake3_hex, canonicalize_json_str, parse_canon_json,
};
use noble_spec_dossier::dossier::{
    build_canonical_standard_dossier_artifact, render_spec_dossier_markdown, verify_dossier_file,
    verify_release_dossier_file, VerifyDossierOptions,
};
use noble_spec_dossier::spec_breaker::{
    audit_dossier_file, list_committed_dossiers, red_team_dossier_file,
    run_spec_breaker_self_test, BATCH_SCHEMA, TRUST_ROLE,
};
use noble_spec_dossier::standards::{verify_all_standards_in_library, StandardSpecId};

fn default_repo_root() -> PathBuf {
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn default_dossiers_dir(repo_root: &Path) -> PathBuf {
    repo_root.join("tools/noble-spec-dossier/dossiers")
}

fn default_standards_dir(repo_root: &Path) -> PathBuf {
    repo_root.join("tools/noble-spec-dossier/standards")
}

fn print_usage() {
    eprintln!(
        "usage: noble-spec-dossier <subcommand> [options]\n\
         \n\
         Subcommands:\n\
           verify             --dossier <FILE> [--approval <FILE>] [--repo-root <DIR>] [--allow-legacy-v1] [--release] [--json]\n\
           verify-all         [--dossiers-dir <DIR>] [--repo-root <DIR>] [--allow-legacy-v1] [--json]\n\
           verify-standards   [--standards-dir <DIR>] [--repo-root <DIR>] [--json]\n\
           generate-standards [--standards-dir <DIR>] [--repo-root <DIR>]\n\
           canon              (--input <FILE> | --stdin) [--domain <DOMAIN>]\n\
           spec-breaker       (--dossier <FILE> [--red-team] [--fail-on-exploit] [--max-score <0..100>] | --all | --self-test) [--dossiers-dir <DIR>] [--json]\n\
           render-md          --dossier <FILE>"
    );
}

fn next_flag_value(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    match args.get(*idx) {
        Some(v) if !v.starts_with("--") => Ok(v.clone()),
        _ => Err(format!("{flag} requires a value")),
    }
}

fn cmd_verify(args: &[String]) -> ExitCode {
    let mut dossier_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut repo_root = default_repo_root();
    let mut allow_legacy_v1 = false;
    let mut release_profile = false;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--dossier" {
            match next_flag_value(args, &mut i, "--dossier") {
                Ok(v) => dossier_path = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--dossier=") {
            dossier_path = Some(PathBuf::from(v));
        } else if a == "--approval" {
            match next_flag_value(args, &mut i, "--approval") {
                Ok(v) => approval_path = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--approval=") {
            approval_path = Some(PathBuf::from(v));
        } else if a == "--repo-root" {
            match next_flag_value(args, &mut i, "--repo-root") {
                Ok(v) => repo_root = PathBuf::from(v),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--repo-root=") {
            repo_root = PathBuf::from(v);
        } else if a == "--allow-legacy-v1" {
            allow_legacy_v1 = true;
        } else if a == "--release" {
            release_profile = true;
        } else if a == "--json" {
            // JSON output is always emitted cleanly on stdout
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let Some(path) = dossier_path else {
        eprintln!(
            "{}",
            json!({ "error_code": "E_USAGE", "error": "verify requires --dossier <FILE>" })
        );
        return ExitCode::from(2);
    };

    let approval_val: Option<Value> = if let Some(ref ap) = approval_path {
        let raw = match fs::read_to_string(ap) {
            Ok(s) => s,
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_IO", "error": format!("Failed to read approval `{}`: {e}", ap.display()) })
                );
                return ExitCode::from(2);
            }
        };
        match parse_canon_json(&raw) {
            Ok(c) => Some(c.to_serde_value()),
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": e.code.as_str(), "error": e.message })
                );
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let opts = VerifyDossierOptions {
        repo_root: &repo_root,
        allow_legacy_v1,
        approval_record: approval_val.as_ref(),
    };

    let result = if release_profile {
        verify_release_dossier_file(&path, &opts)
    } else {
        verify_dossier_file(&path, &opts)
    };
    match result {
        Ok(verified) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": true,
                    "verified": verified,
                }))
                .unwrap_or_default()
            );
            ExitCode::SUCCESS
        }
        Err(failure) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": false,
                    "failure": failure,
                }))
                .unwrap_or_default()
            );
            ExitCode::from(1)
        }
    }
}

fn collect_all_dossier_files(dossiers_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut paths = list_committed_dossiers(dossiers_dir)?;
    for sub in ["asn1_der_parse", "cbor_canon_parse"] {
        let candidate = dossiers_dir.join(sub).join("dossier.json");
        if candidate.is_file() {
            paths.push(candidate);
        }
    }
    paths.sort();
    Ok(paths)
}

fn cmd_verify_all(args: &[String]) -> ExitCode {
    let mut repo_root = default_repo_root();
    let mut dossiers_dir: Option<PathBuf> = None;
    let mut allow_legacy_v1 = false;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--repo-root" {
            match next_flag_value(args, &mut i, "--repo-root") {
                Ok(v) => repo_root = PathBuf::from(v),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--repo-root=") {
            repo_root = PathBuf::from(v);
        } else if a == "--dossiers-dir" {
            match next_flag_value(args, &mut i, "--dossiers-dir") {
                Ok(v) => dossiers_dir = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--dossiers-dir=") {
            dossiers_dir = Some(PathBuf::from(v));
        } else if a == "--allow-legacy-v1" {
            allow_legacy_v1 = true;
        } else if a == "--json" {
            // always JSON
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let dir = dossiers_dir.unwrap_or_else(|| default_dossiers_dir(&repo_root));
    let files = match collect_all_dossier_files(&dir) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{}", json!({ "error_code": "E_IO", "error": e }));
            return ExitCode::from(2);
        }
    };

    let opts = VerifyDossierOptions {
        repo_root: &repo_root,
        allow_legacy_v1,
        approval_record: None,
    };

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut entries = Vec::with_capacity(files.len());

    for file in &files {
        let rel = file
            .strip_prefix(&repo_root)
            .unwrap_or(file)
            .display()
            .to_string();
        match verify_dossier_file(file, &opts) {
            Ok(v) => {
                passed += 1;
                entries.push(json!({
                    "dossier": rel,
                    "ok": true,
                    "spec_id": v.spec_id(),
                    "contract_id": v.contract_id(),
                    "dossier_blake3": v.dossier_blake3(),
                    "spec_binding_kind": v.spec_binding_kind(),
                    "human_approved": v.human_approved(),
                }));
            }
            Err(f) => {
                failed += 1;
                entries.push(json!({
                    "dossier": rel,
                    "ok": false,
                    "code": f.code,
                    "message": f.diagnostic.message,
                }));
            }
        }
    }

    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "ok": failed == 0,
            "total": files.len(),
            "passed": passed,
            "failed": failed,
            "results": entries,
        }))
        .unwrap_or_default()
    );

    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn cmd_canon(args: &[String]) -> ExitCode {
    let mut input_path: Option<PathBuf> = None;
    let mut use_stdin = false;
    let mut domain: Option<String> = None;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--input" {
            match next_flag_value(args, &mut i, "--input") {
                Ok(v) => input_path = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--input=") {
            input_path = Some(PathBuf::from(v));
        } else if a == "--stdin" {
            use_stdin = true;
        } else if a == "--domain" {
            match next_flag_value(args, &mut i, "--domain") {
                Ok(v) => domain = Some(v),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--domain=") {
            domain = Some(v.to_string());
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let raw = if use_stdin {
        let mut buf = String::new();
        if let Err(e) = io::stdin().read_to_string(&mut buf) {
            eprintln!("{}", json!({ "error_code": "E_IO", "error": e.to_string() }));
            return ExitCode::from(2);
        }
        buf
    } else if let Some(path) = input_path {
        match fs::read_to_string(&path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_IO", "error": format!("Failed reading `{}`: {e}", path.display()) })
                );
                return ExitCode::from(2);
            }
        }
    } else {
        eprintln!(
            "{}",
            json!({ "error_code": "E_USAGE", "error": "canon requires --input <FILE> or --stdin" })
        );
        return ExitCode::from(2);
    };

    let canon = match canonicalize_json_str(&raw) {
        Ok(c) => c,
        Err(err) => {
            eprintln!(
                "{}",
                json!({ "error_code": err.code.as_str(), "error": err.message })
            );
            return ExitCode::from(1);
        }
    };

    let raw_b3 = blake3_hex(canon.as_bytes());
    let domain_b3 = match domain {
        Some(ref dom) => match blake3_domain(dom, canon.as_bytes()) {
            Ok(h) => Some(h),
            Err(err) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": err.code.as_str(), "error": err.message })
                );
                return ExitCode::from(1);
            }
        },
        None => None,
    };

    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "canonical_json": canon,
            "raw_blake3": raw_b3,
            "domain": domain,
            "domain_blake3": domain_b3,
        }))
        .unwrap_or_default()
    );
    ExitCode::SUCCESS
}

fn cmd_spec_breaker(args: &[String]) -> ExitCode {
    let mut dossier: Option<PathBuf> = None;
    let mut all = false;
    let mut self_test = false;
    let mut red_team = false;
    let mut fail_on_exploit = true;
    let mut max_score: Option<u32> = None;
    let mut dossiers_dir: Option<PathBuf> = None;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--json" {
            // always JSON
        } else if a == "--all" {
            all = true;
        } else if a == "--self-test" {
            self_test = true;
        } else if a == "--red-team" {
            red_team = true;
        } else if a == "--fail-on-exploit" {
            fail_on_exploit = true;
        } else if a == "--no-fail-on-exploit" {
            fail_on_exploit = false;
        } else if a == "--dossier" {
            match next_flag_value(args, &mut i, "--dossier") {
                Ok(v) => dossier = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!(
                        "{}",
                        json!({ "error_code": "E_SPEC_BREAKER_USAGE", "error": e })
                    );
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--dossier=") {
            dossier = Some(PathBuf::from(v));
        } else if a == "--dossiers-dir" {
            match next_flag_value(args, &mut i, "--dossiers-dir") {
                Ok(v) => dossiers_dir = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!(
                        "{}",
                        json!({ "error_code": "E_SPEC_BREAKER_USAGE", "error": e })
                    );
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--dossiers-dir=") {
            dossiers_dir = Some(PathBuf::from(v));
        } else if a == "--max-score" {
            match next_flag_value(args, &mut i, "--max-score")
                .and_then(|v| v.parse::<u32>().map_err(|_| "--max-score must be integer 0..100".to_string()))
            {
                Ok(n) if n <= 100 => max_score = Some(n),
                _ => {
                    eprintln!(
                        "{}",
                        json!({ "error_code": "E_SPEC_BREAKER_USAGE", "error": "--max-score must be integer 0..100" })
                    );
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--max-score=") {
            match v.parse::<u32>() {
                Ok(n) if n <= 100 => max_score = Some(n),
                _ => {
                    eprintln!(
                        "{}",
                        json!({ "error_code": "E_SPEC_BREAKER_USAGE", "error": "--max-score must be integer 0..100" })
                    );
                    return ExitCode::from(2);
                }
            }
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_SPEC_BREAKER_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let dir = dossiers_dir.unwrap_or_else(|| default_dossiers_dir(&default_repo_root()));

    if self_test {
        return match run_spec_breaker_self_test(&dir, true) {
            Ok(summary) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&summary).unwrap_or_default()
                );
                if summary.passed {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_SPEC_BREAKER_FATAL", "error": e })
                );
                ExitCode::from(2)
            }
        };
    }

    if red_team {
        let Some(path) = dossier else {
            eprintln!(
                "{}",
                json!({
                    "error_code": "E_SPEC_BREAKER_USAGE",
                    "error": "usage: noble-spec-dossier spec-breaker --dossier <FILE.json> --red-team [--fail-on-exploit] [--json]",
                })
            );
            return ExitCode::from(2);
        };
        return match red_team_dossier_file(&path) {
            Ok(report) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
                if fail_on_exploit && report.surviving_exploits_count > 0 {
                    ExitCode::from(1)
                } else {
                    ExitCode::SUCCESS
                }
            }
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_SPEC_BREAKER_FATAL", "error": e })
                );
                ExitCode::from(2)
            }
        };
    }

    if all {
        let files = match list_committed_dossiers(&dir) {
            Ok(f) => f,
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_SPEC_BREAKER_FATAL", "error": e })
                );
                return ExitCode::from(2);
            }
        };
        let mut reports = Vec::with_capacity(files.len());
        for f in &files {
            match audit_dossier_file(f) {
                Ok(r) => reports.push(r),
                Err(e) => {
                    eprintln!(
                        "{}",
                        json!({ "error_code": "E_SPEC_BREAKER_FATAL", "error": e })
                    );
                    return ExitCode::from(2);
                }
            }
        }
        let all_integrity = reports.iter().all(|r| r.integrity_verified);
        let total_blocking: usize = reports.iter().map(|r| r.blocking_findings_count).sum();
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "schema": BATCH_SCHEMA,
                "trust_role": TRUST_ROLE,
                "dossiers_audited": reports.len(),
                "all_integrity_verified": all_integrity,
                "total_blocking_findings": total_blocking,
                "reports": reports,
            }))
            .unwrap_or_default()
        );
        return if all_integrity && total_blocking == 0 {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let Some(path) = dossier else {
        eprintln!(
            "{}",
            json!({
                "error_code": "E_SPEC_BREAKER_USAGE",
                "error": "usage: noble-spec-dossier spec-breaker (--dossier <FILE.json> [--red-team] | --all | --self-test) [--json] [--max-score <0..100>]",
            })
        );
        return ExitCode::from(2);
    };

    match audit_dossier_file(&path) {
        Ok(report) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).unwrap_or_default()
            );
            let over_budget = max_score.is_some_and(|m| report.vulnerability_score > m);
            if !report.integrity_verified || report.blocking_findings_count > 0 || over_budget {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!(
                "{}",
                json!({ "error_code": "E_SPEC_BREAKER_FATAL", "error": e })
            );
            ExitCode::from(2)
        }
    }
}

fn cmd_render_md(args: &[String]) -> ExitCode {
    let mut dossier: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        let a = &args[i];
        if a == "--dossier" {
            match next_flag_value(args, &mut i, "--dossier") {
                Ok(v) => dossier = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--dossier=") {
            dossier = Some(PathBuf::from(v));
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let Some(path) = dossier else {
        eprintln!(
            "{}",
            json!({ "error_code": "E_USAGE", "error": "render-md requires --dossier <FILE>" })
        );
        return ExitCode::from(2);
    };

    let raw = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{}", json!({ "error_code": "E_IO", "error": e.to_string() }));
            return ExitCode::from(2);
        }
    };
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("{}", json!({ "error_code": "E_JSON", "error": e.to_string() }));
            return ExitCode::from(1);
        }
    };
    println!("{}", render_spec_dossier_markdown(&parsed));
    ExitCode::SUCCESS
}

fn cmd_verify_standards(args: &[String]) -> ExitCode {
    let mut repo_root = default_repo_root();
    let mut standards_dir: Option<PathBuf> = None;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--repo-root" {
            match next_flag_value(args, &mut i, "--repo-root") {
                Ok(v) => repo_root = PathBuf::from(v),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--repo-root=") {
            repo_root = PathBuf::from(v);
        } else if a == "--standards-dir" {
            match next_flag_value(args, &mut i, "--standards-dir") {
                Ok(v) => standards_dir = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--standards-dir=") {
            standards_dir = Some(PathBuf::from(v));
        } else if a == "--json" {
            // always JSON
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let bindings = match verify_all_standards_in_library(&repo_root) {
        Ok(b) => b,
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": false,
                    "error_code": err.code,
                    "error": err.message,
                }))
                .unwrap_or_default()
            );
            return ExitCode::from(1);
        }
    };

    let dir = standards_dir.unwrap_or_else(|| default_standards_dir(&repo_root));
    let opts = VerifyDossierOptions {
        repo_root: &repo_root,
        allow_legacy_v1: false,
        approval_record: None,
    };

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut results = Vec::with_capacity(StandardSpecId::ALL.len());

    for &std_id in StandardSpecId::ALL {
        let path = dir.join(std_id.default_dossier_filename());
        let rel = path
            .strip_prefix(&repo_root)
            .unwrap_or(&path)
            .display()
            .to_string();
        match verify_release_dossier_file(&path, &opts) {
            Ok(v) => {
                passed += 1;
                results.push(json!({
                    "standard_id": std_id.as_str(),
                    "dossier": rel,
                    "ok": true,
                    "spec_id": v.spec_id(),
                    "dossier_blake3": v.dossier_blake3(),
                    "standard_spec_binding": v.standard_spec_binding(),
                }));
            }
            Err(f) => {
                failed += 1;
                results.push(json!({
                    "standard_id": std_id.as_str(),
                    "dossier": rel,
                    "ok": false,
                    "code": f.code,
                    "message": f.diagnostic.message,
                }));
            }
        }
    }

    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "ok": failed == 0,
            "standards_in_library": bindings.len(),
            "passed": passed,
            "failed": failed,
            "results": results,
        }))
        .unwrap_or_default()
    );

    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn cmd_generate_standards(args: &[String]) -> ExitCode {
    let mut repo_root = default_repo_root();
    let mut standards_dir: Option<PathBuf> = None;
    let mut i = 0usize;

    while i < args.len() {
        let a = &args[i];
        if a == "--repo-root" {
            match next_flag_value(args, &mut i, "--repo-root") {
                Ok(v) => repo_root = PathBuf::from(v),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--repo-root=") {
            repo_root = PathBuf::from(v);
        } else if a == "--standards-dir" {
            match next_flag_value(args, &mut i, "--standards-dir") {
                Ok(v) => standards_dir = Some(PathBuf::from(v)),
                Err(e) => {
                    eprintln!("{}", json!({ "error_code": "E_USAGE", "error": e }));
                    return ExitCode::from(2);
                }
            }
        } else if let Some(v) = a.strip_prefix("--standards-dir=") {
            standards_dir = Some(PathBuf::from(v));
        } else {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown argument: {a}") })
            );
            return ExitCode::from(2);
        }
        i += 1;
    }

    let dir = standards_dir.unwrap_or_else(|| default_standards_dir(&repo_root));
    if let Err(e) = fs::create_dir_all(&dir) {
        eprintln!(
            "{}",
            json!({ "error_code": "E_IO", "error": format!("Failed creating `{}`: {e}", dir.display()) })
        );
        return ExitCode::from(2);
    }

    let opts = VerifyDossierOptions {
        repo_root: &repo_root,
        allow_legacy_v1: false,
        approval_record: None,
    };
    let mut generated = Vec::with_capacity(StandardSpecId::ALL.len());

    for &std_id in StandardSpecId::ALL {
        let artifact = match build_canonical_standard_dossier_artifact(std_id, &repo_root) {
            Ok(a) => a,
            Err(e) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": "E_DOSSIER_STANDARD_SPEC_UNPROVED", "standard_id": std_id.as_str(), "error": e })
                );
                return ExitCode::from(1);
            }
        };
        let path = dir.join(std_id.default_dossier_filename());
        let pretty = match serde_json::to_string_pretty(&artifact) {
            Ok(s) => format!("{s}\n"),
            Err(e) => {
                eprintln!("{}", json!({ "error_code": "E_JSON", "error": e.to_string() }));
                return ExitCode::from(1);
            }
        };
        if let Err(e) = fs::write(&path, pretty) {
            eprintln!(
                "{}",
                json!({ "error_code": "E_IO", "error": format!("Failed writing `{}`: {e}", path.display()) })
            );
            return ExitCode::from(2);
        }
        match verify_release_dossier_file(&path, &opts) {
            Ok(v) => generated.push(json!({
                "standard_id": std_id.as_str(),
                "file": path.strip_prefix(&repo_root).unwrap_or(&path).display().to_string(),
                "spec_id": v.spec_id(),
                "dossier_blake3": v.dossier_blake3(),
                "standard_spec_theorem": v.standard_spec_binding().map(|b| b.standard_spec_theorem()),
            })),
            Err(f) => {
                eprintln!(
                    "{}",
                    json!({ "error_code": f.code, "standard_id": std_id.as_str(), "error": f.diagnostic.message })
                );
                return ExitCode::from(1);
            }
        }
    }

    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "ok": true,
            "generated_count": generated.len(),
            "standards": generated,
        }))
        .unwrap_or_default()
    );
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(sub) = args.first().map(String::as_str) else {
        print_usage();
        return ExitCode::from(2);
    };
    match sub {
        "verify" => cmd_verify(&args[1..]),
        "verify-all" => cmd_verify_all(&args[1..]),
        "verify-standards" => cmd_verify_standards(&args[1..]),
        "generate-standards" => cmd_generate_standards(&args[1..]),
        "canon" => cmd_canon(&args[1..]),
        "spec-breaker" => cmd_spec_breaker(&args[1..]),
        "render-md" => cmd_render_md(&args[1..]),
        "--help" | "-h" | "help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        other => {
            eprintln!(
                "{}",
                json!({ "error_code": "E_USAGE", "error": format!("Unknown subcommand: {other}") })
            );
            print_usage();
            ExitCode::from(2)
        }
    }
}
