#![forbid(unsafe_code)]
//! Unified `noble-spec-dossier` CLI binary.

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Serialize;
use serde_json::{json, Value};

use noble_spec_dossier::canon::{
    blake3_domain, blake3_hex, canonicalize_json_str, parse_canon_json,
};
use noble_spec_dossier::dossier::{
    build_canonical_standard_dossier_artifact, render_spec_dossier_markdown, verify_dossier_file,
    verify_release_dossier_file, VerifyDossierOptions,
};
use noble_spec_dossier::spec_breaker::{
    audit_dossier_file, list_committed_dossiers, red_team_dossier_file, run_spec_breaker_self_test,
    BATCH_SCHEMA, TRUST_ROLE,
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

fn fail_json(code: &str, msg: impl AsRef<str>, exit: u8) -> ExitCode {
    eprintln!("{}", json!({ "error_code": code, "error": msg.as_ref() }));
    ExitCode::from(exit)
}

struct CliFailure {
    code: String,
    message: String,
    exit: u8,
}

impl CliFailure {
    fn new(code: impl Into<String>, message: impl Into<String>, exit: u8) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            exit,
        }
    }

    fn usage(message: impl Into<String>) -> Self {
        Self::new("E_USAGE", message, 2)
    }

    fn io(message: impl Into<String>) -> Self {
        Self::new("E_IO", message, 2)
    }
}

fn finish_cmd(res: Result<ExitCode, CliFailure>) -> ExitCode {
    match res {
        Ok(code) => code,
        Err(err) => fail_json(&err.code, err.message, err.exit),
    }
}

fn print_pretty_json<T: Serialize>(value: &T) {
    println!(
        "{}",
        serde_json::to_string_pretty(value).unwrap_or_default()
    );
}

struct ArgParser<'a> {
    args: &'a [String],
    idx: usize,
}

impl<'a> ArgParser<'a> {
    fn new(args: &'a [String]) -> Self {
        Self { args, idx: 0 }
    }

    fn next_flag(&mut self) -> Option<(&'a str, &'a str, Option<&'a str>)> {
        let raw = self.args.get(self.idx)?.as_str();
        self.idx += 1;
        let (key, inline) = match raw.split_once('=') {
            Some((k, v)) => (k, Some(v)),
            None => (raw, None),
        };
        Some((raw, key, inline))
    }

    fn take_value(&mut self, flag: &str, inline: Option<&'a str>) -> Result<&'a str, String> {
        if let Some(v) = inline {
            return Ok(v);
        }
        match self.args.get(self.idx).map(String::as_str) {
            Some(v) if !v.starts_with("--") => {
                self.idx += 1;
                Ok(v)
            }
            _ => Err(format!("{flag} requires a value")),
        }
    }

    fn take_path(&mut self, flag: &str, inline: Option<&'a str>) -> Result<PathBuf, String> {
        self.take_value(flag, inline).map(PathBuf::from)
    }
}

struct VerifyCliArgs {
    dossier_path: PathBuf,
    approval_path: Option<PathBuf>,
    repo_root: PathBuf,
    allow_legacy_v1: bool,
    release_profile: bool,
}

fn parse_verify_args(args: &[String]) -> Result<VerifyCliArgs, String> {
    let mut dossier_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut repo_root = default_repo_root();
    let mut allow_legacy_v1 = false;
    let mut release_profile = false;
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--dossier", v) => dossier_path = Some(parser.take_path("--dossier", v)?),
            ("--approval", v) => approval_path = Some(parser.take_path("--approval", v)?),
            ("--repo-root", v) => repo_root = parser.take_path("--repo-root", v)?,
            ("--allow-legacy-v1", None) => allow_legacy_v1 = true,
            ("--release", None) => release_profile = true,
            ("--json", None) => {}
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    let dossier_path =
        dossier_path.ok_or_else(|| "verify requires --dossier <FILE>".to_string())?;
    Ok(VerifyCliArgs {
        dossier_path,
        approval_path,
        repo_root,
        allow_legacy_v1,
        release_profile,
    })
}

fn cmd_verify(args: &[String]) -> Result<ExitCode, CliFailure> {
    let parsed = parse_verify_args(args).map_err(CliFailure::usage)?;

    let approval_val: Option<Value> = if let Some(ref ap) = parsed.approval_path {
        let raw = fs::read_to_string(ap).map_err(|e| {
            CliFailure::io(format!("Failed to read approval `{}`: {e}", ap.display()))
        })?;
        let canon =
            parse_canon_json(&raw).map_err(|e| CliFailure::new(e.code.as_str(), e.message, 1))?;
        Some(canon.to_serde_value())
    } else {
        None
    };

    let opts = VerifyDossierOptions {
        repo_root: &parsed.repo_root,
        allow_legacy_v1: parsed.allow_legacy_v1,
        approval_record: approval_val.as_ref(),
    };

    let result = if parsed.release_profile {
        verify_release_dossier_file(&parsed.dossier_path, &opts)
    } else {
        verify_dossier_file(&parsed.dossier_path, &opts)
    };
    match result {
        Ok(verified) => {
            print_pretty_json(&json!({ "ok": true, "verified": verified }));
            Ok(ExitCode::SUCCESS)
        }
        Err(failure) => {
            print_pretty_json(&json!({ "ok": false, "failure": failure }));
            Ok(ExitCode::from(1))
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

struct VerifyAllCliArgs {
    repo_root: PathBuf,
    dossiers_dir: Option<PathBuf>,
    allow_legacy_v1: bool,
}

fn parse_verify_all_args(args: &[String]) -> Result<VerifyAllCliArgs, String> {
    let mut repo_root = default_repo_root();
    let mut dossiers_dir: Option<PathBuf> = None;
    let mut allow_legacy_v1 = false;
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--repo-root", v) => repo_root = parser.take_path("--repo-root", v)?,
            ("--dossiers-dir", v) => dossiers_dir = Some(parser.take_path("--dossiers-dir", v)?),
            ("--allow-legacy-v1", None) => allow_legacy_v1 = true,
            ("--json", None) => {}
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    Ok(VerifyAllCliArgs {
        repo_root,
        dossiers_dir,
        allow_legacy_v1,
    })
}

fn cmd_verify_all(args: &[String]) -> Result<ExitCode, CliFailure> {
    let parsed = parse_verify_all_args(args).map_err(CliFailure::usage)?;

    let dir = parsed
        .dossiers_dir
        .unwrap_or_else(|| default_dossiers_dir(&parsed.repo_root));
    let files = collect_all_dossier_files(&dir).map_err(CliFailure::io)?;

    let opts = VerifyDossierOptions {
        repo_root: &parsed.repo_root,
        allow_legacy_v1: parsed.allow_legacy_v1,
        approval_record: None,
    };

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut entries = Vec::with_capacity(files.len());

    for file in &files {
        let rel = file
            .strip_prefix(&parsed.repo_root)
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

    print_pretty_json(&json!({
        "ok": failed == 0,
        "total": files.len(),
        "passed": passed,
        "failed": failed,
        "results": entries,
    }));

    Ok(if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

struct CanonCliArgs {
    input_path: Option<PathBuf>,
    use_stdin: bool,
    domain: Option<String>,
}

fn parse_canon_args(args: &[String]) -> Result<CanonCliArgs, String> {
    let mut input_path: Option<PathBuf> = None;
    let mut use_stdin = false;
    let mut domain: Option<String> = None;
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--input", v) => input_path = Some(parser.take_path("--input", v)?),
            ("--stdin", None) => use_stdin = true,
            ("--domain", v) => domain = Some(parser.take_value("--domain", v)?.to_string()),
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    if !use_stdin && input_path.is_none() {
        return Err("canon requires --input <FILE> or --stdin".to_string());
    }
    Ok(CanonCliArgs {
        input_path,
        use_stdin,
        domain,
    })
}

fn cmd_canon(args: &[String]) -> Result<ExitCode, CliFailure> {
    let parsed = parse_canon_args(args).map_err(CliFailure::usage)?;

    let raw = if parsed.use_stdin {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| CliFailure::io(e.to_string()))?;
        buf
    } else if let Some(path) = parsed.input_path {
        fs::read_to_string(&path)
            .map_err(|e| CliFailure::io(format!("Failed reading `{}`: {e}", path.display())))?
    } else {
        return Err(CliFailure::usage(
            "canon requires --input <FILE> or --stdin",
        ));
    };

    let canon = canonicalize_json_str(&raw)
        .map_err(|err| CliFailure::new(err.code.as_str(), err.message, 1))?;

    let raw_b3 = blake3_hex(canon.as_bytes());
    let domain_b3 = match parsed.domain {
        Some(ref dom) => Some(
            blake3_domain(dom, canon.as_bytes())
                .map_err(|err| CliFailure::new(err.code.as_str(), err.message, 1))?,
        ),
        None => None,
    };

    print_pretty_json(&json!({
        "canonical_json": canon,
        "raw_blake3": raw_b3,
        "domain": parsed.domain,
        "domain_blake3": domain_b3,
    }));
    Ok(ExitCode::SUCCESS)
}

struct SpecBreakerCliArgs {
    dossier: Option<PathBuf>,
    all: bool,
    self_test: bool,
    red_team: bool,
    fail_on_exploit: bool,
    max_score: Option<u32>,
    dossiers_dir: Option<PathBuf>,
}

fn parse_spec_breaker_args(args: &[String]) -> Result<SpecBreakerCliArgs, String> {
    let mut out = SpecBreakerCliArgs {
        dossier: None,
        all: false,
        self_test: false,
        red_team: false,
        fail_on_exploit: true,
        max_score: None,
        dossiers_dir: None,
    };
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--json", None) => {}
            ("--all", None) => out.all = true,
            ("--self-test", None) => out.self_test = true,
            ("--red-team", None) => out.red_team = true,
            ("--fail-on-exploit", None) => out.fail_on_exploit = true,
            ("--no-fail-on-exploit", None) => out.fail_on_exploit = false,
            ("--dossier", v) => out.dossier = Some(parser.take_path("--dossier", v)?),
            ("--dossiers-dir", v) => {
                out.dossiers_dir = Some(parser.take_path("--dossiers-dir", v)?);
            }
            ("--max-score", v) => {
                let raw_score = parser
                    .take_value("--max-score", v)
                    .map_err(|_| "--max-score must be integer 0..100".to_string())?;
                match raw_score.parse::<u32>() {
                    Ok(n) if n <= 100 => out.max_score = Some(n),
                    _ => return Err("--max-score must be integer 0..100".to_string()),
                }
            }
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    Ok(out)
}

fn cmd_spec_breaker(args: &[String]) -> Result<ExitCode, CliFailure> {
    let parsed =
        parse_spec_breaker_args(args).map_err(|e| CliFailure::new("E_SPEC_BREAKER_USAGE", e, 2))?;
    let sb_fatal = |e: String| CliFailure::new("E_SPEC_BREAKER_FATAL", e, 2);

    let dir = parsed
        .dossiers_dir
        .unwrap_or_else(|| default_dossiers_dir(&default_repo_root()));

    if parsed.self_test {
        let summary = run_spec_breaker_self_test(&dir, true).map_err(sb_fatal)?;
        print_pretty_json(&summary);
        return Ok(if summary.passed {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        });
    }

    if parsed.red_team {
        let path = parsed.dossier.ok_or_else(|| {
            CliFailure::new(
                "E_SPEC_BREAKER_USAGE",
                "usage: noble-spec-dossier spec-breaker --dossier <FILE.json> --red-team [--fail-on-exploit] [--json]",
                2,
            )
        })?;
        let report = red_team_dossier_file(&path).map_err(sb_fatal)?;
        print_pretty_json(&report);
        return Ok(
            if parsed.fail_on_exploit && report.surviving_exploits_count > 0 {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            },
        );
    }

    if parsed.all {
        let files = list_committed_dossiers(&dir).map_err(sb_fatal)?;
        let mut reports = Vec::with_capacity(files.len());
        for f in &files {
            reports.push(audit_dossier_file(f).map_err(sb_fatal)?);
        }
        let all_integrity = reports.iter().all(|r| r.integrity_verified);
        let total_blocking: usize = reports.iter().map(|r| r.blocking_findings_count).sum();
        print_pretty_json(&json!({
            "schema": BATCH_SCHEMA,
            "trust_role": TRUST_ROLE,
            "dossiers_audited": reports.len(),
            "all_integrity_verified": all_integrity,
            "total_blocking_findings": total_blocking,
            "reports": reports,
        }));
        return Ok(if all_integrity && total_blocking == 0 {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        });
    }

    let path = parsed.dossier.ok_or_else(|| {
        CliFailure::new(
            "E_SPEC_BREAKER_USAGE",
            "usage: noble-spec-dossier spec-breaker (--dossier <FILE.json> [--red-team] | --all | --self-test) [--json] [--max-score <0..100>]",
            2,
        )
    })?;

    let report = audit_dossier_file(&path).map_err(sb_fatal)?;
    print_pretty_json(&report);
    let over_budget = parsed
        .max_score
        .is_some_and(|m| report.vulnerability_score > m);
    Ok(
        if !report.integrity_verified || report.blocking_findings_count > 0 || over_budget {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        },
    )
}

fn parse_render_md_args(args: &[String]) -> Result<PathBuf, String> {
    let mut dossier: Option<PathBuf> = None;
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--dossier", v) => dossier = Some(parser.take_path("--dossier", v)?),
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    dossier.ok_or_else(|| "render-md requires --dossier <FILE>".to_string())
}

fn cmd_render_md(args: &[String]) -> Result<ExitCode, CliFailure> {
    let path = parse_render_md_args(args).map_err(CliFailure::usage)?;
    let raw = fs::read_to_string(&path).map_err(|e| CliFailure::io(e.to_string()))?;
    let parsed: Value =
        serde_json::from_str(&raw).map_err(|e| CliFailure::new("E_JSON", e.to_string(), 1))?;
    println!("{}", render_spec_dossier_markdown(&parsed));
    Ok(ExitCode::SUCCESS)
}

fn parse_standards_args(
    args: &[String],
    allow_json_flag: bool,
) -> Result<(PathBuf, Option<PathBuf>), String> {
    let mut repo_root = default_repo_root();
    let mut standards_dir: Option<PathBuf> = None;
    let mut parser = ArgParser::new(args);

    while let Some((raw, key, inline)) = parser.next_flag() {
        match (key, inline) {
            ("--repo-root", v) => repo_root = parser.take_path("--repo-root", v)?,
            ("--standards-dir", v) => {
                standards_dir = Some(parser.take_path("--standards-dir", v)?);
            }
            ("--json", None) if allow_json_flag => {}
            _ => return Err(format!("Unknown argument: {raw}")),
        }
    }

    Ok((repo_root, standards_dir))
}

fn cmd_verify_standards(args: &[String]) -> Result<ExitCode, CliFailure> {
    let (repo_root, standards_dir) = parse_standards_args(args, true).map_err(CliFailure::usage)?;

    let bindings = match verify_all_standards_in_library(&repo_root) {
        Ok(b) => b,
        Err(err) => {
            print_pretty_json(&json!({
                "ok": false,
                "error_code": err.code,
                "error": err.message,
            }));
            return Ok(ExitCode::from(1));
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

    print_pretty_json(&json!({
        "ok": failed == 0,
        "standards_in_library": bindings.len(),
        "passed": passed,
        "failed": failed,
        "results": results,
    }));

    Ok(if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

fn cmd_generate_standards(args: &[String]) -> Result<ExitCode, CliFailure> {
    let (repo_root, standards_dir) =
        parse_standards_args(args, false).map_err(CliFailure::usage)?;

    let dir = standards_dir.unwrap_or_else(|| default_standards_dir(&repo_root));
    fs::create_dir_all(&dir)
        .map_err(|e| CliFailure::io(format!("Failed creating `{}`: {e}", dir.display())))?;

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
                return Ok(ExitCode::from(1));
            }
        };
        let path = dir.join(std_id.default_dossier_filename());
        let pretty = serde_json::to_string_pretty(&artifact)
            .map(|s| format!("{s}\n"))
            .map_err(|e| CliFailure::new("E_JSON", e.to_string(), 1))?;
        fs::write(&path, pretty)
            .map_err(|e| CliFailure::io(format!("Failed writing `{}`: {e}", path.display())))?;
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
                return Ok(ExitCode::from(1));
            }
        }
    }

    print_pretty_json(&json!({
        "ok": true,
        "generated_count": generated.len(),
        "standards": generated,
    }));
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(sub) = args.first().map(String::as_str) else {
        print_usage();
        return ExitCode::from(2);
    };
    match sub {
        "verify" => finish_cmd(cmd_verify(&args[1..])),
        "verify-all" => finish_cmd(cmd_verify_all(&args[1..])),
        "verify-standards" => finish_cmd(cmd_verify_standards(&args[1..])),
        "generate-standards" => finish_cmd(cmd_generate_standards(&args[1..])),
        "canon" => finish_cmd(cmd_canon(&args[1..])),
        "spec-breaker" => finish_cmd(cmd_spec_breaker(&args[1..])),
        "render-md" => finish_cmd(cmd_render_md(&args[1..])),
        "--help" | "-h" | "help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        other => {
            let code = fail_json("E_USAGE", format!("Unknown subcommand: {other}"), 2);
            print_usage();
            code
        }
    }
}
