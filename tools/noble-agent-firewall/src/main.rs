#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-agent-firewall`.

use std::io::{BufReader, Write as _};
use std::net::SocketAddr;
use std::path::PathBuf;

use noble_agent_firewall::audit::{parse_and_verify_audit_ndjson, MAX_IN_MEMORY_AUDIT_ENTRIES};
use noble_agent_firewall::engine::FirewallEngine;
use noble_agent_firewall::error::{FirewallError, E_IO, E_USAGE};
use noble_agent_firewall::io::read_regular_file_bounded;
use noble_agent_firewall::policy::{
    authenticate_policy_bundle_from_paths_with_policy_pin, PolicyAuthMode,
};
use noble_agent_firewall::transport::{
    bind_loopback_http, serve_loopback_http_with_auth, serve_stdio_loop, serve_unix_socket,
    ChildStdioUpstream,
};
use noble_witness_check::npkg::{parse_lms_pubkey_json, parse_pinned_spec_manifest_json};
use noble_witness_check::parse_lms_pubkey_hex;

const MAX_KEY_OR_MANIFEST_BYTES: u64 = 1024 * 1024;
const MAX_AUDIT_FILE_BYTES: u64 = 32 * 1024 * 1024;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(err) = run(&args) {
        let out = serde_json::json!({
            "schema": "noble-agent-firewall-error/v1",
            "ok": false,
            "error_code": err.code(),
            "message": err.message(),
        });
        if writeln!(std::io::stderr(), "{out}").is_err() {
            std::process::exit(1);
        }
        std::process::exit(1);
    }
}

fn run(args: &[String]) -> Result<(), FirewallError> {
    let Some(subcmd) = args.first().map(String::as_str) else {
        return Err(FirewallError::new(
            E_USAGE,
            "usage: noble-agent-firewall <serve-stdio|serve-unix|serve-http|inspect-once|verify-audit> [options]",
        ));
    };
    let rest = &args[1..];
    match subcmd {
        "serve-stdio" => run_serve_stdio(rest),
        "serve-unix" => run_serve_unix(rest),
        "serve-http" => run_serve_http(rest),
        "inspect-once" => run_inspect_once(rest),
        "verify-audit" => run_verify_audit(rest),
        other => Err(FirewallError::new(
            E_USAGE,
            format!("unknown subcommand `{other}`"),
        )),
    }
}

struct CommonConfig {
    npkg_path: PathBuf,
    policy_path: PathBuf,
    expected_policy_blake3: Option<String>,
    auth_mode: PolicyAuthMode,
    audit_log_path: Option<PathBuf>,
    upstream_cmd: Vec<String>,
}

const COMMON_VALUE_FLAGS: &[&str] = &[
    "--npkg",
    "--policy",
    "--expected-policy-blake3",
    "--audit-log",
    "--lms-pubkey-hex",
    "--lms-pubkey-json",
    "--pinned-spec-manifest",
    "--execd-socket",
    "--expected-npkg-blake3",
];

fn reject_unknown_flags(args: &[String], allowed_value_flags: &[&str]) -> Result<(), FirewallError> {
    let mut i = 0usize;
    while i < args.len() {
        let a = args[i].as_str();
        if allowed_value_flags.contains(&a) {
            let next = i.saturating_add(1);
            if next >= args.len() {
                return Err(FirewallError::new(
                    E_USAGE,
                    format!("flag `{a}` requires a value"),
                ));
            }
            i = next.saturating_add(1);
        } else {
            return Err(FirewallError::new(
                E_USAGE,
                format!("unknown or unexpected argument `{a}`"),
            ));
        }
    }
    Ok(())
}

fn split_at_double_dash(args: &[String]) -> (&[String], &[String]) {
    match args.iter().position(|a| a == "--") {
        Some(idx) => (&args[..idx], &args[idx.saturating_add(1)..]),
        None => (args, &[]),
    }
}

fn opt_val<'a>(args: &'a [String], flag: &str) -> Result<Option<&'a str>, FirewallError> {
    let mut i = 0usize;
    let mut found: Option<&'a str> = None;
    while i < args.len() {
        if args[i] == flag {
            let next = i.saturating_add(1);
            if next >= args.len() {
                return Err(FirewallError::new(
                    E_USAGE,
                    format!("flag `{flag}` requires a value"),
                ));
            }
            if found.is_some() {
                return Err(FirewallError::new(
                    E_USAGE,
                    format!("duplicate flag `{flag}`"),
                ));
            }
            found = Some(args[next].as_str());
            i = next.saturating_add(1);
        } else {
            i = i.saturating_add(1);
        }
    }
    Ok(found)
}

fn parse_common_config(
    args: &[String],
    extra_allowed_flags: &[&str],
) -> Result<CommonConfig, FirewallError> {
    let (flags, trailing) = split_at_double_dash(args);
    let mut allowed: Vec<&str> = Vec::with_capacity(COMMON_VALUE_FLAGS.len() + extra_allowed_flags.len());
    allowed.extend_from_slice(COMMON_VALUE_FLAGS);
    allowed.extend_from_slice(extra_allowed_flags);
    reject_unknown_flags(flags, &allowed)?;

    let npkg_str = opt_val(flags, "--npkg")?.ok_or_else(|| {
        FirewallError::new(E_USAGE, "--npkg <path> is required (fail-closed)")
    })?;
    let policy_str = opt_val(flags, "--policy")?.ok_or_else(|| {
        FirewallError::new(E_USAGE, "--policy <path> is required (fail-closed)")
    })?;
    let expected_policy_blake3 = opt_val(flags, "--expected-policy-blake3")?.map(str::to_string);
    let audit_log_path = opt_val(flags, "--audit-log")?.map(PathBuf::from);

    let lms_hex = opt_val(flags, "--lms-pubkey-hex")?;
    let lms_json = opt_val(flags, "--lms-pubkey-json")?;
    let pinned_manifest = opt_val(flags, "--pinned-spec-manifest")?;
    let execd_socket = opt_val(flags, "--execd-socket")?;
    let expected_npkg_blake3 = opt_val(flags, "--expected-npkg-blake3")?.map(str::to_string);

    let lms_pk = match (lms_hex, lms_json) {
        (Some(_), Some(_)) => {
            return Err(FirewallError::new(
                E_USAGE,
                "specify at most one of --lms-pubkey-hex or --lms-pubkey-json",
            ));
        }
        (Some(hex), None) => Some(parse_lms_pubkey_hex(hex).map_err(|e| FirewallError::from_witness(&e))?),
        (None, Some(path_str)) => {
            let bytes = read_regular_file_bounded(
                &PathBuf::from(path_str),
                MAX_KEY_OR_MANIFEST_BYTES,
                "LMS pubkey JSON",
            )?;
            let raw = std::str::from_utf8(&bytes)
                .map_err(|e| FirewallError::new(E_USAGE, format!("LMS pubkey JSON UTF-8 error: {e}")))?;
            Some(parse_lms_pubkey_json(raw).map_err(|e| FirewallError::from_witness(&e))?)
        }
        (None, None) => None,
    };

    let pinned_policy = match pinned_manifest {
        Some(path_str) => {
            let bytes = read_regular_file_bounded(
                &PathBuf::from(path_str),
                MAX_KEY_OR_MANIFEST_BYTES,
                "pinned spec manifest",
            )?;
            let raw = std::str::from_utf8(&bytes).map_err(|e| {
                FirewallError::new(E_USAGE, format!("pinned spec manifest UTF-8 error: {e}"))
            })?;
            Some(parse_pinned_spec_manifest_json(raw).map_err(|e| FirewallError::from_witness(&e))?)
        }
        None => None,
    };

    let auth_mode = match (lms_pk, pinned_policy, execd_socket) {
        (None, None, Some(sock)) => PolicyAuthMode::ExecdLibraryAdmit {
            socket_path: PathBuf::from(sock),
            expected_npkg_blake3_hex: expected_npkg_blake3,
        },
        (Some(pk), None, None) => PolicyAuthMode::LmsPubkey(pk),
        (None, Some(ps), None) => PolicyAuthMode::PinnedSpecZeroKey(ps),
        (Some(pk), Some(ps), None) => PolicyAuthMode::LmsPubkeyAndPinnedSpec {
            pubkey: pk,
            pinned_specs: ps,
        },
        (None, None, None) => {
            return Err(FirewallError::new(
                E_USAGE,
                "fail-closed: specify --lms-pubkey-hex, --lms-pubkey-json, --pinned-spec-manifest, or --execd-socket",
            ));
        }
        (_, _, Some(_)) => {
            return Err(FirewallError::new(
                E_USAGE,
                "--execd-socket cannot be combined with in-process LMS/pinned-spec flags",
            ));
        }
    };

    Ok(CommonConfig {
        npkg_path: PathBuf::from(npkg_str),
        policy_path: PathBuf::from(policy_str),
        expected_policy_blake3,
        auth_mode,
        audit_log_path,
        upstream_cmd: trailing.to_vec(),
    })
}

fn spawn_upstream(cfg: &CommonConfig, max_payload: usize) -> Result<ChildStdioUpstream, FirewallError> {
    let Some((prog, rest)) = cfg.upstream_cmd.split_first() else {
        return Err(FirewallError::new(
            E_USAGE,
            "missing upstream MCP server command after `--`",
        ));
    };
    ChildStdioUpstream::spawn(prog, rest, max_payload.saturating_add(64))
}

fn run_serve_stdio(args: &[String]) -> Result<(), FirewallError> {
    let cfg = parse_common_config(args, &[])?;
    let bundle = authenticate_policy_bundle_from_paths_with_policy_pin(
        &cfg.npkg_path,
        &cfg.policy_path,
        &cfg.auth_mode,
        cfg.expected_policy_blake3.as_deref(),
    )?;
    let max_payload = bundle.policy().max_payload_bytes();
    let mut engine = FirewallEngine::new(bundle, cfg.audit_log_path.clone(), MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut upstream = spawn_upstream(&cfg, max_payload)?;
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let _ = serve_stdio_loop(
        &mut engine,
        BufReader::new(stdin.lock()),
        stdout.lock(),
        |req| upstream.forward(req),
    )?;
    Ok(())
}

fn run_serve_unix(args: &[String]) -> Result<(), FirewallError> {
    let cfg = parse_common_config(args, &["--socket"])?;
    let (flags, _) = split_at_double_dash(args);
    let sock_str = opt_val(flags, "--socket")?.ok_or_else(|| {
        FirewallError::new(E_USAGE, "--socket <path> is required for serve-unix")
    })?;
    let bundle = authenticate_policy_bundle_from_paths_with_policy_pin(
        &cfg.npkg_path,
        &cfg.policy_path,
        &cfg.auth_mode,
        cfg.expected_policy_blake3.as_deref(),
    )?;
    let max_payload = bundle.policy().max_payload_bytes();
    let mut engine = FirewallEngine::new(bundle, cfg.audit_log_path.clone(), MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut upstream = spawn_upstream(&cfg, max_payload)?;
    let _ = serve_unix_socket(&mut engine, &PathBuf::from(sock_str), None, |req| {
        upstream.forward(req)
    })?;
    Ok(())
}

fn run_serve_http(args: &[String]) -> Result<(), FirewallError> {
    let cfg = parse_common_config(args, &["--bind", "--bearer-token"])?;
    let (flags, _) = split_at_double_dash(args);
    let bind_str = opt_val(flags, "--bind")?.unwrap_or("127.0.0.1:8787");
    let bearer_token = opt_val(flags, "--bearer-token")?;
    let addr: SocketAddr = bind_str.parse().map_err(|e| {
        FirewallError::new(E_USAGE, format!("invalid --bind socket address `{bind_str}`: {e}"))
    })?;
    let bundle = authenticate_policy_bundle_from_paths_with_policy_pin(
        &cfg.npkg_path,
        &cfg.policy_path,
        &cfg.auth_mode,
        cfg.expected_policy_blake3.as_deref(),
    )?;
    let max_payload = bundle.policy().max_payload_bytes();
    let mut engine = FirewallEngine::new(bundle, cfg.audit_log_path.clone(), MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut upstream = spawn_upstream(&cfg, max_payload)?;
    let listener = bind_loopback_http(addr)?;
    let _ = serve_loopback_http_with_auth(
        &mut engine,
        &listener,
        None,
        bearer_token,
        |req| upstream.forward(req),
    )?;
    Ok(())
}

fn run_inspect_once(args: &[String]) -> Result<(), FirewallError> {
    let cfg = parse_common_config(args, &["--request-json"])?;
    let (flags, _) = split_at_double_dash(args);
    let req_json = opt_val(flags, "--request-json")?.ok_or_else(|| {
        FirewallError::new(E_USAGE, "--request-json <json> is required for inspect-once")
    })?;
    let bundle = authenticate_policy_bundle_from_paths_with_policy_pin(
        &cfg.npkg_path,
        &cfg.policy_path,
        &cfg.auth_mode,
        cfg.expected_policy_blake3.as_deref(),
    )?;
    let mut engine = FirewallEngine::new(bundle, cfg.audit_log_path.clone(), MAX_IN_MEMORY_AUDIT_ENTRIES);
    let (decision, _) = engine.inspect_ingress_request(req_json.as_bytes())?;
    let encoded = serde_json::to_string_pretty(&decision)
        .map_err(|e| FirewallError::new(E_IO, format!("JSON encode failed: {e}")))?;
    writeln!(std::io::stdout(), "{encoded}")
        .map_err(|e| FirewallError::new(E_IO, format!("stdout write failed: {e}")))?;
    if !decision.is_allowed() {
        std::process::exit(2);
    }
    Ok(())
}

fn run_verify_audit(args: &[String]) -> Result<(), FirewallError> {
    reject_unknown_flags(
        args,
        &["--audit-log", "--expected-policy-blake3", "--expected-npkg-blake3"],
    )?;
    let audit_str = opt_val(args, "--audit-log")?.ok_or_else(|| {
        FirewallError::new(E_USAGE, "--audit-log <path> is required for verify-audit")
    })?;
    let expected_policy = opt_val(args, "--expected-policy-blake3")?.ok_or_else(|| {
        FirewallError::new(
            E_USAGE,
            "--expected-policy-blake3 <hex> is required for verify-audit",
        )
    })?;
    let expected_npkg = opt_val(args, "--expected-npkg-blake3")?;
    let raw_bytes =
        read_regular_file_bounded(&PathBuf::from(audit_str), MAX_AUDIT_FILE_BYTES, "audit log")?;
    let raw_str = std::str::from_utf8(&raw_bytes)
        .map_err(|e| FirewallError::new(E_IO, format!("audit log UTF-8 error: {e}")))?;
    let report = parse_and_verify_audit_ndjson(raw_str, expected_policy, expected_npkg)?;
    let encoded = serde_json::to_string_pretty(&report)
        .map_err(|e| FirewallError::new(E_IO, format!("report encode failed: {e}")))?;
    writeln!(std::io::stdout(), "{encoded}")
        .map_err(|e| FirewallError::new(E_IO, format!("stdout write failed: {e}")))?;
    Ok(())
}
