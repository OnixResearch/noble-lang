#![forbid(unsafe_code)]
//! `noble-exec` — Ultra-thin `binfmt_misc` `.npkg` execution handler.
//!
//! Connects to `noble-execd` over a Unix domain socket, issues `ExecAdmit`, and replaces
//! itself with the verified cached immutable ELF via `CommandExt::exec` (zero `unsafe`,
//! zero `memfd` copy, fail-closed on any denial or unreachable daemon).

use std::os::unix::process::CommandExt as _;

const EXIT_DENIED: i32 = 126;

struct ExecInvocation {
    socket_path: std::path::PathBuf,
    npkg_path: std::path::PathBuf,
    forwarded_args: Vec<std::ffi::OsString>,
}

fn resolve_default_socket() -> std::path::PathBuf {
    match std::env::var_os(noble_execd::SOCKET_ENV_VAR) {
        Some(v) if !v.is_empty() => std::path::PathBuf::from(v),
        _ => std::path::PathBuf::from(noble_execd::DEFAULT_SOCKET_PATH),
    }
}

fn parse_invocation(raw_args: &[std::ffi::OsString]) -> Result<ExecInvocation, noble_execd::error::Failure> {
    let mut socket_path = resolve_default_socket();
    let mut idx = 1usize;

    if let Some(first) = raw_args.get(idx) {
        if first == "--help" || first == "-h" {
            eprintln!("Usage: noble-exec [--socket PATH] <npkg-path> [args...]");
            std::process::exit(0);
        }
        if first == "--socket" {
            let sock = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    "--socket requires a path argument",
                )
            })?;
            socket_path = std::path::PathBuf::from(sock);
            idx = idx.saturating_add(2);
        }
    }

    let npkg_raw = raw_args.get(idx).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "usage: noble-exec [--socket PATH] <npkg-path> [args...]",
        )
    })?;
    let forwarded_args = raw_args
        .get(idx.saturating_add(1)..)
        .map_or_else(Vec::new, ToOwned::to_owned);

    Ok(ExecInvocation {
        socket_path,
        npkg_path: std::path::PathBuf::from(npkg_raw),
        forwarded_args,
    })
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let inv = parse_invocation(&raw_args)?;
    let admitted = noble_execd::client::request_exec_admit(&inv.socket_path, &inv.npkg_path)?;

    let cached_path = std::path::Path::new(&admitted.payload_cache_path);
    if !cached_path.is_absolute() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!(
                "daemon returned non-absolute payload_cache_path `{}`",
                admitted.payload_cache_path
            ),
        ));
    }

    let mut cmd = std::process::Command::new(cached_path);
    cmd.args(&inv.forwarded_args);
    let exec_err = cmd.exec();
    Err(noble_execd::error::Failure::new(
        noble_execd::error::E_EXEC_FAILED,
        format!(
            "execve failed for verified cached ELF `{}`: {exec_err}",
            cached_path.display()
        ),
    ))
}

fn main() {
    if let Err(err) = run() {
        eprintln!("{err}");
        std::process::exit(EXIT_DENIED);
    }
}
