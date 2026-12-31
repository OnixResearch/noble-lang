use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::*;

pub(crate) fn should_passthrough_with_help(
    explicit_bin_dir: Option<&Path>,
    rest: &[String],
    subcommands: &[&str],
) -> bool {
    let first = rest.first().map(String::as_str);
    (explicit_bin_dir.is_some() && matches!(first, Some("--help" | "-h")))
        || first.is_some_and(|s| subcommands.contains(&s))
}

pub(crate) const PASSTHROUGH_BUILD_SUBCMDS: &[&str] = &[
    "compile-store-world",
    "compile-store-world-regalloc",
    "build-unikernel",
    "lower-nssa",
    "lower-store-world",
];

pub(crate) const PASSTHROUGH_PACK_SUBCMDS: &[&str] = &["pack-so", "pack-fat", "pack-elf", "sign"];

pub(crate) fn should_passthrough_verify(rest: &[String]) -> bool {
    matches!(
        rest.first().map(String::as_str),
        Some(
            "pcc"
                | "--pcc"
                | "verify-npkg"
                | "verify-receipt"
                | "verify-option-b-export"
                | "verify-lms-manifest"
        )
    )
}

pub(crate) fn dispatch_or_workflow(
    passthrough: bool,
    bin: SiblingBinary,
    explicit_bin_dir: Option<&Path>,
    rest: &[String],
    workflow_fn: fn(
        &[String],
        Option<&Path>,
    ) -> Result<(), noble_tools::workflow_cli::WorkflowError>,
) -> Result<u8, CliError> {
    if passthrough {
        cmd_dispatch(bin, &[], explicit_bin_dir, rest)
    } else {
        workflow_fn(rest, explicit_bin_dir).map_err(map_workflow_err)?;
        Ok(0)
    }
}

pub(crate) fn should_passthrough_pack_unpkg(rest: &[String]) -> bool {
    rest.iter().any(|arg| {
        matches!(
            arg.as_str(),
            "--elf" | "--input" | "--metadata" | "--config"
        )
    })
}

fn dispatch_routed_sibling(
    explicit_bin_dir: Option<&Path>,
    args: &[String],
    route: impl FnOnce(Option<&str>) -> (SiblingBinary, usize),
) -> Result<u8, CliError> {
    let (bin_dir_override, rest) = extract_leading_bin_dir(explicit_bin_dir, args)?;
    let (binary, skip) = route(rest.first().map(String::as_str));
    cmd_dispatch(binary, &[], bin_dir_override.as_deref(), &rest[skip..])
}

#[derive(Clone, Copy)]
pub(crate) enum SiblingRouteMode {
    Verify,
    Prove,
}

pub(crate) fn cmd_dispatch_routed(
    mode: SiblingRouteMode,
    explicit_bin_dir: Option<&Path>,
    args: &[String],
) -> Result<u8, CliError> {
    dispatch_routed_sibling(explicit_bin_dir, args, |first| match (mode, first) {
        (SiblingRouteMode::Verify, Some("pcc" | "--pcc")) => (SiblingBinary::NoblePcc, 1),
        (SiblingRouteMode::Verify, _) => (SiblingBinary::NobleWitnessCheck, 0),
        (SiblingRouteMode::Prove, Some("witness" | "--witness")) => {
            (SiblingBinary::NobleWitnessCheck, 1)
        }
        (
            SiblingRouteMode::Prove,
            Some(
                "verify-option-b-export" | "verify-lms-manifest" | "verify-receipt" | "verify-npkg",
            ),
        ) => (SiblingBinary::NobleWitnessCheck, 0),
        (SiblingRouteMode::Prove, Some("pcc" | "--pcc")) => (SiblingBinary::NoblePcc, 1),
        (SiblingRouteMode::Prove, _) => (SiblingBinary::NoblePcc, 0),
    })
}

fn extract_leading_bin_dir<'a>(
    global_bin_dir: Option<&Path>,
    args: &'a [String],
) -> Result<(Option<PathBuf>, &'a [String]), CliError> {
    if let Some(first) = args.first().map(String::as_str) {
        if first == "--bin-dir" {
            let dir = args
                .get(1)
                .ok_or_else(|| CliError::usage("--bin-dir requires a directory argument"))?;
            return Ok((Some(PathBuf::from(dir)), &args[2..]));
        }
        if let Some(val) = first.strip_prefix("--bin-dir=") {
            if val.is_empty() {
                return Err(CliError::usage("--bin-dir= requires a non-empty directory"));
            }
            return Ok((Some(PathBuf::from(val)), &args[1..]));
        }
    }
    Ok((global_bin_dir.map(Path::to_path_buf), args))
}

fn is_executable_regular_file(path: &Path) -> bool {
    fs::metadata(path).ok().is_some_and(|meta| {
        if !meta.is_file() {
            return false;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            (meta.permissions().mode() & 0o111) != 0
        }
        #[cfg(not(unix))]
        {
            true
        }
    })
}

pub(crate) fn resolve_sibling_binary(
    binary: SiblingBinary,
    explicit_bin_dir: Option<&Path>,
) -> Result<PathBuf, CliError> {
    let name = binary.exe_name();
    if let Some(dir) = explicit_bin_dir {
        let candidate = dir.join(name);
        if is_executable_regular_file(&candidate) {
            return Ok(candidate);
        }
        return Err(CliError::fail(
            "E_NOBLE_CLI_BIN_NOT_FOUND",
            format!(
                "required sibling binary `{name}` not found or not executable in explicit --bin-dir `{}`",
                dir.display()
            ),
        ));
    }

    let exe_dir = env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(Path::to_path_buf));
    let path_dirs: Vec<PathBuf> = env::var_os("PATH")
        .map(|p| env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(found) = exe_dir
        .into_iter()
        .chain(path_dirs)
        .map(|dir| dir.join(name))
        .find(|cand| is_executable_regular_file(cand))
    {
        return Ok(found);
    }

    Err(CliError::fail(
        "E_NOBLE_CLI_BIN_NOT_FOUND",
        format!(
            "required sibling binary `{name}` not found alongside `noble` or in PATH; build workspace binaries or pass --bin-dir <DIR>"
        ),
    ))
}

pub(crate) fn cmd_dispatch(
    binary: SiblingBinary,
    prefix_args: &[&str],
    global_bin_dir: Option<&Path>,
    args: &[String],
) -> Result<u8, CliError> {
    let (bin_dir_override, forwarded) = extract_leading_bin_dir(global_bin_dir, args)?;
    let exe_path = resolve_sibling_binary(binary, bin_dir_override.as_deref())?;

    let mut cmd = Command::new(&exe_path);
    cmd.args(prefix_args);
    cmd.args(forwarded);
    let status = cmd.status().map_err(|e| {
        CliError::fail(
            "E_NOBLE_CLI_EXEC_FAILED",
            format!("failed to execute `{}`: {e}", exe_path.display()),
        )
    })?;
    match status.code() {
        Some(code) => Ok(u8::try_from(code).unwrap_or(1)),
        None => Ok(1),
    }
}
