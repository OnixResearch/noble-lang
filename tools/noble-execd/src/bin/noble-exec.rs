#![forbid(unsafe_code)]
//! `noble-exec` — Hardened `binfmt_misc` `.npkg` execution handler.
//!
//! Validates daemon socket ownership/permissions, connects to `noble-execd` over a
//! canonical Unix domain socket, issues `ExecAdmit`, verifies the returned cached ELF
//! path, ownership, permissions, cache-root confinement, and BLAKE3 digest via
//! `O_NOFOLLOW | O_NONBLOCK`, and replaces itself via `CommandExt::exec` (zero `unsafe`,
//! fail-closed on any denial, tamper, or untrusted socket/path).

use std::os::unix::fs::{FileTypeExt as _, MetadataExt as _};
use std::os::unix::process::CommandExt as _;

const EXIT_DENIED: i32 = 126;

struct ExecInvocation {
    socket_path: std::path::PathBuf,
    cache_dir: Option<std::path::PathBuf>,
    npkg_path: std::path::PathBuf,
    forwarded_args: Vec<std::ffi::OsString>,
}

struct ValidatedSocket {
    canonical_path: std::path::PathBuf,
    canonical_dir: std::path::PathBuf,
    owner_uid: u32,
}

fn resolve_default_socket() -> std::path::PathBuf {
    match std::env::var_os(noble_execd::SOCKET_ENV_VAR) {
        Some(v) if !v.is_empty() => std::path::PathBuf::from(v),
        _ => std::path::PathBuf::from(noble_execd::DEFAULT_SOCKET_PATH),
    }
}

fn parse_invocation(
    raw_args: &[std::ffi::OsString],
) -> Result<ExecInvocation, noble_execd::error::Failure> {
    let mut socket_path = resolve_default_socket();
    let mut cache_dir: Option<std::path::PathBuf> = None;
    let mut idx = 1usize;

    while let Some(arg) = raw_args.get(idx) {
        if arg == "--help" || arg == "-h" {
            eprintln!(
                "Usage: noble-exec [--socket PATH] [--cache-dir DIR] <npkg-path> [args...]"
            );
            std::process::exit(0);
        } else if arg == "--socket" {
            let sock = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    "--socket requires a path argument",
                )
            })?;
            socket_path = std::path::PathBuf::from(sock);
            idx = idx.saturating_add(2);
        } else if arg == "--cache-dir" {
            let dir = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    "--cache-dir requires a directory path argument",
                )
            })?;
            cache_dir = Some(std::path::PathBuf::from(dir));
            idx = idx.saturating_add(2);
        } else {
            break;
        }
    }

    let npkg_raw = raw_args.get(idx).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "usage: noble-exec [--socket PATH] [--cache-dir DIR] <npkg-path> [args...]",
        )
    })?;
    let forwarded_args = raw_args
        .get(idx.saturating_add(1)..)
        .map_or_else(Vec::new, ToOwned::to_owned);

    Ok(ExecInvocation {
        socket_path,
        cache_dir,
        npkg_path: std::path::PathBuf::from(npkg_raw),
        forwarded_args,
    })
}

fn reject_relative_or_traversal(
    path: &std::path::Path,
    label: &str,
    code: &'static str,
) -> Result<(), noble_execd::error::Failure> {
    if path.as_os_str().is_empty()
        || !path.is_absolute()
        || path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err(noble_execd::error::Failure::new(
            code,
            format!(
                "{label} `{}` must be an absolute path without `..` components",
                path.display()
            ),
        ));
    }
    Ok(())
}

fn validate_trusted_dir(
    dir: &std::path::Path,
    current_uid: u32,
    extra_allowed_uid: Option<u32>,
    label: &str,
) -> Result<std::path::PathBuf, noble_execd::error::Failure> {
    reject_relative_or_traversal(dir, label, noble_execd::error::E_CACHE_PERMS)?;
    let meta = std::fs::symlink_metadata(dir).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!("failed stat {label} `{}`: {e}", dir.display()),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_SYMLINK_REJECTED,
            format!("{label} `{}` must be a non-symlink directory", dir.display()),
        ));
    }
    let owner = meta.uid();
    let owner_ok =
        owner == 0 || owner == current_uid || extra_allowed_uid.is_some_and(|u| owner == u);
    if !owner_ok {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "{label} `{}` owned by untrusted uid {owner} (expected root or current/daemon uid)",
                dir.display()
            ),
        ));
    }
    let mode = meta.mode() & 0o7777;
    if (mode & 0o002) != 0 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "{label} `{}` is world-writable (mode 0o{:04o})",
                dir.display(),
                mode
            ),
        ));
    }
    std::fs::canonicalize(dir).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_IO,
            format!("failed canonicalizing {label} `{}`: {e}", dir.display()),
        )
    })
}

fn validate_daemon_socket(
    socket_path: &std::path::Path,
    current_uid: u32,
) -> Result<ValidatedSocket, noble_execd::error::Failure> {
    reject_relative_or_traversal(socket_path, "daemon socket", noble_execd::error::E_USAGE)?;

    let sock_meta = match std::fs::symlink_metadata(socket_path) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_UNAVAILABLE,
                format!(
                    "cannot reach noble-execd socket `{}`: {e}",
                    socket_path.display()
                ),
            ));
        }
        Err(e) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_UNAVAILABLE,
                format!(
                    "failed stat noble-execd socket `{}`: {e}",
                    socket_path.display()
                ),
            ));
        }
    };
    if sock_meta.file_type().is_symlink() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_SYMLINK_REJECTED,
            format!(
                "daemon socket `{}` rejected: symlink not allowed",
                socket_path.display()
            ),
        ));
    }
    if !sock_meta.file_type().is_socket() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("daemon socket `{}` is not a Unix socket", socket_path.display()),
        ));
    }
    let owner_uid = sock_meta.uid();
    if owner_uid != 0 && owner_uid != current_uid {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "daemon socket `{}` owned by untrusted uid {owner_uid} (expected 0 or {current_uid})",
                socket_path.display()
            ),
        ));
    }
    let sock_mode = sock_meta.mode() & 0o7777;
    if (sock_mode & 0o002) != 0 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "daemon socket `{}` is world-writable (mode 0o{:04o})",
                socket_path.display(),
                sock_mode
            ),
        ));
    }

    let parent = socket_path.parent().ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("daemon socket `{}` has no parent dir", socket_path.display()),
        )
    })?;
    let file_name = socket_path.file_name().ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("daemon socket `{}` has no file name", socket_path.display()),
        )
    })?;
    let canonical_dir = validate_trusted_dir(parent, current_uid, Some(owner_uid), "socket parent dir")?;
    let canonical_path = std::fs::canonicalize(socket_path).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_UNAVAILABLE,
            format!(
                "failed canonicalizing daemon socket `{}`: {e}",
                socket_path.display()
            ),
        )
    })?;
    if canonical_path != canonical_dir.join(file_name) {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_SYMLINK_REJECTED,
            format!(
                "daemon socket `{}` canonicalized unexpectedly to `{}`",
                socket_path.display(),
                canonical_path.display()
            ),
        ));
    }
    Ok(ValidatedSocket {
        canonical_path,
        canonical_dir,
        owner_uid,
    })
}

fn is_valid_blake3_hex(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn resolve_trusted_cache_roots(
    validated_sock: &ValidatedSocket,
    explicit_cache_dir: Option<&std::path::Path>,
    current_uid: u32,
) -> Result<Vec<std::path::PathBuf>, noble_execd::error::Failure> {
    if let Some(dir) = explicit_cache_dir {
        let canon = validate_trusted_dir(
            dir,
            current_uid,
            Some(validated_sock.owner_uid),
            "cache dir",
        )?;
        return Ok(vec![canon]);
    }
    let is_default_socket = validated_sock.canonical_path
        == std::path::Path::new(noble_execd::DEFAULT_SOCKET_PATH)
        || std::fs::canonicalize(noble_execd::DEFAULT_SOCKET_PATH)
            .ok()
            .as_deref()
            == Some(validated_sock.canonical_path.as_path());
    if is_default_socket {
        let canon = validate_trusted_dir(
            std::path::Path::new(noble_execd::DEFAULT_CACHE_DIR),
            current_uid,
            Some(validated_sock.owner_uid),
            "default cache dir",
        )?;
        return Ok(vec![canon]);
    }
    let mut roots = vec![validated_sock.canonical_dir.clone()];
    if let Ok(default_canon) = validate_trusted_dir(
        std::path::Path::new(noble_execd::DEFAULT_CACHE_DIR),
        current_uid,
        Some(validated_sock.owner_uid),
        "default cache dir",
    ) {
        roots.push(default_canon);
    }
    Ok(roots)
}

fn validate_admitted_payload(
    validated_sock: &ValidatedSocket,
    explicit_cache_dir: Option<&std::path::Path>,
    admitted: &noble_execd::protocol::AdmitWirePayload,
    current_uid: u32,
) -> Result<std::path::PathBuf, noble_execd::error::Failure> {
    if !is_valid_blake3_hex(&admitted.artifact_blake3) {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!(
                "daemon returned invalid artifact_blake3 `{}`",
                admitted.artifact_blake3
            ),
        ));
    }
    let cached_path = std::path::Path::new(&admitted.payload_cache_path);
    reject_relative_or_traversal(
        cached_path,
        "payload_cache_path",
        noble_execd::error::E_PROTOCOL,
    )?;

    let link_meta = std::fs::symlink_metadata(cached_path).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_CORRUPT,
            format!(
                "failed stat payload_cache_path `{}`: {e}",
                cached_path.display()
            ),
        )
    })?;
    if link_meta.file_type().is_symlink() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_SYMLINK_REJECTED,
            format!(
                "payload_cache_path `{}` rejected: symlink not allowed",
                cached_path.display()
            ),
        ));
    }
    if !link_meta.file_type().is_file() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_NOT_REGULAR_FILE,
            format!(
                "payload_cache_path `{}` is not a regular file",
                cached_path.display()
            ),
        ));
    }

    let canonical_payload = std::fs::canonicalize(cached_path).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_CORRUPT,
            format!(
                "failed canonicalizing payload_cache_path `{}`: {e}",
                cached_path.display()
            ),
        )
    })?;
    if canonical_payload != cached_path {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_SYMLINK_REJECTED,
            format!(
                "payload_cache_path `{}` is not canonical (resolved to `{}`)",
                cached_path.display(),
                canonical_payload.display()
            ),
        ));
    }

    let expected_name = format!("{}.elf", admitted.artifact_blake3);
    if canonical_payload.file_name().and_then(|s| s.to_str()) != Some(expected_name.as_str()) {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PATH_NOT_ALLOWED,
            format!(
                "payload_cache_path `{}` filename does not match content-addressed `{expected_name}`",
                canonical_payload.display()
            ),
        ));
    }

    let trusted_roots =
        resolve_trusted_cache_roots(validated_sock, explicit_cache_dir, current_uid)?;
    if !trusted_roots
        .iter()
        .any(|root| canonical_payload.starts_with(root))
    {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PATH_NOT_ALLOWED,
            format!(
                "payload_cache_path `{}` is outside trusted cache root(s)",
                canonical_payload.display()
            ),
        ));
    }

    let payload_parent = canonical_payload.parent().ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PATH_NOT_ALLOWED,
            "payload_cache_path has no parent directory",
        )
    })?;
    let _ = validate_trusted_dir(
        payload_parent,
        current_uid,
        Some(validated_sock.owner_uid),
        "payload cache parent dir",
    )?;

    let read = noble_execd::io::read_regular_file_bounded(
        &canonical_payload,
        noble_witness_check::npkg::NPKG_MAX_FILE_BYTES,
        "cached elf",
        noble_execd::error::E_CACHE_CORRUPT,
    )?;
    if read.stat.uid != validated_sock.owner_uid && read.stat.uid != current_uid {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "cached ELF `{}` uid {} does not match daemon uid {} or current uid {}",
                canonical_payload.display(),
                read.stat.uid,
                validated_sock.owner_uid,
                current_uid
            ),
        ));
    }
    if (read.stat.mode & 0o111) == 0
        || (read.stat.mode & 0o022) != 0
        || (read.stat.mode & 0o222) != 0
        || (read.stat.mode & 0o6000) != 0
    {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "cached ELF `{}` has unsafe mode 0o{:04o} (must be non-writable, non-suid executable)",
                canonical_payload.display(),
                read.stat.mode
            ),
        ));
    }
    let actual_blake3 = blake3::hash(&read.bytes).to_hex().to_string();
    if actual_blake3 != admitted.artifact_blake3 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_DIGEST_MISMATCH,
            format!(
                "cached ELF `{}` BLAKE3 `{actual_blake3}` != admitted `{}`",
                canonical_payload.display(),
                admitted.artifact_blake3
            ),
        ));
    }
    Ok(canonical_payload)
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let inv = parse_invocation(&raw_args)?;
    let current_uid = noble_execd::io::current_process_uid()?;
    let validated_sock = validate_daemon_socket(&inv.socket_path, current_uid)?;
    let admitted =
        noble_execd::client::request_exec_admit(&validated_sock.canonical_path, &inv.npkg_path)?;
    let verified_exec_path = validate_admitted_payload(
        &validated_sock,
        inv.cache_dir.as_deref(),
        &admitted,
        current_uid,
    )?;

    let mut cmd = std::process::Command::new(&verified_exec_path);
    cmd.args(&inv.forwarded_args);
    let exec_err = cmd.exec();
    Err(noble_execd::error::Failure::new(
        noble_execd::error::E_EXEC_FAILED,
        format!(
            "execve failed for verified cached ELF `{}`: {exec_err}",
            verified_exec_path.display()
        ),
    ))
}

fn main() {
    if let Err(err) = run() {
        eprintln!("{err}");
        std::process::exit(EXIT_DENIED);
    }
}
