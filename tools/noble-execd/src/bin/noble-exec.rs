#![forbid(unsafe_code)]
//! `noble-exec` — Hardened `binfmt_misc` `.npkg` execution handler.
//!
//! Validates daemon socket ownership/permissions, connects to `noble-execd` over a
//! canonical Unix domain socket, issues `ExecAdmit`, verifies the returned cached ELF
//! path, ownership, permissions, cache-root confinement, and BLAKE3 digest via
//! `O_NOFOLLOW | O_NONBLOCK`, and replaces itself via `CommandExt::exec` (zero `unsafe`,
//! fail-closed on any denial, tamper, or untrusted socket/path).

use std::os::unix::fs::{FileTypeExt as _, MetadataExt as _};
use std::os::unix::io::AsRawFd as _;
use std::os::unix::process::CommandExt as _;

const EXIT_DENIED: i32 = 126;

struct ExecInvocation {
    socket_path: std::path::PathBuf,
    cache_dir: Option<std::path::PathBuf>,
    npkg_path: std::path::PathBuf,
    forwarded_args: Vec<std::ffi::OsString>,
}

#[derive(Debug)]
struct ValidatedSocket {
    canonical_path: std::path::PathBuf,
    canonical_dir: std::path::PathBuf,
    owner_uid: u32,
}

struct VerifiedExecFile {
    file: std::fs::File,
    canonical_path: std::path::PathBuf,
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

    let components: Vec<std::path::Component<'_>> = dir.components().collect();
    let mut prefix = std::path::PathBuf::new();
    for (idx, comp) in components.iter().enumerate() {
        prefix.push(comp);
        let is_leaf = idx.saturating_add(1) == components.len();
        let meta = std::fs::symlink_metadata(&prefix).map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_CACHE_PERMS,
                format!("failed stat {label} component `{}`: {e}", prefix.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_SYMLINK_REJECTED,
                format!(
                    "{label} component `{}` must be a non-symlink directory",
                    prefix.display()
                ),
            ));
        }
        let owner = meta.uid();
        let owner_ok =
            owner == 0 || owner == current_uid || extra_allowed_uid.is_some_and(|u| owner == u);
        if !owner_ok {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_CACHE_PERMS,
                format!(
                    "{label} component `{}` owned by untrusted uid {owner} (expected root or current/daemon uid)",
                    prefix.display()
                ),
            ));
        }
        let mode = meta.mode() & 0o7777;
        let is_root_sticky_ancestor = !is_leaf && owner == 0 && (mode & 0o1000) != 0;
        if (mode & 0o022) != 0 && !is_root_sticky_ancestor {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_CACHE_PERMS,
                format!(
                    "{label} component `{}` is group- or world-writable (mode 0o{:04o})",
                    prefix.display(),
                    mode
                ),
            ));
        }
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
    if (sock_mode & 0o022) != 0 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_CACHE_PERMS,
            format!(
                "daemon socket `{}` is group- or world-writable (mode 0o{:04o})",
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
) -> Result<VerifiedExecFile, noble_execd::error::Failure> {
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

    let file = noble_execd::io::open_regular_nofollow(&canonical_payload, "cached elf")?;
    let stat = noble_execd::io::snapshot_file_stat(&file, "cached elf")?;
    let confirmed_path = noble_execd::io::verify_open_fd_confined(
        &file,
        &stat,
        &trusted_roots,
        "cached elf",
    )?;
    if confirmed_path != canonical_payload {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PATH_NOT_ALLOWED,
            format!(
                "cached ELF open fd resolved to `{}` != expected `{}`",
                confirmed_path.display(),
                canonical_payload.display()
            ),
        ));
    }
    let read = noble_execd::io::read_open_regular_file_bounded_keeping_fd(
        &file,
        stat,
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
    Ok(VerifiedExecFile {
        file,
        canonical_path: canonical_payload,
    })
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let inv = parse_invocation(&raw_args)?;
    let current_uid = noble_execd::io::current_process_uid()?;
    let validated_sock = validate_daemon_socket(&inv.socket_path, current_uid)?;
    let admitted =
        noble_execd::client::request_exec_admit(&validated_sock.canonical_path, &inv.npkg_path)?;
    let verified_exec = validate_admitted_payload(
        &validated_sock,
        inv.cache_dir.as_deref(),
        &admitted,
        current_uid,
    )?;

    // Execute directly via the already-verified read-only file descriptor (`/proc/self/fd/<fd>`)
    // so there is ZERO TOCTOU window between BLAKE3 digest verification and `execve` (zero `unsafe`).
    let fd_exec_path = std::path::PathBuf::from(format!(
        "/proc/self/fd/{}",
        verified_exec.file.as_raw_fd()
    ));
    let mut cmd = std::process::Command::new(&fd_exec_path);
    cmd.arg0(&verified_exec.canonical_path);
    cmd.args(&inv.forwarded_args);
    let exec_err = cmd.exec();
    let canonical_display = verified_exec.canonical_path.display().to_string();
    drop(verified_exec);
    Err(noble_execd::error::Failure::new(
        noble_execd::error::E_EXEC_FAILED,
        format!("execve failed for verified cached ELF `{canonical_display}`: {exec_err}"),
    ))
}

fn main() {
    if let Err(err) = run() {
        eprintln!("{err}");
        std::process::exit(EXIT_DENIED);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt as _;

    #[test]
    fn validate_trusted_dir_rejects_group_writable_and_ancestor_symlink() {
        let uid = noble_execd::io::current_process_uid().expect("uid");
        let base = std::env::temp_dir().join(format!(
            "noble-exec-trust-dir-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).expect("mkdir base");
        std::fs::set_permissions(&base, std::fs::Permissions::from_mode(0o700)).expect("chmod base");

        // Group-writable leaf dir (0o770) MUST be rejected.
        let gw_dir = base.join("group_writable");
        std::fs::create_dir(&gw_dir).expect("mkdir gw");
        std::fs::set_permissions(&gw_dir, std::fs::Permissions::from_mode(0o770))
            .expect("chmod 0o770");
        let err = validate_trusted_dir(&gw_dir, uid, None, "cache dir")
            .expect_err("group-writable leaf dir MUST be rejected");
        assert_eq!(err.code(), noble_execd::error::E_CACHE_PERMS);

        // Group-writable non-sticky ancestor dir MUST be rejected even if leaf is 0o700.
        let nested_leaf = gw_dir.join("leaf");
        std::fs::create_dir(&nested_leaf).expect("mkdir nested_leaf");
        std::fs::set_permissions(&nested_leaf, std::fs::Permissions::from_mode(0o700))
            .expect("chmod leaf 0o700");
        let anc_err = validate_trusted_dir(&nested_leaf, uid, None, "cache dir")
            .expect_err("group-writable ancestor dir MUST be rejected");
        assert_eq!(anc_err.code(), noble_execd::error::E_CACHE_PERMS);

        // Symlink ancestor component MUST be rejected.
        let real_sub = base.join("real_sub");
        let real_leaf = real_sub.join("leaf");
        std::fs::create_dir_all(&real_leaf).expect("mkdir real");
        std::fs::set_permissions(&real_sub, std::fs::Permissions::from_mode(0o700))
            .expect("chmod real_sub");
        std::fs::set_permissions(&real_leaf, std::fs::Permissions::from_mode(0o700))
            .expect("chmod real_leaf");
        let sym_sub = base.join("sym_sub");
        std::os::unix::fs::symlink(&real_sub, &sym_sub).expect("symlink");
        let sym_err = validate_trusted_dir(&sym_sub.join("leaf"), uid, None, "cache dir")
            .expect_err("symlink ancestor component MUST be rejected");
        assert_eq!(sym_err.code(), noble_execd::error::E_SYMLINK_REJECTED);

        // Clean 0o700 dir passes.
        let ok = validate_trusted_dir(&real_leaf, uid, None, "cache dir")
            .expect("clean 0o700 dir must pass");
        assert_eq!(ok, std::fs::canonicalize(&real_leaf).expect("canon"));

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn validate_daemon_socket_rejects_group_writable_socket() {
        let uid = noble_execd::io::current_process_uid().expect("uid");
        let base = std::env::temp_dir().join(format!(
            "noble-exec-sock-perm-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).expect("mkdir base");
        std::fs::set_permissions(&base, std::fs::Permissions::from_mode(0o700)).expect("chmod base");
        let sock_path = base.join("execd.sock");
        let _listener = std::os::unix::net::UnixListener::bind(&sock_path).expect("bind sock");
        std::fs::set_permissions(&sock_path, std::fs::Permissions::from_mode(0o660))
            .expect("chmod 0o660");
        let err = validate_daemon_socket(&sock_path, uid)
            .expect_err("group-writable 0o660 socket MUST be rejected");
        assert_eq!(err.code(), noble_execd::error::E_CACHE_PERMS);

        std::fs::set_permissions(&sock_path, std::fs::Permissions::from_mode(0o600))
            .expect("chmod 0o600");
        let _ok = validate_daemon_socket(&sock_path, uid).expect("0o600 socket must pass");

        let _ = std::fs::remove_dir_all(&base);
    }
}
