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

fn run_eval_subcommand(raw_args: &[std::ffi::OsString]) -> Result<(), noble_execd::error::Failure> {
    use noble_verify_core::lean_kernel_nostd::{
        checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
    };
    use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
    use noble_verify_core::npkg_v3_core::{NpkgV3Auth, ReleaseKeyCustodyProfile};
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::pqc_lms::{LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig};
    use std::collections::BTreeMap;

    let mut npkg_path: Option<std::path::PathBuf> = None;
    let mut base_ndjson_path: Option<std::path::PathBuf> = None;
    let mut symbol_name: Option<String> = None;
    let mut stmt_isa: Option<String> = None;
    let mut expected_stmt_json: Option<String> = None;
    let mut code_def: Option<String> = None;
    let mut meaning_closure_hex: Option<String> = None;
    let mut exec_text_pin_hex: Option<String> = None;
    let mut lms_pubkey_hex: Option<String> = None;
    let mut lms_sig_hex: Option<String> = None;
    let mut max_input_bytes: usize = 65_536;
    let mut max_output_bytes: usize = 65_536;
    let mut max_steps: u64 = 100_000;
    let mut allowed_isa_csv = String::from("x86_64-baseline,x86_64-avx2,x86_64-avx512vl,aarch64-neon,riscv64");
    let mut input_bytes: Vec<u8> = Vec::new();

    let mut idx = 2usize;
    while let Some(arg_os) = raw_args.get(idx) {
        let arg = arg_os.to_string_lossy();
        match arg.as_ref() {
            "--help" | "-h" => {
                eprintln!(
                    "Usage: noble-exec eval --npkg PATH --base-ndjson PATH --symbol NAME \
                     --expected-stmt-isa ISA --expected-stmt-json JSON \
                     --code-def NAME --meaning-closure-blake3 HEX \
                     (--lms-pubkey-hex HEX --lms-sig-hex HEX | --exec-text-blake3 HEX) \
                     [--max-input-bytes N] \
                     [--max-output-bytes N] [--max-steps N] [--allowed-isa CSV] [--input-utf8 STR]"
                );
                std::process::exit(0);
            }
            "--npkg" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--npkg requires PATH")
                })?;
                npkg_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            "--base-ndjson" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--base-ndjson requires PATH")
                })?;
                base_ndjson_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            "--symbol" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--symbol requires NAME")
                })?;
                symbol_name = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--expected-stmt-isa" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--expected-stmt-isa requires ISA")
                })?;
                stmt_isa = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--expected-stmt-json" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--expected-stmt-json requires JSON")
                })?;
                expected_stmt_json = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--code-def" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--code-def requires NAME")
                })?;
                code_def = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--meaning-closure-blake3" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--meaning-closure-blake3 requires HEX")
                })?;
                meaning_closure_hex = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--exec-text-blake3" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--exec-text-blake3 requires HEX")
                })?;
                exec_text_pin_hex = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--lms-pubkey-hex" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--lms-pubkey-hex requires HEX")
                })?;
                lms_pubkey_hex = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--lms-sig-hex" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--lms-sig-hex requires HEX")
                })?;
                lms_sig_hex = Some(v.to_string_lossy().into_owned());
                idx = idx.saturating_add(2);
            }
            "--max-input-bytes" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--max-input-bytes requires N")
                })?;
                max_input_bytes = v.to_string_lossy().parse::<usize>().map_err(|e| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, format!("invalid --max-input-bytes: {e}"))
                })?;
                idx = idx.saturating_add(2);
            }
            "--max-output-bytes" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--max-output-bytes requires N")
                })?;
                max_output_bytes = v.to_string_lossy().parse::<usize>().map_err(|e| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, format!("invalid --max-output-bytes: {e}"))
                })?;
                idx = idx.saturating_add(2);
            }
            "--max-steps" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--max-steps requires N")
                })?;
                max_steps = v.to_string_lossy().parse::<u64>().map_err(|e| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, format!("invalid --max-steps: {e}"))
                })?;
                idx = idx.saturating_add(2);
            }
            "--allowed-isa" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--allowed-isa requires CSV")
                })?;
                allowed_isa_csv = v.to_string_lossy().into_owned();
                idx = idx.saturating_add(2);
            }
            "--input-utf8" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--input-utf8 requires STR")
                })?;
                input_bytes = v.to_string_lossy().as_bytes().to_vec();
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    format!("unknown `noble-exec eval` argument `{other}`"),
                ));
            }
        }
    }

    let npkg_file = npkg_path.ok_or_else(|| {
        noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--npkg is required")
    })?;
    let base_file = base_ndjson_path.ok_or_else(|| {
        noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--base-ndjson is required")
    })?;
    let symbol = symbol_name.ok_or_else(|| {
        noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--symbol is required")
    })?;
    let isa_str = stmt_isa.ok_or_else(|| {
        noble_execd::error::Failure::new(noble_execd::error::E_USAGE, "--expected-stmt-isa is required")
    })?;
    let _validated_isa = NpkgCoreIsaProfile::parse_strict(&isa_str).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("invalid --expected-stmt-isa `{isa_str}`"),
        )
    })?;
    let stmt_raw = expected_stmt_json.ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "--expected-stmt-json is required for consumer-pinned statement binding",
        )
    })?;
    let stmt_ast = parse_cli_expected_stmt(&stmt_raw)?;

    let npkg_read = noble_execd::io::read_regular_file_bounded(
        &npkg_file,
        noble_witness_check::npkg::NPKG_MAX_FILE_BYTES,
        "eval npkg",
        noble_execd::error::E_IO,
    )?;
    let base_read = noble_execd::io::read_regular_file_bounded(
        &base_file,
        64 * 1024 * 1024,
        "base ndjson",
        noble_execd::error::E_IO,
    )?;
    let checkpoint = checkpoint_base_env(
        &base_read.bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| noble_execd::error::Failure::new(noble_execd::agent_eval::E_EVAL_REPLAY_FAILED, format!("{e}")))?;

    let code_def_name = code_def.ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "--code-def is required: the theorem must be bound to the symbol's exact bytes",
        )
    })?;
    let pin_hex = meaning_closure_hex.ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "--meaning-closure-blake3 is required: the consumer's pinned definitions",
        )
    })?;
    let pin = noble_verify_core::decode_hex32_strict(&pin_hex).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("invalid --meaning-closure-blake3: {e:?}"),
        )
    })?;

    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    expected_statements.insert((isa_str.clone(), symbol.clone()), stmt_ast);
    let mut symbol_bindings: BTreeMap<(String, String), noble_verify_core::DeltaCodeBinding> =
        BTreeMap::new();
    symbol_bindings.insert(
        (isa_str, symbol.clone()),
        noble_verify_core::DeltaCodeBinding {
            code_def: code_def_name,
            code_layout: noble_verify_core::ByteListLayout::FlatU8,
            meaning_closure_blake3: pin,
        },
    );

    let allowed_isa = noble_execd::agent_eval::parse_allowed_isa_csv(&allowed_isa_csv)?;
    let grant = noble_execd::agent_eval::EvalCapGrant::strict(
        max_input_bytes,
        max_output_bytes,
        max_steps,
        allowed_isa,
    );

    let parsed_pqc = match (lms_pubkey_hex, lms_sig_hex) {
        (Some(pk_hex), Some(sig_hex)) => {
            let pk = CoreLmsPk::from_hex(&pk_hex).map_err(|e| {
                noble_execd::error::Failure::new(noble_execd::agent_eval::E_EVAL_LMS_INVALID, format!("{e}"))
            })?;
            let sig = CoreLmsSig::from_hex(&sig_hex).map_err(|e| {
                noble_execd::error::Failure::new(noble_execd::agent_eval::E_EVAL_LMS_INVALID, format!("{e}"))
            })?;
            Some((pk, sig))
        }
        (None, None) => None,
        _ => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_USAGE,
                "provide both --lms-pubkey-hex and --lms-sig-hex together",
            ));
        }
    };

    // Keyless replay authenticates nothing unless the exact exec-text bytes are pinned (H1).
    let exec_text_pin = match exec_text_pin_hex.as_deref() {
        Some(hex) => Some(noble_verify_core::decode_hex32_strict(hex).map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_USAGE,
                format!("invalid --exec-text-blake3: {e:?}"),
            )
        })?),
        None => None,
    };
    let auth = match (&parsed_pqc, exec_text_pin) {
        (Some(_), Some(_)) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_USAGE,
                "pass either --lms-pubkey-hex/--lms-sig-hex or --exec-text-blake3, not both",
            ))
        }
        (Some((pk, sig)), None) => NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        (None, pin) => NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: pin,
            expected_artifact_blake3: None,
        },
    };

    let mut runtime = noble_execd::agent_eval::AgentEvalRuntime::new();
    let receipt = runtime.eval(
        &npkg_read.bytes,
        &checkpoint,
        noble_execd::agent_eval::EvalAdmissionPolicy {
            expected_statements: &expected_statements,
            symbol_bindings: &symbol_bindings,
        },
        &auth,
        &symbol,
        &input_bytes,
        &grant,
    )?;
    let out_json = serde_json::to_string_pretty(&receipt).map_err(|e| {
        noble_execd::error::Failure::new(noble_execd::error::E_PROTOCOL, format!("receipt json: {e}"))
    })?;
    println!("{out_json}");
    Ok(())
}

fn parse_cli_expected_stmt(
    raw: &str,
) -> Result<noble_verify_core::option_b_dag::OptionBNoStdExprAst, noble_execd::error::Failure> {
    noble_pcc_core::tcb_parsers::strict_json_core::validate_strict_json_document(
        raw.as_bytes(),
        noble_pcc_core::tcb_parsers::strict_json_core::STRICT_JSON_MAX_DEPTH,
    )
    .map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            format!("--expected-stmt-json failed Verus strict_json_core validation: {e:?}"),
        )
    })?;
    let val: serde_json::Value = serde_json::from_str(raw).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            format!("invalid --expected-stmt-json: {e}"),
        )
    })?;
    json_to_expr_ast(&val, 0)
}

fn ensure_exact_keys(
    obj: &serde_json::Map<String, serde_json::Value>,
    kind: &str,
    expected: &[&str],
) -> Result<(), noble_execd::error::Failure> {
    if obj.len() != expected.len() || !obj.keys().all(|k| expected.contains(&k.as_str())) {
        return Err(noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            format!("expected statement AST `{kind}` has unexpected or missing JSON keys"),
        ));
    }
    Ok(())
}

fn json_to_expr_ast(
    val: &serde_json::Value,
    depth: usize,
) -> Result<noble_verify_core::option_b_dag::OptionBNoStdExprAst, noble_execd::error::Failure> {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    if depth > noble_pcc_core::tcb_parsers::strict_json_core::STRICT_JSON_MAX_DEPTH {
        return Err(noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "expected statement AST nesting exceeded STRICT_JSON_MAX_DEPTH",
        ));
    }
    let obj = val.as_object().ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "expected statement AST node must be JSON object",
        )
    })?;
    let kind = obj.get("kind").and_then(|v| v.as_str()).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            "expected statement AST node missing string `kind`",
        )
    })?;
    match kind {
        "bvar" => {
            ensure_exact_keys(obj, "bvar", &["kind", "idx"])?;
            Ok(OptionBNoStdExprAst::BVar(
                obj.get("idx").and_then(|v| v.as_u64()).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                        "bvar missing u64 idx",
                    )
                })?,
            ))
        }
        "sort" => {
            ensure_exact_keys(obj, "sort", &["kind", "level"])?;
            Ok(OptionBNoStdExprAst::Sort(
                obj.get("level").and_then(|v| v.as_u64()).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                        "sort missing u64 level",
                    )
                })?,
            ))
        }
        "const" => {
            ensure_exact_keys(obj, "const", &["kind", "name"])?;
            Ok(OptionBNoStdExprAst::Const(
                obj.get("name")
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| {
                        noble_execd::error::Failure::new(
                            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                            "const missing name",
                        )
                    })?
                    .to_string(),
            ))
        }
        "nat" => {
            let key = if obj.contains_key("value") {
                ensure_exact_keys(obj, "nat", &["kind", "value"])?;
                "value"
            } else {
                ensure_exact_keys(obj, "nat", &["kind", "name"])?;
                "name"
            };
            let s = obj.get(key).and_then(|v| v.as_str()).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "nat missing decimal string value",
                )
            })?;
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "nat value must be non-empty ASCII decimal digits",
                ));
            }
            Ok(OptionBNoStdExprAst::NatVal(s.to_string()))
        }
        "str" => {
            let key = if obj.contains_key("value") {
                ensure_exact_keys(obj, "str", &["kind", "value"])?;
                "value"
            } else {
                ensure_exact_keys(obj, "str", &["kind", "name"])?;
                "name"
            };
            let s = obj.get(key).and_then(|v| v.as_str()).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "str missing string value",
                )
            })?;
            Ok(OptionBNoStdExprAst::StrVal(s.to_string()))
        }
        "app" => {
            ensure_exact_keys(obj, "app", &["kind", "fn", "arg"])?;
            let f = obj.get("fn").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "app missing fn",
                )
            })?;
            let a = obj.get("arg").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "app missing arg",
                )
            })?;
            Ok(OptionBNoStdExprAst::App(
                Box::new(json_to_expr_ast(f, depth + 1)?),
                Box::new(json_to_expr_ast(a, depth + 1)?),
            ))
        }
        "forall" => {
            ensure_exact_keys(obj, "forall", &["kind", "ty", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "forall missing ty",
                )
            })?;
            let body = obj.get("body").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "forall missing body",
                )
            })?;
            Ok(OptionBNoStdExprAst::ForallE {
                ty: Box::new(json_to_expr_ast(ty, depth + 1)?),
                body: Box::new(json_to_expr_ast(body, depth + 1)?),
            })
        }
        "lam" => {
            ensure_exact_keys(obj, "lam", &["kind", "ty", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "lam missing ty",
                )
            })?;
            let body = obj.get("body").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "lam missing body",
                )
            })?;
            Ok(OptionBNoStdExprAst::Lam {
                ty: Box::new(json_to_expr_ast(ty, depth + 1)?),
                body: Box::new(json_to_expr_ast(body, depth + 1)?),
            })
        }
        "let" => {
            ensure_exact_keys(obj, "let", &["kind", "ty", "val", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "let missing ty",
                )
            })?;
            let val_node = obj.get("val").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "let missing val",
                )
            })?;
            let body = obj.get("body").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "let missing body",
                )
            })?;
            Ok(OptionBNoStdExprAst::LetE {
                ty: Box::new(json_to_expr_ast(ty, depth + 1)?),
                val: Box::new(json_to_expr_ast(val_node, depth + 1)?),
                body: Box::new(json_to_expr_ast(body, depth + 1)?),
            })
        }
        "proj" => {
            ensure_exact_keys(obj, "proj", &["kind", "type_name", "idx", "struct_expr"])?;
            let type_name = obj
                .get("type_name")
                .and_then(|v| v.as_str())
                .ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                        "proj missing string type_name",
                    )
                })?
                .to_string();
            let idx = obj.get("idx").and_then(|v| v.as_u64()).ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "proj missing u64 idx",
                )
            })?;
            let struct_expr = obj.get("struct_expr").ok_or_else(|| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
                    "proj missing struct_expr",
                )
            })?;
            Ok(OptionBNoStdExprAst::Proj {
                type_name,
                idx,
                struct_expr: Box::new(json_to_expr_ast(struct_expr, depth + 1)?),
            })
        }
        other => Err(noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT,
            format!("unsupported expected statement AST kind `{other}`"),
        )),
    }
}

fn run_mcp_eval_subcommand(
    raw_args: &[std::ffi::OsString],
) -> Result<(), noble_execd::error::Failure> {
    use noble_verify_core::lean_kernel_nostd::{
        checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
    };

    let mut base_ndjson_path: Option<std::path::PathBuf> = None;
    let mut policy_json_path: Option<std::path::PathBuf> = None;
    let mut cache_capacity: usize = noble_execd::agent_eval::DEFAULT_EVAL_CACHE_CAPACITY;
    let mut idx = 2usize;

    while let Some(arg_os) = raw_args.get(idx) {
        let arg = arg_os.to_string_lossy();
        match arg.as_ref() {
            "--help" | "-h" => {
                eprintln!(
                    "Usage: noble-exec mcp-eval --base-ndjson PATH --policy-json PATH [--cache-capacity N]"
                );
                std::process::exit(0);
            }
            "--base-ndjson" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--base-ndjson requires PATH",
                    )
                })?;
                base_ndjson_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            "--policy-json" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--policy-json requires PATH",
                    )
                })?;
                policy_json_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            "--cache-capacity" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--cache-capacity requires N",
                    )
                })?;
                cache_capacity = v.to_string_lossy().parse::<usize>().map_err(|e| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        format!("invalid --cache-capacity: {e}"),
                    )
                })?;
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    format!("unknown `noble-exec mcp-eval` argument `{other}`"),
                ));
            }
        }
    }

    let base_file = base_ndjson_path.ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "--base-ndjson PATH is required for `noble-exec mcp-eval`",
        )
    })?;

    let base_read = noble_execd::io::read_regular_file_bounded(
        &base_file,
        noble_execd::mcp_eval_server::MAX_MCP_BASE_NDJSON_BYTES,
        "mcp base ndjson",
        noble_execd::error::E_IO,
    )?;
    let checkpoint = checkpoint_base_env(
        &base_read.bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
            format!("{e}"),
        )
    })?;

    let policy_file = policy_json_path.ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "--policy-json PATH is required: statements, code bindings and the trusted publisher key are server-owned",
        )
    })?;
    let policy_read = noble_execd::io::read_regular_file_bounded(
        &policy_file,
        noble_execd::mcp_eval_server::MAX_MCP_POLICY_JSON_BYTES,
        "mcp policy json",
        noble_execd::error::E_IO,
    )?;
    let policy = noble_execd::mcp_eval_server::McpEvalPolicy::from_json_bytes(&policy_read.bytes)?;

    let mut server = noble_execd::mcp_eval_server::McpEvalServer::with_capacity(
        checkpoint,
        policy,
        cache_capacity,
    )?;
    server.serve_stdio()
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    if raw_args.get(1).is_some_and(|a| a == "eval") {
        return run_eval_subcommand(&raw_args);
    }
    if raw_args.get(1).is_some_and(|a| a == "mcp-eval") {
        return run_mcp_eval_subcommand(&raw_args);
    }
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

    #[test]
    fn parse_cli_expected_stmt_enforces_strict_json_and_supports_all_ast_variants() {
        use noble_verify_core::option_b_dag::OptionBNoStdExprAst;

        // Duplicate JSON keys MUST fail closed via Verus strict_json_core!
        let dup = r#"{"kind":"sort","level":0,"level":1}"#;
        let err_dup = parse_cli_expected_stmt(dup).expect_err("duplicate key MUST fail closed");
        assert_eq!(err_dup.code(), noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT);

        // Unexpected extra keys MUST fail closed!
        let extra = r#"{"kind":"sort","level":0,"idx":99}"#;
        let err_extra = parse_cli_expected_stmt(extra).expect_err("extra key MUST fail closed");
        assert_eq!(err_extra.code(), noble_execd::agent_eval::E_EVAL_UNBOUND_STATEMENT);

        // LetE, Proj, NatVal, StrVal all parse cleanly:
        let let_ast = parse_cli_expected_stmt(
            r#"{"kind":"let","ty":{"kind":"const","name":"Nat"},"val":{"kind":"nat","value":"42"},"body":{"kind":"bvar","idx":0}}"#,
        )
        .expect("LetE + NatVal must parse");
        assert_eq!(
            let_ast,
            OptionBNoStdExprAst::LetE {
                ty: Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
                val: Box::new(OptionBNoStdExprAst::NatVal("42".to_string())),
                body: Box::new(OptionBNoStdExprAst::BVar(0)),
            }
        );

        let proj_ast = parse_cli_expected_stmt(
            r#"{"kind":"proj","type_name":"Prod","idx":1,"struct_expr":{"kind":"str","name":"hello"}}"#,
        )
        .expect("Proj + StrVal must parse");
        assert_eq!(
            proj_ast,
            OptionBNoStdExprAst::Proj {
                type_name: "Prod".to_string(),
                idx: 1,
                struct_expr: Box::new(OptionBNoStdExprAst::StrVal("hello".to_string())),
            }
        );
    }

    fn locate_compiled_noble_exec_bin() -> std::path::PathBuf {
        if let Some(p) = std::env::var_os("CARGO_BIN_EXE_noble-exec") {
            let pb = std::path::PathBuf::from(p);
            if pb.is_file() {
                return pb;
            }
        }
        let cur = std::env::current_exe().expect("current_exe");
        let target_profile_dir = cur
            .parent()
            .and_then(|p| p.parent())
            .expect("target/<profile> dir");
        let candidate = target_profile_dir.join("noble-exec");
        if candidate.is_file() {
            return candidate;
        }
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| std::ffi::OsString::from("cargo"));
        let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let status = std::process::Command::new(cargo_bin)
            .args(["--offline", "build", "--manifest-path"])
            .arg(&manifest)
            .args(["--bin", "noble-exec"])
            .status()
            .expect("build noble-exec binary");
        assert!(status.success(), "cargo build --bin noble-exec must succeed");
        assert!(
            candidate.is_file(),
            "compiled noble-exec binary missing at {}",
            candidate.display()
        );
        candidate
    }

    #[test]
    fn live_subprocess_noble_exec_mcp_eval_e2e_handshake_warm_revoke_and_adversarial_attacks() {
        use std::io::{BufReader, Write as _};
        use std::process::{Command, Stdio};

        use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
        use noble_execd::agent_eval::{
            E_EVAL_CAP_INPUT_EXCEEDED, E_EVAL_LMS_INVALID, E_EVAL_WX_VIOLATION,
        };
        use noble_execd::mcp_eval_server::{
            expr_ast_to_json, read_next_mcp_frame, write_mcp_frame, McpFrameFormat,
            E_MCP_DUPLICATE_JSON_KEY, E_MCP_FRAME_TOO_LARGE, E_MCP_POLICY_FROM_CALLER_FORBIDDEN,
            E_MCP_UNKNOWN_TOOL, JSONRPC_INVALID_REQUEST, JSONRPC_METHOD_NOT_FOUND,
            MAX_MCP_FRAME_BYTES, MCP_SERVER_NAME,
        };
        use noble_pcc::pqc_lms::{
            shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5,
            LMS_TREE_HEIGHT,
        };
        use noble_pcc_core::elf64_loader::{
            ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64,
            ET_DYN, EV_CURRENT, PF_R, PF_W, PF_X, PT_LOAD,
        };
        use noble_verify_core::npkg_core::{
            NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode,
        };
        use noble_verify_core::npkg_v3_core::{
            build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3BuildInputs,
            NpkgV3BuildSymbol, E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
        };
        use noble_verify_core::encode_hex;

        const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
        const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
        const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
        const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

        fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn chain_step(
            tree_i: &[u8; 16],
            q_be: &[u8; 4],
            i: u16,
            j: u8,
            tmp: &[u8; 32],
        ) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(tmp);
            shake256_32(&buf)
        }

        fn build_signer(tree_i: [u8; 16], seed: [u8; 32]) -> (Vec<u8>, [[u8; 32]; 64]) {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..LMS_MAX_LEAVES {
                let q_be = q.to_be_bytes();
                let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
                kc_buf[0..16].copy_from_slice(&tree_i);
                kc_buf[16..20].copy_from_slice(&q_be);
                kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
                for i in 0..LMOTS_P {
                    let i_u16 = u16::try_from(i).expect("fits");
                    let mut tmp = ots_secret(&seed, &tree_i, q, i_u16);
                    for j in 0u8..255u8 {
                        tmp = chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                    }
                    let off = 22 + i * 32;
                    kc_buf[off..off + 32].copy_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_buf);
                let mut leaf_buf = [0u8; 54];
                leaf_buf[0..16].copy_from_slice(&tree_i);
                leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
                leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
                leaf_buf[22..54].copy_from_slice(&kc);
                nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("fits")] = shake256_32(&leaf_buf);
            }
            for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("fits")).rev() {
                let mut intr_buf = [0u8; 86];
                intr_buf[0..16].copy_from_slice(&tree_i);
                intr_buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
                intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
                intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
                intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_buf);
            }
            let mut pk = vec![0u8; 56];
            pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            pk[8..24].copy_from_slice(&tree_i);
            pk[24..56].copy_from_slice(&nodes[1]);
            (pk, nodes)
        }

        fn sign_msg(
            tree_i: &[u8; 16],
            seed: &[u8; 32],
            nodes: &[[u8; 32]; 64],
            q: u32,
            c: [u8; 32],
            msg: &[u8],
        ) -> Vec<u8> {
            let q_be = q.to_be_bytes();
            let mut q_buf = Vec::with_capacity(54 + msg.len());
            q_buf.extend_from_slice(tree_i);
            q_buf.extend_from_slice(&q_be);
            q_buf.extend_from_slice(&LMS_D_MESG);
            q_buf.extend_from_slice(&c);
            q_buf.extend_from_slice(msg);
            let q_hash = shake256_32(&q_buf);
            let mut cksum: u16 = 0;
            for &b in &q_hash {
                cksum = cksum.wrapping_add(255u16 - u16::from(b));
            }
            let mut digits = [0u8; LMOTS_P];
            digits[0..32].copy_from_slice(&q_hash);
            digits[32] = (cksum >> 8) as u8;
            digits[33] = (cksum & 0xff) as u8;

            let mut raw = Vec::with_capacity(1292);
            raw.extend_from_slice(&q_be);
            raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw.extend_from_slice(&c);
            for (i, &a) in digits.iter().enumerate() {
                let i_u16 = u16::try_from(i).expect("fits");
                let mut tmp = ots_secret(seed, tree_i, q, i_u16);
                for j in 0..a {
                    tmp = chain_step(tree_i, &q_be, i_u16, j, &tmp);
                }
                raw.extend_from_slice(&tmp);
            }
            raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
            for _ in 0..LMS_TREE_HEIGHT {
                raw.extend_from_slice(&nodes[node_idx ^ 1]);
                node_idx /= 2;
            }
            raw
        }

        fn build_elf(wx: bool, code: &[u8]) -> Vec<u8> {
            let text_off = 4096usize;
            let mut elf = vec![0u8; text_off + code.len()];
            elf[0..4].copy_from_slice(&ELF_MAGIC);
            elf[4] = ELFCLASS64;
            elf[5] = ELFDATA2LSB;
            elf[6] = EV_CURRENT;
            elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
            elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            elf[20..24].copy_from_slice(&1u32.to_le_bytes());
            elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
            elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
            elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
            elf[56..58].copy_from_slice(&1u16.to_le_bytes());
            let ph = ELF64_EHDR_SIZE;
            let flags = if wx { PF_R | PF_W | PF_X } else { PF_R | PF_X };
            let clen = code.len() as u64;
            elf[ph..ph + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            elf[ph + 4..ph + 8].copy_from_slice(&flags.to_le_bytes());
            elf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
            elf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
            elf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
            elf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes());
            elf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes());
            elf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes());
            elf[text_off..text_off + code.len()].copy_from_slice(code);
            elf
        }

        // Real Lean 4.35 code-bound proof (noble-code-bind-fixture): the theorem is about the
        // symbol's exact bytes against the operator's pinned specification.
        let fixture = CodeBindFixture::get();
        let honest = x86_nop_padded(16);
        let honest_nld1 = fixture.proof_for(&honest).nld1.clone();

        let make_v3 = |salt: u8, code: &[u8], nld1: &[u8]| -> Vec<u8> {
            let mut exec_text = code.to_vec();
            exec_text.resize(code.len().max(32), 0x90u8);
            let payload = build_elf(false, &exec_text);
            let syms = [NpkgV3BuildSymbol {
                name: "ai_eval_kernel",
                exec_offset: 0,
                size_bytes: u32::try_from(code.len()).expect("symbol size fits u32"),
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                spec_id: [salt; 32],
                target_root: X86_ROOT,
                nld1_bytes: nld1,
            }];
            build_npkg_v3_bytes(&NpkgV3BuildInputs {
                layout: NpkgFatLayoutMode::SingleIsa,
                elf_kind: NpkgElfKind::Dyn,
                spec_id: [salt; 32],
                contract_id: [0x22; 32],
                abi_id: [0x33; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: &exec_text,
                payload_bytes: &payload,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &syms,
            })
            .expect("v3 npkg")
        };

        let clean_npkg = make_v3(0x51, &honest, &honest_nld1);
        let mut wx_npkg = make_v3(0x52, &honest, &honest_nld1);
        let pay_off = usize::try_from(u64::from_le_bytes(
            wx_npkg[176..184].try_into().expect("pay_off"),
        ))
        .expect("fits");
        let pay_len = usize::try_from(u64::from_le_bytes(
            wx_npkg[184..192].try_into().expect("pay_len"),
        ))
        .expect("fits");
        let p_flags_off = pay_off + ELF64_EHDR_SIZE + 4;
        let wx_flags = PF_R | PF_W | PF_X;
        wx_npkg[p_flags_off..p_flags_off + 4].copy_from_slice(&wx_flags.to_le_bytes());
        let new_pay_b3 = *blake3::hash(&wx_npkg[pay_off..pay_off + pay_len]).as_bytes();
        wx_npkg[112..144].copy_from_slice(&new_pay_b3);
        wx_npkg[320..352].copy_from_slice(&new_pay_b3);
        let new_hdr_b3 = *blake3::hash(&wx_npkg[0..480]).as_bytes();
        wx_npkg[480..512].copy_from_slice(&new_hdr_b3);
        // Correctly signed package whose bytes are not the bytes its proof is about.
        let mut swapped_code = honest.clone();
        swapped_code[0] = 0xcc;
        let swapped_npkg = make_v3(0x53, &swapped_code, &honest_nld1);

        let clean_npkg_hex = encode_hex(&clean_npkg);
        let clean_npkg_b3 = blake3::hash(&clean_npkg).to_hex().to_string();
        let msg_of = |npkg: &[u8]| {
            verify_npkg_v3_structural_bytes(npkg)
                .expect("structural")
                .canonical_lms_signing_message_v3()
        };

        let prod_tree_i = [0x61u8; 16];
        let prod_seed = [0x62u8; 32];
        let (prod_pk, prod_nodes) = build_signer(prod_tree_i, prod_seed);
        let prod_sig = sign_msg(&prod_tree_i, &prod_seed, &prod_nodes, 0, [0x11; 32], &msg_of(&clean_npkg));
        let swapped_sig =
            sign_msg(&prod_tree_i, &prod_seed, &prod_nodes, 1, [0x12; 32], &msg_of(&swapped_npkg));

        let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        let (dev_pk, dev_nodes) = build_signer(dev_tree_i, dev_seed);
        let dev_sig = sign_msg(&dev_tree_i, &dev_seed, &dev_nodes, 0, [0x22; 32], &msg_of(&clean_npkg));

        let mut forged_zero_sig = vec![0u8; 1292];
        forged_zero_sig[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        forged_zero_sig[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());

        // Operator policy: statements, code bindings and the trusted publisher (H2).
        let binding = fixture.x86_binding();
        let policy_json = serde_json::json!({
            "expected_statements": [{
                "isa": "x86_64-avx2",
                "symbol": "ai_eval_kernel",
                "ast": expr_ast_to_json(&CodeBindFixture::x86_statement()),
            }],
            "symbol_bindings": [{
                "isa": "x86_64-avx2",
                "symbol": "ai_eval_kernel",
                "code_def": binding.code_def,
                "code_layout": "flat_u8",
                "meaning_closure_blake3": encode_hex(&binding.meaning_closure_blake3),
            }],
            "trusted_publisher": { "lms_pubkey_hex": encode_hex(&prod_pk) },
        });

        // Write the base export and policy to a private temp dir and spawn the REAL compiled
        // `noble-exec mcp-eval`.
        let temp_dir = std::env::temp_dir().join(format!(
            "noble-exec-mcp-e2e-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&temp_dir);
        std::fs::create_dir_all(&temp_dir).expect("mkdir temp");
        let base_path = temp_dir.join("base.ndjson");
        std::fs::write(&base_path, fixture.base_ndjson.as_bytes()).expect("write base.ndjson");
        let policy_path = temp_dir.join("policy.json");
        std::fs::write(&policy_path, serde_json::to_vec(&policy_json).expect("policy bytes"))
            .expect("write policy.json");

        let bin_path = locate_compiled_noble_exec_bin();
        let mut child = Command::new(&bin_path)
            .arg("mcp-eval")
            .arg("--base-ndjson")
            .arg(&base_path)
            .arg("--policy-json")
            .arg(&policy_path)
            .arg("--cache-capacity")
            .arg("16")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn noble-exec mcp-eval");

        let mut stdin = child.stdin.take().expect("child stdin");
        let stdout = child.stdout.take().expect("child stdout");
        let mut out_reader = BufReader::new(stdout);

        let send_and_recv = |stdin: &mut std::process::ChildStdin,
                             out_reader: &mut BufReader<std::process::ChildStdout>,
                             fmt: McpFrameFormat,
                             raw: &[u8]|
         -> serde_json::Value {
            write_mcp_frame(stdin, fmt, raw).expect("write frame to child");
            let (got_fmt, got_bytes) = read_next_mcp_frame(out_reader)
                .expect("read frame from child")
                .expect("expected response frame");
            assert_eq!(got_fmt, fmt, "server must reply in matching framing mode");
            serde_json::from_slice(&got_bytes).expect("valid JSON-RPC response")
        };
        let admit_req = |id: u64,
                         npkg_hex: &str,
                         auth: serde_json::Value,
                         max_input_bytes: u64,
                         input_utf8: &str|
         -> serde_json::Value {
            serde_json::json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "tools/call",
                "params": {
                    "name": "noble_eval_admit_digest",
                    "arguments": {
                        "npkg_hex": npkg_hex,
                        "symbol": "ai_eval_kernel",
                        "auth": auth,
                        "cap_grant": {
                            "max_input_bytes": max_input_bytes,
                            "max_output_bytes": 256,
                            "max_steps": 2_000_000,
                            "allowed_isa": ["x86_64-avx2"]
                        },
                        "input_utf8": input_utf8
                    }
                }
            })
        };
        let lms = |sig: &[u8]| serde_json::json!({ "mode": "lms", "signature_hex": encode_hex(sig) });
        let to_vec = |v: &serde_json::Value| serde_json::to_vec(v).expect("request bytes");

        // 1. Handshake over Content-Length LSP framing + notification + newline tools/list
        let init_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::ContentLength,
            br#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        );
        assert_eq!(init_resp["result"]["serverInfo"]["name"], MCP_SERVER_NAME);

        // Notification produces zero output frame.
        write_mcp_frame(
            &mut stdin,
            McpFrameFormat::NewlineDelimited,
            br#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
        )
        .expect("write notification");

        let list_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            br#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
        );
        let tools = list_resp["result"]["tools"].as_array().expect("tools array");
        assert_eq!(tools.len(), 4);
        assert!(tools.iter().any(|t| t["name"] == "noble_eval_admit_digest"));

        // 2. Inspect (.npkg v3 header/symbols/W^X without executing -> admitted: false)
        let inspect_req = serde_json::to_vec(&serde_json::json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "noble_eval_inspect",
                "arguments": { "npkg_hex": clean_npkg_hex }
            }
        }))
        .expect("inspect req");
        let inspect_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::ContentLength,
            &inspect_req,
        );
        assert_eq!(inspect_resp["result"]["structuredContent"]["admitted"], false);
        assert_eq!(inspect_resp["result"]["structuredContent"]["elf_wx_clean"], true);

        // 3. Cold production-LMS admit + warm cached hit (< 2 ms); the output is a digest.
        let prod_req = to_vec(&admit_req(4, &clean_npkg_hex, lms(&prod_sig), 64, "live-subproc-eval"));
        let cold_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &prod_req,
        );
        let cold_sc = &cold_resp["result"]["structuredContent"];
        assert_eq!(cold_sc["cache_hit"], false, "{cold_resp}");
        assert_eq!(cold_sc["admitted"], true);
        assert_eq!(cold_sc["code_executed"], false);
        assert_eq!(cold_sc["is_independent_kernel_verified"], false);
        let expected_output_hex = cold_sc["output_hex"].as_str().expect("output_hex").to_string();

        let warm_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::ContentLength,
            &prod_req,
        );
        let warm_sc = &warm_resp["result"]["structuredContent"];
        assert_eq!(warm_sc["cache_hit"], true);
        assert_eq!(warm_sc["output_hex"], expected_output_hex);
        assert_eq!(warm_sc["is_independent_kernel_verified"], false);
        let warm_total_us = warm_sc["warm_total_us"].as_u64().expect("warm_total_us");
        assert!(
            warm_total_us < 2_000,
            "warm MCP eval latency {warm_total_us} us exceeded < 2,000 us target"
        );

        // 4. Stats check before revoke
        let stats_req = br#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"noble_eval_stats","arguments":{}}}"#;
        let stats_before = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            stats_req,
        );
        assert_eq!(stats_before["result"]["structuredContent"]["cache_occupancy"], 1);
        assert_eq!(stats_before["result"]["structuredContent"]["cold_admissions"], 1);
        assert_eq!(stats_before["result"]["structuredContent"]["warm_hits"], 1);

        // 5. Adversarial Attack 1: Forged all-zero LMS signature AFTER a warm hit!
        let forged_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(6, &clean_npkg_hex, lms(&forged_zero_sig), 64, "forged")),
        );
        assert_eq!(forged_resp["error"]["data"]["error_code"], E_EVAL_LMS_INVALID);

        // 6. Adversarial Attack 2: Duplicate JSON keys in `params`!
        let dup_raw = br#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"noble_eval_stats","name":"noble_eval_revoke","arguments":{}}}"#;
        let dup_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            dup_raw,
        );
        assert_eq!(dup_resp["error"]["code"], JSONRPC_INVALID_REQUEST);
        assert_eq!(dup_resp["error"]["data"]["error_code"], E_MCP_DUPLICATE_JSON_KEY);

        // 7. Adversarial Attack 3: Oversized frames (> 4 MiB) over BOTH newline AND Content-Length framing!
        let mut oversized_line = vec![b' '; MAX_MCP_FRAME_BYTES + 128];
        oversized_line.push(b'\n');
        stdin.write_all(&oversized_line).expect("write oversized line");
        stdin.flush().expect("flush oversized");
        let (ov_fmt, ov_bytes) = read_next_mcp_frame(&mut out_reader)
            .expect("read oversized err")
            .expect("some err");
        assert_eq!(ov_fmt, McpFrameFormat::NewlineDelimited);
        let ov_resp: serde_json::Value = serde_json::from_slice(&ov_bytes).expect("ov json");
        assert_eq!(ov_resp["error"]["code"], JSONRPC_INVALID_REQUEST);
        assert_eq!(ov_resp["error"]["data"]["error_code"], E_MCP_FRAME_TOO_LARGE);

        let oversized_cl_len = MAX_MCP_FRAME_BYTES + 64;
        let cl_hdr = format!("Content-Length: {oversized_cl_len}\r\n\r\n");
        stdin.write_all(cl_hdr.as_bytes()).expect("write oversized cl hdr");
        let chunk = [b'x'; 8192];
        let mut rem = oversized_cl_len;
        while rem > 0 {
            let n = rem.min(chunk.len());
            stdin.write_all(&chunk[..n]).expect("write oversized cl body");
            rem -= n;
        }
        stdin.flush().expect("flush oversized cl");
        let (ov_cl_fmt, ov_cl_bytes) = read_next_mcp_frame(&mut out_reader)
            .expect("read oversized cl err")
            .expect("some cl err");
        assert_eq!(ov_cl_fmt, McpFrameFormat::ContentLength);
        let ov_cl_resp: serde_json::Value = serde_json::from_slice(&ov_cl_bytes).expect("ov cl json");
        assert_eq!(ov_cl_resp["error"]["code"], JSONRPC_INVALID_REQUEST);
        assert_eq!(ov_cl_resp["error"]["data"]["error_code"], E_MCP_FRAME_TOO_LARGE);

        // 8. Adversarial Attack 4: the caller supplies its own (DEV CI) public key!
        let dev_auth = serde_json::json!({
            "mode": "lms",
            "pubkey_hex": encode_hex(&dev_pk),
            "signature_hex": encode_hex(&dev_sig)
        });
        let dev_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(8, &clean_npkg_hex, dev_auth, 64, "dev")),
        );
        assert_eq!(
            dev_resp["error"]["data"]["error_code"],
            E_MCP_POLICY_FROM_CALLER_FORBIDDEN
        );

        // 9. Adversarial Attack 5: the caller supplies its own `expected_statements`!
        let mut stmt_req = admit_req(9, &clean_npkg_hex, lms(&prod_sig), 64, "stmt");
        stmt_req["params"]["arguments"]["expected_statements"] = serde_json::Value::Null;
        let unbound_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&stmt_req),
        );
        assert_eq!(
            unbound_resp["error"]["data"]["error_code"],
            E_MCP_POLICY_FROM_CALLER_FORBIDDEN
        );

        // 10. Adversarial Attack 6: W+X ELF payload!
        let wx_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(10, &encode_hex(&wx_npkg), lms(&prod_sig), 64, "wx")),
        );
        assert_eq!(wx_resp["error"]["data"]["error_code"], E_EVAL_WX_VIOLATION);

        // 11. Adversarial Attack 7: Capability input overshoot!
        let big_in_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(
                11,
                &clean_npkg_hex,
                lms(&prod_sig),
                8,
                "this-input-exceeds-eight-bytes",
            )),
        );
        assert_eq!(big_in_resp["error"]["data"]["error_code"], E_EVAL_CAP_INPUT_EXCEEDED);

        // 12. Adversarial Attack 8: Unknown tool name!
        let unknown_tool_req = br#"{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"shell_exec_unverified","arguments":{}}}"#;
        let unknown_tool_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            unknown_tool_req,
        );
        assert_eq!(unknown_tool_resp["error"]["code"], JSONRPC_METHOD_NOT_FOUND);
        assert_eq!(unknown_tool_resp["error"]["data"]["error_code"], E_MCP_UNKNOWN_TOOL);

        // 13. Adversarial Attack 9: keyless proof-replay mode (H1/H2)!
        let keyless_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(
                13,
                &clean_npkg_hex,
                serde_json::json!({ "mode": "proof_replay_pins" }),
                64,
                "keyless",
            )),
        );
        assert_eq!(keyless_resp["error"]["data"]["error_code"], E_NPKG_V3_UNAUTHENTICATED);

        // 14. Adversarial Attack 10: correctly signed, but the proof is about other bytes (C1)!
        let swapped_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &to_vec(&admit_req(14, &encode_hex(&swapped_npkg), lms(&swapped_sig), 64, "swap")),
        );
        assert_eq!(
            swapped_resp["error"]["data"]["error_code"],
            E_NPKG_V3_CODE_BINDING_MISMATCH
        );

        // 15. Revoke cached handle -> re-admit MUST be cold while the server stays alive.
        let revoke_req = serde_json::to_vec(&serde_json::json!({
            "jsonrpc": "2.0",
            "id": 15,
            "method": "tools/call",
            "params": {
                "name": "noble_eval_revoke",
                "arguments": { "npkg_blake3": clean_npkg_b3 }
            }
        }))
        .expect("revoke");
        let revoke_resp = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            &revoke_req,
        );
        assert_eq!(revoke_resp["result"]["structuredContent"]["revoked"], true);
        assert_eq!(revoke_resp["result"]["structuredContent"]["evicted_handles"], 1);

        let readmit_cold = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::ContentLength,
            &prod_req,
        );
        assert_eq!(readmit_cold["result"]["structuredContent"]["admitted"], true);
        assert_eq!(readmit_cold["result"]["structuredContent"]["cache_hit"], false);
        assert_eq!(readmit_cold["result"]["structuredContent"]["output_hex"], expected_output_hex);

        // Final stats: 11 rejected attacks, 1 revocation, 2 cold admissions, 1 warm hit.
        let stats_after = send_and_recv(
            &mut stdin,
            &mut out_reader,
            McpFrameFormat::NewlineDelimited,
            stats_req,
        );
        let st = &stats_after["result"]["structuredContent"];
        assert_eq!(st["rejected_attacks"], 11);
        assert_eq!(st["revocations"], 1);
        assert_eq!(st["cold_admissions"], 2);
        assert_eq!(st["warm_hits"], 1);
        assert_eq!(st["active_handle_count"], 1);

        drop(stdin);
        let status = child.wait().expect("wait noble-exec mcp-eval");
        assert!(status.success(), "noble-exec mcp-eval must exit 0 on clean EOF");
        let _ = std::fs::remove_dir_all(&temp_dir);
    }
}
