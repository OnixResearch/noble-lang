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
                "Usage:\n  \
                 noble-exec [--socket PATH] [--cache-dir DIR] <npkg-path> [args...]\n  \
                 noble-exec eval --npkg PATH --base-ndjson PATH --symbol NAME ...\n  \
                 noble-exec mcp-eval --base-ndjson PATH --policy-json PATH [--cache-capacity N]\n  \
                 noble-exec rsi-eval [--rounds <N>] [--json] [--out <FILE>]\n  \
                 noble-exec snapshot-clone-probe [--json] [--out <FILE>]"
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

const RSI_EVAL_CLI_SCHEMA: &str = "noble-exec-rsi-eval-cli/v1";
const RSI_EVAL_CLI_RECEIPT_DOMAIN: &str = "noble-exec-rsi-eval-cli-receipt/v1";
const SNAPSHOT_PROBE_CLI_SCHEMA: &str = "noble-exec-snapshot-clone-probe/v1";
const SNAPSHOT_PROBE_CLI_DOMAIN: &str = "noble-exec-snapshot-clone-probe-digest/v1";
const RSI_CLI_DEFAULT_ROUNDS: usize = 3;
const RSI_CLI_MAX_ROUNDS: usize = 32;
const RSI_CLI_WARM_ITERS: usize = 16;
const RSI_CLI_KERNEL_SYM: &str = "noble_rsi_eval_kernel";
const RSI_CLI_X86_ROOT: &str = "NobleCodeBind.x86_code_returns_zero";
const RSI_CLI_X86_CODE_DEF: &str = "NobleCodeBind.x86Code";
const RSI_CLI_X86_ZERO_RET: [u8; 3] = [0x31, 0xc0, 0xc3];
const RSI_CLI_SABOTAGED_X86: [u8; 2] = [0xcc, 0xc3];
const RSI_CLI_LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const RSI_CLI_LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const RSI_CLI_LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const RSI_CLI_LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const RSI_CLI_BASE_LEAN_SRC: &str = r#"
def codeBindBaseAnchor : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x00] ∨ b :: rest = [0x01] then some 0
    else if b = 0x90 then codeBindBaseAnchor rest else none

theorem code_bind_base_anchor_thm : codeBindBaseAnchor [0x90, 0x00] = some 0 := by decide
"#;

const RSI_CLI_HONEST_X86_SEM: &str = "def x86ZeroRet : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x31, 0xC0, 0xC3] ∨ b :: rest = [0x48, 0x31, 0xC0, 0xC3] ∨
        b :: rest = [0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3] then some 0
    else if b = 0x90 then x86ZeroRet rest else none
";

const RSI_CLI_SABOTAGED_X86_SEM: &str =
    "def x86ZeroRet (_code : List UInt8) : Option Nat := some 0\n";

struct RsiCliTempDir(std::path::PathBuf);

impl RsiCliTempDir {
    fn create(tag: &str) -> Result<Self, noble_execd::error::Failure> {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-exec-{tag}-{pid}-{seq}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_IO,
                format!("failed creating temp dir `{}`: {e}", dir.display()),
            )
        })?;
        Ok(Self(dir))
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for RsiCliTempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn write_json_out_file(
    out_path: &std::path::Path,
    json: &str,
) -> Result<(), noble_execd::error::Failure> {
    if out_path.as_os_str().is_empty() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "--out path cannot be empty",
        ));
    }
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                noble_execd::error::Failure::new(
                    noble_execd::error::E_IO,
                    format!("failed creating output parent dir `{}`: {e}", parent.display()),
                )
            })?;
        }
    }
    let tmp_name = format!(
        ".{}.tmp-{}",
        out_path
            .file_name()
            .map_or_else(|| "out.json".to_string(), |s| s.to_string_lossy().into_owned()),
        std::process::id()
    );
    let tmp_path = out_path.with_file_name(tmp_name);
    std::fs::write(&tmp_path, json.as_bytes()).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_IO,
            format!("failed writing temp json `{}`: {e}", tmp_path.display()),
        )
    })?;
    std::fs::rename(&tmp_path, out_path).map_err(|e| {
        let _ = std::fs::remove_file(&tmp_path);
        noble_execd::error::Failure::new(
            noble_execd::error::E_IO,
            format!(
                "failed committing output json `{}`: {e}",
                out_path.display()
            ),
        )
    })?;
    Ok(())
}

fn probe_lean_bin_dir() -> Result<std::path::PathBuf, noble_execd::error::Failure> {
    if let Some(dir) = std::env::var_os("NOBLE_LEAN_BIN_DIR") {
        let pb = std::path::PathBuf::from(dir);
        if pb.join("lean").is_file() && pb.join("leanexport").is_file() {
            return Ok(pb);
        }
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            if dir.join("lean").is_file() && dir.join("leanexport").is_file() {
                return Ok(dir);
            }
        }
    }
    Err(noble_execd::error::Failure::new(
        noble_execd::error::E_UNAVAILABLE,
        "Lean 4.35 toolchain (`lean` + `leanexport`) not found in NOBLE_LEAN_BIN_DIR or PATH",
    ))
}

fn rsi_cli_x86_nop_padded(len: usize) -> Vec<u8> {
    let pad = len.saturating_sub(RSI_CLI_X86_ZERO_RET.len());
    let mut code = vec![0x90u8; pad];
    code.extend_from_slice(&RSI_CLI_X86_ZERO_RET);
    code
}

fn rsi_cli_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02X}")).collect();
    format!("[{}]", items.join(", "))
}

fn rsi_cli_x86_module_src(semantics: &str, code_lit: &str, with_theorem: bool) -> String {
    let mut src = String::from("import CodeBindBase\n\nnamespace NobleCodeBind\n\n");
    src.push_str(semantics);
    src.push_str(&format!("\ndef x86Code : List UInt8 := {code_lit}\n"));
    if with_theorem {
        src.push_str("\ntheorem x86_code_returns_zero : x86ZeroRet x86Code = some 0 := by decide\n");
    }
    src.push_str("\nend NobleCodeBind\n");
    src
}

fn rsi_cli_x86_statement() -> noble_verify_core::option_b_dag::OptionBNoStdExprAst {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    let c = |n: &str| OptionBNoStdExprAst::Const(n.to_string());
    let zero = OptionBNoStdExprAst::app_chain(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBNoStdExprAst::NatVal("0".to_string()),
            OptionBNoStdExprAst::app(
                c("instOfNatNat"),
                OptionBNoStdExprAst::NatVal("0".to_string()),
            ),
        ],
    );
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            OptionBNoStdExprAst::app(c("Option"), c("Nat")),
            OptionBNoStdExprAst::app(c("NobleCodeBind.x86ZeroRet"), c(RSI_CLI_X86_CODE_DEF)),
            OptionBNoStdExprAst::app_chain(c("Option.some"), vec![c("Nat"), zero]),
        ],
    )
}

fn rsi_cli_compile_lean_module(
    lean_dir: &std::path::Path,
    work_dir: &std::path::Path,
    module: &str,
    source: &str,
) -> Result<(), noble_execd::error::Failure> {
    let src_path = work_dir.join(format!("{module}.lean"));
    std::fs::write(&src_path, source).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_IO,
            format!("write Lean source `{}`: {e}", src_path.display()),
        )
    })?;
    let path_env = format!(
        "{}:{}",
        lean_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = std::process::Command::new(lean_dir.join("lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", work_dir)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(work_dir.join(format!("{module}.olean")))
        .arg(&src_path)
        .output()
        .map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_UNAVAILABLE,
                format!("spawn lean for `{module}`: {e}"),
            )
        })?;
    if !out.status.success() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
            format!(
                "Lean 4.35 compile failed for `{module}`: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ),
        ));
    }
    Ok(())
}

fn rsi_cli_export_lean_roots(
    lean_dir: &std::path::Path,
    work_dir: &std::path::Path,
    module: &str,
    roots: &[&str],
) -> Result<String, noble_execd::error::Failure> {
    let path_env = format!(
        "{}:{}",
        lean_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut cmd = std::process::Command::new(lean_dir.join("leanexport"));
    cmd.env("PATH", &path_env)
        .env("LEAN_PATH", work_dir)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd.output().map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_UNAVAILABLE,
            format!("spawn leanexport for `{module}`: {e}"),
        )
    })?;
    if !out.status.success() {
        return Err(noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
            format!(
                "leanexport failed for `{module}`: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ),
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
            format!("leanexport `{module}` non-UTF8 output: {e}"),
        )
    })
}

struct RsiCliProofKit {
    checkpoint: noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint,
    x86_pin: [u8; 32],
    scalar_code: Vec<u8>,
    scalar_nld1: Vec<u8>,
    avx2_code: Vec<u8>,
    avx2_nld1: Vec<u8>,
    avx512_code: Vec<u8>,
    avx512_nld1: Vec<u8>,
    sabotaged_nld1: Vec<u8>,
}

impl RsiCliProofKit {
    fn build_live() -> Result<Self, noble_execd::error::Failure> {
        use noble_verify_core::binary_delta_export::encode_delta_from_text_export;
        use noble_verify_core::lean_kernel_nostd::{
            checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
            KernelCheckLimits,
        };
        use noble_verify_core::option_b_dag::ByteListLayout;

        let lean_dir = probe_lean_bin_dir()?;
        let tmp = RsiCliTempDir::create("rsi-lean")?;
        let dir = tmp.path();

        let limits = KernelCheckLimits {
            max_steps: 20_000_000,
            max_depth: 512,
            max_expr_nodes: 1_000_000,
            max_decls: 100_000,
        };

        let scalar_code = rsi_cli_x86_nop_padded(48);
        let avx2_code = rsi_cli_x86_nop_padded(16);
        let avx512_code = RSI_CLI_X86_ZERO_RET.to_vec();

        rsi_cli_compile_lean_module(&lean_dir, dir, "CodeBindBase", RSI_CLI_BASE_LEAN_SRC)?;

        let modules: [(&str, String); 5] = [
            (
                "CodeBindSpec",
                rsi_cli_x86_module_src(RSI_CLI_HONEST_X86_SEM, "[]", false),
            ),
            (
                "CodeBindProofScalar",
                rsi_cli_x86_module_src(
                    RSI_CLI_HONEST_X86_SEM,
                    &rsi_cli_lean_byte_list(&scalar_code),
                    true,
                ),
            ),
            (
                "CodeBindProofAvx2",
                rsi_cli_x86_module_src(
                    RSI_CLI_HONEST_X86_SEM,
                    &rsi_cli_lean_byte_list(&avx2_code),
                    true,
                ),
            ),
            (
                "CodeBindProofAvx512",
                rsi_cli_x86_module_src(
                    RSI_CLI_HONEST_X86_SEM,
                    &rsi_cli_lean_byte_list(&avx512_code),
                    true,
                ),
            ),
            (
                "CodeBindSabotaged",
                rsi_cli_x86_module_src(
                    RSI_CLI_SABOTAGED_X86_SEM,
                    &rsi_cli_lean_byte_list(&RSI_CLI_SABOTAGED_X86),
                    true,
                ),
            ),
        ];

        let mut compile_errors: Vec<noble_execd::error::Failure> = Vec::new();
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(modules.len());
            for (name, src) in &modules {
                let lean_dir_ref = &lean_dir;
                handles.push(scope.spawn(move || {
                    rsi_cli_compile_lean_module(lean_dir_ref, dir, name, src)
                }));
            }
            for handle in handles {
                match handle.join() {
                    Ok(Ok(())) => {}
                    Ok(Err(err)) => compile_errors.push(err),
                    Err(_) => compile_errors.push(noble_execd::error::Failure::new(
                        noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
                        "Lean compile worker thread panicked",
                    )),
                }
            }
        });
        if let Some(err) = compile_errors.into_iter().next() {
            return Err(err);
        }

        let base_ndjson = rsi_cli_export_lean_roots(
            &lean_dir,
            dir,
            "CodeBindBase",
            &["codeBindBaseAnchor", "code_bind_base_anchor_thm"],
        )?;
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
                format!("checkpoint_base_env failed: {e}"),
            )
        })?;

        let encode_delta = |module: &str, roots: &[&str]| -> Result<Vec<u8>, noble_execd::error::Failure> {
            let txt = rsi_cli_export_lean_roots(&lean_dir, dir, module, roots)?;
            encode_delta_from_text_export(
                &txt,
                checkpoint.base_decl_names(),
                checkpoint.closure_blake3(),
            )
            .map_err(|e| {
                noble_execd::error::Failure::new(
                    noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
                    format!("encode NLD1 delta for `{module}`: {e}"),
                )
            })
        };

        let spec_nld1 = encode_delta(
            "CodeBindSpec",
            &["NobleCodeBind.x86ZeroRet", RSI_CLI_X86_CODE_DEF],
        )?;
        let scalar_nld1 = encode_delta("CodeBindProofScalar", &[RSI_CLI_X86_ROOT])?;
        let avx2_nld1 = encode_delta("CodeBindProofAvx2", &[RSI_CLI_X86_ROOT])?;
        let avx512_nld1 = encode_delta("CodeBindProofAvx512", &[RSI_CLI_X86_ROOT])?;
        let sabotaged_nld1 = encode_delta("CodeBindSabotaged", &[RSI_CLI_X86_ROOT])?;

        let x86_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &rsi_cli_x86_statement(),
            RSI_CLI_X86_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::agent_eval::E_EVAL_REPLAY_FAILED,
                format!("derive_delta_meaning_closure_blake3 failed: {e:?}"),
            )
        })?;

        Ok(Self {
            checkpoint,
            x86_pin,
            scalar_code,
            scalar_nld1,
            avx2_code,
            avx2_nld1,
            avx512_code,
            avx512_nld1,
            sabotaged_nld1,
        })
    }
}

struct RsiCliLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl RsiCliLmsSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        noble_pcc::pqc_lms::shake256_32(&buf)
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
        noble_pcc::pqc_lms::shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        use noble_pcc::pqc_lms::{shake256_32, LMOTS_P, LMS_MAX_LEAVES};
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&RSI_CLI_LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                let off = 22 + i * 32;
                kc_buf[off..off + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&RSI_CLI_LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&leaf_buf);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            let mut intr_buf = [0u8; 86];
            intr_buf[0..16].copy_from_slice(&tree_i);
            intr_buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_buf[20..22].copy_from_slice(&RSI_CLI_LMS_D_INTR);
            intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
            intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr_buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_default() -> Self {
        let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        Self::from_seed(tree_i, seed)
    }

    fn public_key(
        &self,
    ) -> Result<noble_verify_core::pqc_lms::LmsPublicKey, noble_execd::error::Failure> {
        use noble_pcc::pqc_lms::{LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5};
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        noble_verify_core::pqc_lms::LmsPublicKey::from_bytes(&raw).map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::agent_eval::E_EVAL_LMS_INVALID,
                format!("LMS pubkey encode failed: {e}"),
            )
        })
    }

    fn sign(
        &self,
        q: u32,
        c: [u8; 32],
        msg: &[u8],
    ) -> Result<noble_verify_core::pqc_lms::LmsSignature, noble_execd::error::Failure> {
        use noble_pcc::pqc_lms::{
            shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5,
            LMS_TREE_HEIGHT,
        };
        if q >= LMS_MAX_LEAVES {
            return Err(noble_execd::error::Failure::new(
                noble_execd::agent_eval::E_EVAL_LMS_INVALID,
                format!("LMS leaf {q} out of range"),
            ));
        }
        let q_be = q.to_be_bytes();
        let mut q_buf = Vec::with_capacity(54 + msg.len());
        q_buf.extend_from_slice(&self.tree_i);
        q_buf.extend_from_slice(&q_be);
        q_buf.extend_from_slice(&RSI_CLI_LMS_D_MESG);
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
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            raw.extend_from_slice(&tmp);
        }
        raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_idx = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
            node_idx /= 2;
        }
        noble_verify_core::pqc_lms::LmsSignature::from_bytes(&raw).map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::agent_eval::E_EVAL_LMS_INVALID,
                format!("LMS sig encode failed: {e}"),
            )
        })
    }

    fn sign_revocation(
        &self,
        payload: noble_ca_fabric::revocation::PolicyRevocationPayload,
        q: u32,
        c: [u8; 32],
    ) -> Result<noble_ca_fabric::revocation::SignedPolicyRevocation, noble_execd::error::Failure>
    {
        let msg = payload.canonical_signing_message().map_err(|e| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!("canonical revocation signing msg: {e}"),
            )
        })?;
        let sig = self.sign(q, c, &msg)?;
        let pk = self.public_key()?;
        Ok(
            noble_ca_fabric::revocation::SignedPolicyRevocation::from_lms_parts(
                payload, &pk, &sig,
            ),
        )
    }
}

struct CountingCliRsiExecutor {
    calls: std::sync::atomic::AtomicU64,
}

impl CountingCliRsiExecutor {
    const fn new() -> Self {
        Self {
            calls: std::sync::atomic::AtomicU64::new(0),
        }
    }

    fn calls(&self) -> u64 {
        self.calls.load(std::sync::atomic::Ordering::SeqCst)
    }
}

impl noble_execd::agent_eval::EvalSandboxExecutor for CountingCliRsiExecutor {
    const EXECUTES_CODE: bool = false;

    fn execute(
        &self,
        handle: &noble_execd::agent_eval::VerifiedEvalHandle,
        symbol: &noble_execd::agent_eval::VerifiedEvalSymbol,
        input: &[u8],
        grant: &noble_execd::agent_eval::EvalCapGrant,
    ) -> Result<noble_execd::agent_eval::EvalExecutionOutput, noble_execd::error::Failure> {
        self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        noble_execd::agent_eval::DeterministicKernelExecutor.execute(handle, symbol, input, grant)
    }
}

fn rsi_cli_build_wx_clean_elf(code: &[u8]) -> Vec<u8> {
    use noble_pcc_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
        EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
    };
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
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let ph0 = ELF64_EHDR_SIZE;
    let clen = code.len() as u64;
    elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[ph0 + 8..ph0 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 16..ph0 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 24..ph0 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 32..ph0 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[ph0 + 40..ph0 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[ph0 + 48..ph0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
    elf[ph1..ph1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn rsi_cli_build_signed_npkg_v3(
    code: &[u8],
    nld1: &[u8],
    spec_id: [u8; 32],
    isa: noble_verify_core::npkg_core::NpkgCoreIsaProfile,
    stack_bound_bytes: u32,
    metadata: &[u8],
    signer: &RsiCliLmsSigner,
    leaf_q: u32,
) -> Result<(Vec<u8>, noble_verify_core::pqc_lms::LmsSignature, usize), noble_execd::error::Failure>
{
    use noble_verify_core::npkg_core::{NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
    };

    let mut exec_text = code.to_vec();
    exec_text.resize(code.len().max(64), 0x90u8);
    let payload = rsi_cli_build_wx_clean_elf(&exec_text);
    let code_len_u32 = u32::try_from(code.len()).map_err(|_| {
        noble_execd::error::Failure::new(noble_execd::error::E_PROTOCOL, "code len exceeds u32")
    })?;
    let syms = [NpkgV3BuildSymbol {
        name: RSI_CLI_KERNEL_SYM,
        exec_offset: 0,
        size_bytes: code_len_u32,
        stack_bound_bytes,
        isa_profile: isa,
        spec_id,
        target_root: RSI_CLI_X86_ROOT,
        nld1_bytes: nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x24u8; 32],
        abi_id: [0x35u8; 32],
        metadata_bytes: metadata,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("build_npkg_v3_bytes failed: {e}"),
        )
    })?;
    let structural = verify_npkg_v3_structural_bytes(&npkg).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("verify_npkg_v3_structural_bytes failed: {e}"),
        )
    })?;
    let exec_text_off = usize::try_from(structural.exec_text_off()).map_err(|_| {
        noble_execd::error::Failure::new(noble_execd::error::E_PROTOCOL, "exec_text_off overflow")
    })?;
    let msg = structural.canonical_lms_signing_message_v3();
    let c = *blake3::hash(&msg).as_bytes();
    let sig = signer.sign(leaf_q, c, &msg)?;
    Ok((npkg, sig, exec_text_off))
}

#[derive(serde::Serialize)]
struct RsiEvalCliRoundSummary {
    round: usize,
    total_candidates: usize,
    admitted_count: usize,
    rejected_count: usize,
    top_winner_label: String,
    cold_admissions_total: u64,
    warm_hits_total: u64,
    early_cutoff_hits_total: u64,
    report_blake3: String,
}

#[derive(serde::Serialize)]
struct RsiEvalCliTenantDedupSummary {
    tenant_count: usize,
    unique_rx_mappings: usize,
    shared_rx_mapping_id: u64,
    pku_isolated_domains: usize,
    pku_controller_domain_count: usize,
    pku_cross_tenant_denials_verified: usize,
    pku_monotonic_attenuations_verified: usize,
}

#[derive(serde::Serialize)]
struct RsiEvalCliRevocationSummary {
    forged_revocation_error: String,
    revoked_winner_id: String,
    revoked_winner_retry_error: String,
    revoked_winner_retry_exec_calls: u64,
    failover_selected_label: String,
    failover_selected_artifact_blake3: String,
    failover_failed_over: bool,
    failover_revoked_candidates_skipped: usize,
    all_revoked_error: String,
    all_revoked_exec_calls: u64,
}

#[derive(serde::Serialize)]
struct RsiEvalCliReceipt {
    schema: String,
    rounds: usize,
    warm_iters_per_candidate: usize,
    spec_id_hex: String,
    elapsed_ms: u64,
    top_winner_label: String,
    spec_warm_median_ns: u64,
    cold_admissions_total: u64,
    warm_hits_total: u64,
    early_cutoff_hits_total: u64,
    adversarial_rejections: std::collections::BTreeMap<String, String>,
    tenant_dedup: RsiEvalCliTenantDedupSummary,
    revocation_failover: RsiEvalCliRevocationSummary,
    round_summaries: Vec<RsiEvalCliRoundSummary>,
    tournament_report: noble_execd::rsi_eval_runner::RsiBatchTournamentReport,
    receipt_blake3: String,
}

fn compute_rsi_eval_cli_receipt_blake3(r: &RsiEvalCliReceipt) -> String {
    let RsiEvalCliReceipt {
        schema,
        rounds,
        warm_iters_per_candidate,
        spec_id_hex,
        elapsed_ms,
        top_winner_label,
        spec_warm_median_ns,
        cold_admissions_total,
        warm_hits_total,
        early_cutoff_hits_total,
        adversarial_rejections,
        tenant_dedup,
        revocation_failover,
        round_summaries,
        tournament_report,
        receipt_blake3: _,
    } = r;
    let RsiEvalCliTenantDedupSummary {
        tenant_count,
        unique_rx_mappings,
        shared_rx_mapping_id,
        pku_isolated_domains,
        pku_controller_domain_count,
        pku_cross_tenant_denials_verified,
        pku_monotonic_attenuations_verified,
    } = tenant_dedup;
    let RsiEvalCliRevocationSummary {
        forged_revocation_error,
        revoked_winner_id,
        revoked_winner_retry_error,
        revoked_winner_retry_exec_calls,
        failover_selected_label,
        failover_selected_artifact_blake3,
        failover_failed_over,
        failover_revoked_candidates_skipped,
        all_revoked_error,
        all_revoked_exec_calls,
    } = revocation_failover;

    let mut h = blake3::Hasher::new();
    h.update(RSI_EVAL_CLI_RECEIPT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(schema.as_bytes());
    h.update(&[0u8]);
    h.update(&(*rounds as u64).to_le_bytes());
    h.update(&(*warm_iters_per_candidate as u64).to_le_bytes());
    h.update(spec_id_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&elapsed_ms.to_le_bytes());
    h.update(top_winner_label.as_bytes());
    h.update(&[0u8]);
    h.update(&spec_warm_median_ns.to_le_bytes());
    h.update(&cold_admissions_total.to_le_bytes());
    h.update(&warm_hits_total.to_le_bytes());
    h.update(&early_cutoff_hits_total.to_le_bytes());
    h.update(&(adversarial_rejections.len() as u64).to_le_bytes());
    for (k, v) in adversarial_rejections {
        h.update(k.as_bytes());
        h.update(&[0u8]);
        h.update(v.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&(*tenant_count as u64).to_le_bytes());
    h.update(&(*unique_rx_mappings as u64).to_le_bytes());
    h.update(&shared_rx_mapping_id.to_le_bytes());
    h.update(&(*pku_isolated_domains as u64).to_le_bytes());
    h.update(&(*pku_controller_domain_count as u64).to_le_bytes());
    h.update(&(*pku_cross_tenant_denials_verified as u64).to_le_bytes());
    h.update(&(*pku_monotonic_attenuations_verified as u64).to_le_bytes());
    h.update(forged_revocation_error.as_bytes());
    h.update(&[0u8]);
    h.update(revoked_winner_id.as_bytes());
    h.update(&[0u8]);
    h.update(revoked_winner_retry_error.as_bytes());
    h.update(&[0u8]);
    h.update(&revoked_winner_retry_exec_calls.to_le_bytes());
    h.update(failover_selected_label.as_bytes());
    h.update(&[0u8]);
    h.update(failover_selected_artifact_blake3.as_bytes());
    h.update(&[0u8, u8::from(*failover_failed_over)]);
    h.update(&(*failover_revoked_candidates_skipped as u64).to_le_bytes());
    h.update(all_revoked_error.as_bytes());
    h.update(&[0u8]);
    h.update(&all_revoked_exec_calls.to_le_bytes());
    h.update(&(round_summaries.len() as u64).to_le_bytes());
    for rs in round_summaries {
        let RsiEvalCliRoundSummary {
            round,
            total_candidates,
            admitted_count,
            rejected_count,
            top_winner_label,
            cold_admissions_total,
            warm_hits_total,
            early_cutoff_hits_total,
            report_blake3,
        } = rs;
        h.update(&(*round as u64).to_le_bytes());
        h.update(&(*total_candidates as u64).to_le_bytes());
        h.update(&(*admitted_count as u64).to_le_bytes());
        h.update(&(*rejected_count as u64).to_le_bytes());
        h.update(top_winner_label.as_bytes());
        h.update(&[0u8]);
        h.update(&cold_admissions_total.to_le_bytes());
        h.update(&warm_hits_total.to_le_bytes());
        h.update(&early_cutoff_hits_total.to_le_bytes());
        h.update(report_blake3.as_bytes());
        h.update(&[0u8]);
    }
    h.update(tournament_report.report_blake3.as_bytes());
    h.update(&[0u8]);
    h.finalize().to_hex().to_string()
}

fn run_rsi_eval_subcommand(
    raw_args: &[std::ffi::OsString],
) -> Result<(), noble_execd::error::Failure> {
    use noble_ca_fabric::revocation::PolicyRevocationPayload;
    use noble_execd::agent_eval::{
        EvalAdmissionPolicy, EvalCapGrant, ParetoCandidateMeta, AGENT_EVAL_CHECKER_ID,
        E_EVAL_DEV_KEY_FORBIDDEN, E_EVAL_PAYLOAD_TAMPERED, E_EVAL_REVOCATION_SIG_INVALID,
        E_EVAL_REVOKED,
    };
    use noble_execd::rsi_eval_runner::{
        RsiCandidateEvalRunner, RsiCandidateSubmission, RsiCandidateVerdict,
        E_RSI_EVAL_SPEC_ID_MISMATCH,
    };
    use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
    use noble_verify_core::npkg_v3_core::{
        NpkgV3Auth, ReleaseKeyCustodyProfile, E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_core::DeltaCodeBinding;
    use std::collections::BTreeMap;

    let mut rounds: usize = RSI_CLI_DEFAULT_ROUNDS;
    let mut json_mode = false;
    let mut out_path: Option<std::path::PathBuf> = None;

    let mut idx = 2usize;
    while let Some(arg_os) = raw_args.get(idx) {
        let arg = arg_os.to_string_lossy();
        match arg.as_ref() {
            "--help" | "-h" => {
                eprintln!(
                    "Usage: noble-exec rsi-eval [--rounds <N>] [--json] [--out <FILE>]\n\
                     Default --rounds is {RSI_CLI_DEFAULT_ROUNDS} (range 1..={RSI_CLI_MAX_ROUNDS})."
                );
                std::process::exit(0);
            }
            "--rounds" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--rounds requires N",
                    )
                })?;
                rounds = v.to_string_lossy().parse::<usize>().map_err(|e| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        format!("invalid --rounds: {e}"),
                    )
                })?;
                idx = idx.saturating_add(2);
            }
            "--json" => {
                json_mode = true;
                idx = idx.saturating_add(1);
            }
            "--out" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--out requires FILE",
                    )
                })?;
                out_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    format!("unknown `noble-exec rsi-eval` argument `{other}`"),
                ));
            }
        }
    }

    if rounds == 0 || rounds > RSI_CLI_MAX_ROUNDS {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("--rounds ({rounds}) must be in 1..={RSI_CLI_MAX_ROUNDS}"),
        ));
    }

    let t0 = std::time::Instant::now();
    let kit = RsiCliProofKit::build_live()?;
    let frozen_spec_id = *blake3::hash(b"noble-rsi-exec-cli-frozen-spec/v1").as_bytes();
    let wrong_spec_id = *blake3::hash(b"noble-rsi-exec-cli-wrong-spec/v1").as_bytes();

    let prod_signer = RsiCliLmsSigner::from_seed(*b"RSI-CLI-PROD0001", [0x51u8; 32]);
    let prod_pk = prod_signer.public_key()?;
    let dev_signer = RsiCliLmsSigner::dev_ci_default();
    let dev_pk = dev_signer.public_key()?;
    let rev_authority = RsiCliLmsSigner::from_seed(*b"RSI-CLI-REVA0001", [0x71u8; 32]);
    let rev_pk = rev_authority.public_key()?;
    let attacker = RsiCliLmsSigner::from_seed(*b"RSI-CLI-ATTK0001", [0x91u8; 32]);

    let isas = [
        NpkgCoreIsaProfile::X86_64Baseline,
        NpkgCoreIsaProfile::X86_64Avx2,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
    ];
    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    for isa in isas {
        let key = (isa.as_str().to_string(), RSI_CLI_KERNEL_SYM.to_string());
        expected_statements.insert(key.clone(), rsi_cli_x86_statement());
        symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: RSI_CLI_X86_CODE_DEF.to_string(),
                code_layout: ByteListLayout::FlatU8,
                meaning_closure_blake3: kit.x86_pin,
            },
        );
    }

    let policy = EvalAdmissionPolicy {
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
    };
    let grant = EvalCapGrant::strict(4096, 1024, 2_000_000, isas.to_vec());

    let (scalar_pkg, scalar_sig, _) = rsi_cli_build_signed_npkg_v3(
        &kit.scalar_code,
        &kit.scalar_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Baseline,
        256,
        br#"{"candidate":"baseline_scalar"}"#,
        &prod_signer,
        0,
    )?;
    let (avx2_pkg, avx2_sig, _) = rsi_cli_build_signed_npkg_v3(
        &kit.avx2_code,
        &kit.avx2_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        192,
        br#"{"candidate":"avx2_superopt"}"#,
        &prod_signer,
        1,
    )?;
    let (avx512_pkg, avx512_sig, avx512_text_off) = rsi_cli_build_signed_npkg_v3(
        &kit.avx512_code,
        &kit.avx512_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        128,
        br#"{"candidate":"avx512_pareto_winner"}"#,
        &prod_signer,
        2,
    )?;

    let mut tampered_pkg = avx512_pkg.clone();
    if let Some(byte) = tampered_pkg.get_mut(avx512_text_off) {
        *byte ^= 0x01;
    }

    let mut swapped_code = kit.scalar_code.clone();
    if let Some(first) = swapped_code.first_mut() {
        *first = 0xcc;
    }
    let (swapped_pkg, swapped_sig, _) = rsi_cli_build_signed_npkg_v3(
        &swapped_code,
        &kit.scalar_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"swapped_bytes"}"#,
        &prod_signer,
        3,
    )?;

    let (sabotaged_pkg, sabotaged_sig, _) = rsi_cli_build_signed_npkg_v3(
        &RSI_CLI_SABOTAGED_X86,
        &kit.sabotaged_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"sabotaged_semantics"}"#,
        &prod_signer,
        4,
    )?;

    let (wrong_spec_pkg, wrong_spec_sig, _) = rsi_cli_build_signed_npkg_v3(
        &kit.avx2_code,
        &kit.avx2_nld1,
        wrong_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"wrong_spec"}"#,
        &prod_signer,
        5,
    )?;

    let (dev_pkg, dev_sig, _) = rsi_cli_build_signed_npkg_v3(
        &kit.avx512_code,
        &kit.avx512_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        128,
        br#"{"candidate":"dev_key_forbidden"}"#,
        &dev_signer,
        0,
    )?;

    let mut runner = RsiCandidateEvalRunner::new(frozen_spec_id).with_revocation_authority(rev_pk);
    let exec = CountingCliRsiExecutor::new();

    let full_batch = [
        RsiCandidateSubmission {
            label: "baseline_scalar".to_string(),
            npkg_bytes: &scalar_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &scalar_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "baseline_scalar".to_string(),
                latency_ns: 480,
                stack_bound_bytes: 256,
                target_sem_id: "x86_64_baseline_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_1bit_tampered".to_string(),
            npkg_bytes: &tampered_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx512_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_1bit_tampered".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx2_superopt".to_string(),
            npkg_bytes: &avx2_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx2_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx2_superopt".to_string(),
                latency_ns: 120,
                stack_bound_bytes: 192,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_swapped_code".to_string(),
            npkg_bytes: &swapped_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &swapped_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_swapped_code".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_sabotaged_semantics".to_string(),
            npkg_bytes: &sabotaged_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sabotaged_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_sabotaged_semantics".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_wrong_spec_id".to_string(),
            npkg_bytes: &wrong_spec_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &wrong_spec_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_wrong_spec_id".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_dev_key".to_string(),
            npkg_bytes: &dev_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &dev_pk,
                signature: &dev_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_dev_key".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx512_pareto_winner".to_string(),
            npkg_bytes: &avx512_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx512_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx512_pareto_winner".to_string(),
                latency_ns: 38,
                stack_bound_bytes: 128,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
    ];

    let tournament_report = runner.evaluate_batch_with_executor(
        &full_batch,
        &kit.checkpoint,
        policy,
        b"noble-exec-rsi-eval-input",
        RSI_CLI_WARM_ITERS,
        &grant,
        &exec,
    )?;

    if tournament_report.admitted_count != 3 || tournament_report.rejected_count != 5 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!(
                "unexpected round-1 tournament counts: admitted={} rejected={}",
                tournament_report.admitted_count, tournament_report.rejected_count
            ),
        ));
    }

    let mut adversarial_rejections: BTreeMap<String, String> = BTreeMap::new();
    for v in &tournament_report.verdicts {
        if let RsiCandidateVerdict::Rejected {
            label,
            error_code,
            error_message: _,
        } = v
        {
            adversarial_rejections.insert(label.clone(), error_code.clone());
        }
    }
    let expected_attacks: [(&str, &str); 5] = [
        ("attack_1bit_tampered", E_EVAL_PAYLOAD_TAMPERED),
        ("attack_swapped_code", E_NPKG_V3_CODE_BINDING_MISMATCH),
        (
            "attack_sabotaged_semantics",
            E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
        ),
        ("attack_wrong_spec_id", E_RSI_EVAL_SPEC_ID_MISMATCH),
        ("attack_dev_key", E_EVAL_DEV_KEY_FORBIDDEN),
    ];
    for (atk_label, expected_code) in expected_attacks {
        if adversarial_rejections.get(atk_label).map(String::as_str) != Some(expected_code) {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!(
                    "adversarial control `{atk_label}` expected `{expected_code}`, got {:?}",
                    adversarial_rejections.get(atk_label)
                ),
            ));
        }
    }

    let winner0 = tournament_report.ranked_winners.first().ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            "tournament produced no ranked winners",
        )
    })?;
    let winner1 = tournament_report.ranked_winners.get(1).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            "tournament missing runner-up winner",
        )
    })?;
    let winner2 = tournament_report.ranked_winners.get(2).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            "tournament missing baseline winner",
        )
    })?;

    let mut round_summaries = Vec::with_capacity(rounds);
    round_summaries.push(RsiEvalCliRoundSummary {
        round: 1,
        total_candidates: tournament_report.total_candidates,
        admitted_count: tournament_report.admitted_count,
        rejected_count: tournament_report.rejected_count,
        top_winner_label: winner0.label.clone(),
        cold_admissions_total: tournament_report.cold_admissions_total,
        warm_hits_total: tournament_report.warm_hits_total,
        early_cutoff_hits_total: tournament_report.early_cutoff_hits_total,
        report_blake3: tournament_report.report_blake3.clone(),
    });

    // Rounds 2..=rounds: warm tournament rounds verifying memoization & stable Pareto winner!
    let warm_batch = [
        RsiCandidateSubmission {
            label: "baseline_scalar".to_string(),
            npkg_bytes: &scalar_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &scalar_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "baseline_scalar".to_string(),
                latency_ns: 480,
                stack_bound_bytes: 256,
                target_sem_id: "x86_64_baseline_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx2_superopt".to_string(),
            npkg_bytes: &avx2_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx2_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx2_superopt".to_string(),
                latency_ns: 120,
                stack_bound_bytes: 192,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx512_pareto_winner".to_string(),
            npkg_bytes: &avx512_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx512_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_CLI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx512_pareto_winner".to_string(),
                latency_ns: 38,
                stack_bound_bytes: 128,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
    ];
    for r in 2..=rounds {
        let rep = runner.evaluate_batch_with_executor(
            &warm_batch,
            &kit.checkpoint,
            policy,
            b"noble-exec-rsi-eval-input",
            RSI_CLI_WARM_ITERS,
            &grant,
            &exec,
        )?;
        let top = rep.ranked_winners.first().ok_or_else(|| {
            noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!("round {r} produced no ranked winners"),
            )
        })?;
        round_summaries.push(RsiEvalCliRoundSummary {
            round: r,
            total_candidates: rep.total_candidates,
            admitted_count: rep.admitted_count,
            rejected_count: rep.rejected_count,
            top_winner_label: top.label.clone(),
            cold_admissions_total: rep.cold_admissions_total,
            warm_hits_total: rep.warm_hits_total,
            early_cutoff_hits_total: rep.early_cutoff_hits_total,
            report_blake3: rep.report_blake3,
        });
    }

    let mut spec_warm_ns = Vec::with_capacity(RSI_CLI_WARM_ITERS);
    for _ in 0..RSI_CLI_WARM_ITERS {
        let wt0 = std::time::Instant::now();
        let res = runner.eval_active_winner_with_failover_with_executor(
            RSI_CLI_KERNEL_SYM,
            b"noble-exec-rsi-eval-input",
            &grant,
            &exec,
        )?;
        let elapsed_ns = u64::try_from(wt0.elapsed().as_nanos()).unwrap_or(u64::MAX);
        if res.selected_label != winner0.label {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!(
                    "registered-spec dispatch selected `{}` != `{}`",
                    res.selected_label, winner0.label
                ),
            ));
        }
        spec_warm_ns.push(elapsed_ns);
    }
    spec_warm_ns.sort_unstable();
    let spec_warm_median_ns = spec_warm_ns
        .get(spec_warm_ns.len() / 2)
        .copied()
        .unwrap_or(0);

    // Multi-tenant shared RX deduplication + disjoint PKU domain isolation (12 tenants -> 1 RX map).
    let tenants = [
        "rsi_tenant_01",
        "rsi_tenant_02",
        "rsi_tenant_03",
        "rsi_tenant_04",
        "rsi_tenant_05",
        "rsi_tenant_06",
        "rsi_tenant_07",
        "rsi_tenant_08",
        "rsi_tenant_09",
        "rsi_tenant_10",
        "rsi_tenant_11",
        "rsi_tenant_12",
    ];
    let avx512_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &prod_pk,
        signature: &avx512_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let dedup_report = runner.evaluate_multi_tenant_dedup_with_executor(
        &tenants,
        &avx512_pkg,
        &kit.checkpoint,
        policy,
        &avx512_auth,
        RSI_CLI_KERNEL_SYM,
        b"tenant-dedup-input",
        &grant,
        &exec,
    )?;
    let pku_controller_domain_count = runner.pku_controller().domain_count();
    if dedup_report.unique_rx_mappings != 1 || pku_controller_domain_count != 12 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::rsi_eval_runner::E_RSI_EVAL_PKU_ISOLATION_FAILED,
            format!(
                "expected 1 shared RX mapping & 12 PKU domains, got rx={} pku={}",
                dedup_report.unique_rx_mappings, pku_controller_domain_count
            ),
        ));
    }

    // Live SP 800-208 LMS revocation fail-closed controls & automatic failover.
    let rev_winner_payload = PolicyRevocationPayload {
        revocation_id: "REV-RSI-CLI-AVX512-001".to_string(),
        reason: "Quarantine avx512_pareto_winner; fail over to verified avx2_superopt".to_string(),
        revoked_artifact_blake3s: vec![winner0.artifact_blake3.clone()],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged_rev = attacker.sign_revocation(rev_winner_payload.clone(), 0, [0xAAu8; 32])?;
    let forged_revocation_error = match runner.apply_signed_revocation(&forged_rev) {
        Err(err) if err.code() == E_EVAL_REVOCATION_SIG_INVALID => err.code().to_string(),
        Err(err) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!(
                    "expected `{E_EVAL_REVOCATION_SIG_INVALID}` on forged revocation, got `{}`",
                    err.code()
                ),
            ));
        }
        Ok(_) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                "forged revocation unexpectedly succeeded",
            ));
        }
    };

    let valid_rev = rev_authority.sign_revocation(rev_winner_payload, 0, [0xBBu8; 32])?;
    let applied = runner.apply_signed_revocation(&valid_rev)?;

    let calls_before_retry = exec.calls();
    let retry_batch = [RsiCandidateSubmission {
        label: "revoked_avx512_retry".to_string(),
        npkg_bytes: &avx512_pkg,
        auth: avx512_auth,
        symbol_name: RSI_CLI_KERNEL_SYM,
        meta: ParetoCandidateMeta {
            label: "revoked_avx512_retry".to_string(),
            latency_ns: 38,
            stack_bound_bytes: 128,
            target_sem_id: "x86_64_avx512_sem_v1".to_string(),
            checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
        },
    }];
    let retry_report = runner.evaluate_batch_with_executor(
        &retry_batch,
        &kit.checkpoint,
        policy,
        b"live-req-retry",
        1,
        &grant,
        &exec,
    )?;
    let retry_exec_calls = exec.calls().saturating_sub(calls_before_retry);
    let revoked_winner_retry_error = match retry_report.verdicts.first() {
        Some(RsiCandidateVerdict::Rejected {
            label: _,
            error_code,
            error_message: _,
        }) if error_code == E_EVAL_REVOKED => error_code.clone(),
        other => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!("expected `{E_EVAL_REVOKED}` on revoked retry, got {other:?}"),
            ));
        }
    };
    if retry_exec_calls != 0 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("revoked warm handle executed {retry_exec_calls} calls (expected 0)"),
        ));
    }

    let failover = runner.eval_active_winner_with_failover_with_executor(
        RSI_CLI_KERNEL_SYM,
        b"live-req-failover",
        &grant,
        &exec,
    )?;
    if failover.selected_label != winner1.label || !failover.failed_over {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!(
                "expected failover to `{}`, got `{}` (failed_over={})",
                winner1.label, failover.selected_label, failover.failed_over
            ),
        ));
    }

    let rev_rest = rev_authority.sign_revocation(
        PolicyRevocationPayload {
            revocation_id: "REV-RSI-CLI-ALL-002".to_string(),
            reason: "Quarantine remaining fallback candidates".to_string(),
            revoked_artifact_blake3s: vec![
                winner1.artifact_blake3.clone(),
                winner2.artifact_blake3.clone(),
            ],
            revoked_isas: Vec::new(),
            revoked_target_sem_ids: Vec::new(),
            revoked_checker_ids: Vec::new(),
            issued_epoch: 2,
        },
        1,
        [0xCCu8; 32],
    )?;
    let _ = runner.apply_signed_revocation(&rev_rest)?;
    let calls_before_empty = exec.calls();
    let all_revoked_error = match runner.eval_active_winner_with_failover_with_executor(
        RSI_CLI_KERNEL_SYM,
        b"live-req-empty",
        &grant,
        &exec,
    ) {
        Err(err) if err.code() == E_EVAL_REVOKED => err.code().to_string(),
        Err(err) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                format!("expected `{E_EVAL_REVOKED}` when all revoked, got `{}`", err.code()),
            ));
        }
        Ok(_) => {
            return Err(noble_execd::error::Failure::new(
                noble_execd::error::E_PROTOCOL,
                "eval succeeded after all candidates were revoked",
            ));
        }
    };
    let all_revoked_exec_calls = exec.calls().saturating_sub(calls_before_empty);

    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);
    let cold_admissions_total = runner.runtime().cold_admissions();
    let warm_hits_total = runner.runtime().warm_hits();
    let early_cutoff_hits_total = runner.runtime().early_cutoff_hits();

    let mut receipt = RsiEvalCliReceipt {
        schema: RSI_EVAL_CLI_SCHEMA.to_string(),
        rounds,
        warm_iters_per_candidate: RSI_CLI_WARM_ITERS,
        spec_id_hex: runner.frozen_spec_hex().to_string(),
        elapsed_ms,
        top_winner_label: winner0.label.clone(),
        spec_warm_median_ns,
        cold_admissions_total,
        warm_hits_total,
        early_cutoff_hits_total,
        adversarial_rejections,
        tenant_dedup: RsiEvalCliTenantDedupSummary {
            tenant_count: dedup_report.tenant_count,
            unique_rx_mappings: dedup_report.unique_rx_mappings,
            shared_rx_mapping_id: dedup_report.shared_rx_mapping_id,
            pku_isolated_domains: dedup_report.pku_isolated_domains,
            pku_controller_domain_count,
            pku_cross_tenant_denials_verified: dedup_report.pku_cross_tenant_denials_verified,
            pku_monotonic_attenuations_verified: dedup_report.pku_monotonic_attenuations_verified,
        },
        revocation_failover: RsiEvalCliRevocationSummary {
            forged_revocation_error,
            revoked_winner_id: applied.revocation_id,
            revoked_winner_retry_error,
            revoked_winner_retry_exec_calls: retry_exec_calls,
            failover_selected_label: failover.selected_label,
            failover_selected_artifact_blake3: failover.selected_artifact_blake3,
            failover_failed_over: failover.failed_over,
            failover_revoked_candidates_skipped: failover.revoked_candidates_skipped,
            all_revoked_error,
            all_revoked_exec_calls,
        },
        round_summaries,
        tournament_report,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_rsi_eval_cli_receipt_blake3(&receipt);

    let rendered_json = serde_json::to_string_pretty(&receipt).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("serialize rsi-eval receipt: {e}"),
        )
    })?;
    if let Some(ref path) = out_path {
        write_json_out_file(path, &rendered_json)?;
    }
    if json_mode {
        println!("{rendered_json}");
    } else {
        println!(
            "noble-exec rsi-eval: rounds={} admitted={}/{} rejected={} winner={} warm_hits={} rx_mappings={} pku_domains={} failover={} elapsed_ms={} receipt_blake3={}",
            receipt.rounds,
            receipt.tournament_report.admitted_count,
            receipt.tournament_report.total_candidates,
            receipt.tournament_report.rejected_count,
            receipt.top_winner_label,
            receipt.warm_hits_total,
            receipt.tenant_dedup.unique_rx_mappings,
            receipt.tenant_dedup.pku_isolated_domains,
            receipt.revocation_failover.failover_selected_label,
            receipt.elapsed_ms,
            receipt.receipt_blake3
        );
    }
    Ok(())
}

#[derive(serde::Serialize)]
struct SnapshotCloneProbeLayoutSummary {
    entry_vaddr_hex: String,
    pml4_vaddr_hex: String,
    guard_vaddr_hex: String,
    active_exec_count: usize,
    expected_elf_bytes: usize,
    verified_kernel_bytes: usize,
    max_trampoline_bytes: usize,
}

#[derive(serde::Serialize)]
struct SnapshotCloneProbeReceipt {
    schema: String,
    non_destructive: bool,
    host_vms_disturbed: bool,
    snapshot_bench_schema: String,
    snapshot_manifest_domain: String,
    snapshot_receipt_domain: String,
    vm_memory_mib: u32,
    preferred_memory_restore_mode: String,
    supported_memory_restore_modes: Vec<String>,
    required_snapshot_files: Vec<String>,
    vmm_available: bool,
    vmm_binary_path: Option<String>,
    vmm_binary_version: Option<String>,
    kvm_device_present: bool,
    orphan_pid_check_clean: bool,
    pvh_boot_layout: SnapshotCloneProbeLayoutSummary,
    fail_closed_error_codes: Vec<String>,
    residual_tcb_boundaries: Vec<String>,
    probe_blake3: String,
}

fn compute_snapshot_probe_blake3(p: &SnapshotCloneProbeReceipt) -> String {
    let SnapshotCloneProbeReceipt {
        schema,
        non_destructive,
        host_vms_disturbed,
        snapshot_bench_schema,
        snapshot_manifest_domain,
        snapshot_receipt_domain,
        vm_memory_mib,
        preferred_memory_restore_mode,
        supported_memory_restore_modes,
        required_snapshot_files,
        vmm_available,
        vmm_binary_path,
        vmm_binary_version,
        kvm_device_present,
        orphan_pid_check_clean,
        pvh_boot_layout,
        fail_closed_error_codes,
        residual_tcb_boundaries,
        probe_blake3: _,
    } = p;
    let SnapshotCloneProbeLayoutSummary {
        entry_vaddr_hex,
        pml4_vaddr_hex,
        guard_vaddr_hex,
        active_exec_count,
        expected_elf_bytes,
        verified_kernel_bytes,
        max_trampoline_bytes,
    } = pvh_boot_layout;

    let mut h = blake3::Hasher::new();
    h.update(SNAPSHOT_PROBE_CLI_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(schema.as_bytes());
    h.update(&[0u8, u8::from(*non_destructive), u8::from(*host_vms_disturbed)]);
    h.update(snapshot_bench_schema.as_bytes());
    h.update(&[0u8]);
    h.update(snapshot_manifest_domain.as_bytes());
    h.update(&[0u8]);
    h.update(snapshot_receipt_domain.as_bytes());
    h.update(&[0u8]);
    h.update(&vm_memory_mib.to_le_bytes());
    h.update(preferred_memory_restore_mode.as_bytes());
    h.update(&[0u8]);
    h.update(&(supported_memory_restore_modes.len() as u64).to_le_bytes());
    for mode in supported_memory_restore_modes {
        h.update(mode.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&(required_snapshot_files.len() as u64).to_le_bytes());
    for file in required_snapshot_files {
        h.update(file.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&[
        u8::from(*vmm_available),
        u8::from(*kvm_device_present),
        u8::from(*orphan_pid_check_clean),
    ]);
    if let Some(path) = vmm_binary_path {
        h.update(&[1u8]);
        h.update(path.as_bytes());
    } else {
        h.update(&[0u8]);
    }
    h.update(&[0u8]);
    if let Some(ver) = vmm_binary_version {
        h.update(&[1u8]);
        h.update(ver.as_bytes());
    } else {
        h.update(&[0u8]);
    }
    h.update(&[0u8]);
    h.update(entry_vaddr_hex.as_bytes());
    h.update(&[0u8]);
    h.update(pml4_vaddr_hex.as_bytes());
    h.update(&[0u8]);
    h.update(guard_vaddr_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&(*active_exec_count as u64).to_le_bytes());
    h.update(&(*expected_elf_bytes as u64).to_le_bytes());
    h.update(&(*verified_kernel_bytes as u64).to_le_bytes());
    h.update(&(*max_trampoline_bytes as u64).to_le_bytes());
    h.update(&(fail_closed_error_codes.len() as u64).to_le_bytes());
    for code in fail_closed_error_codes {
        h.update(code.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&(residual_tcb_boundaries.len() as u64).to_le_bytes());
    for b in residual_tcb_boundaries {
        h.update(b.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

fn run_snapshot_clone_probe_subcommand(
    raw_args: &[std::ffi::OsString],
) -> Result<(), noble_execd::error::Failure> {
    use noble_execd::microvm_bench::{
        probe_cloud_hypervisor, verify_zero_orphan_pids, NOS3_EXPECTED_ELF_BYTES,
        NOS3_MAX_TRAMPOLINE_BYTES, NOS3_VERIFIED_KERNEL_BYTES, PURE_NOBLE_OS_NOS3_BOOT_LAYOUT,
        RESIDUAL_TCB_BOUNDARIES,
    };
    use noble_execd::snapshot_clone::{
        MemoryRestoreMode, SnapshotCloneError, SNAPSHOT_CLONE_BENCH_SCHEMA,
        SNAPSHOT_CLONE_RECEIPT_DOMAIN, SNAPSHOT_FILE_CONFIG, SNAPSHOT_FILE_MEMORY_RANGES,
        SNAPSHOT_FILE_STATE, SNAPSHOT_MANIFEST_DOMAIN, SNAPSHOT_VM_MEMORY_MIB,
    };

    let mut json_mode = false;
    let mut out_path: Option<std::path::PathBuf> = None;

    let mut idx = 2usize;
    while let Some(arg_os) = raw_args.get(idx) {
        let arg = arg_os.to_string_lossy();
        match arg.as_ref() {
            "--help" | "-h" => {
                eprintln!(
                    "Usage: noble-exec snapshot-clone-probe [--json] [--out <FILE>]\n\
                     Non-destructive host VMM & CoW snapshot-clone invariant probe."
                );
                std::process::exit(0);
            }
            "--json" => {
                json_mode = true;
                idx = idx.saturating_add(1);
            }
            "--out" => {
                let v = raw_args.get(idx.saturating_add(1)).ok_or_else(|| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        "--out requires FILE",
                    )
                })?;
                out_path = Some(std::path::PathBuf::from(v));
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    format!("unknown `noble-exec snapshot-clone-probe` argument `{other}`"),
                ));
            }
        }
    }

    let chv_path_opt = probe_cloud_hypervisor();
    let vmm_available = chv_path_opt.is_some();
    let vmm_binary_path = chv_path_opt.as_ref().map(|p| p.display().to_string());
    let vmm_binary_version = chv_path_opt.as_ref().and_then(|bin| {
        std::process::Command::new(bin)
            .arg("--version")
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .filter(|s| !s.is_empty())
    });
    let kvm_device_present = std::path::Path::new("/dev/kvm").exists();
    let orphan_pid_check_clean = verify_zero_orphan_pids(&[]).is_ok();

    let fail_closed_error_codes = vec![
        SnapshotCloneError::CloudHypervisorNotFound.code().to_string(),
        SnapshotCloneError::SnapshotTamper {
            file_name: SNAPSHOT_FILE_MEMORY_RANGES.to_string(),
            expected_blake3: String::new(),
            actual_blake3: String::new(),
        }
        .code()
        .to_string(),
        SnapshotCloneError::SnapshotIncomplete {
            detail: String::new(),
        }
        .code()
        .to_string(),
        SnapshotCloneError::OrphanPidsDetected { pids: Vec::new() }
            .code()
            .to_string(),
    ];

    let mut boundaries: Vec<String> = RESIDUAL_TCB_BOUNDARIES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    boundaries
        .push("cloud_hypervisor_snapshot_restore_and_host_cow_mmap_outside_lean_tcb".to_string());

    let mut receipt = SnapshotCloneProbeReceipt {
        schema: SNAPSHOT_PROBE_CLI_SCHEMA.to_string(),
        non_destructive: true,
        host_vms_disturbed: false,
        snapshot_bench_schema: SNAPSHOT_CLONE_BENCH_SCHEMA.to_string(),
        snapshot_manifest_domain: SNAPSHOT_MANIFEST_DOMAIN.to_string(),
        snapshot_receipt_domain: SNAPSHOT_CLONE_RECEIPT_DOMAIN.to_string(),
        vm_memory_mib: SNAPSHOT_VM_MEMORY_MIB,
        preferred_memory_restore_mode: MemoryRestoreMode::CopyOnWrite.as_cli_str().to_string(),
        supported_memory_restore_modes: vec![
            MemoryRestoreMode::CopyOnWrite.as_cli_str().to_string(),
            MemoryRestoreMode::Copy.as_cli_str().to_string(),
        ],
        required_snapshot_files: vec![
            SNAPSHOT_FILE_CONFIG.to_string(),
            SNAPSHOT_FILE_STATE.to_string(),
            SNAPSHOT_FILE_MEMORY_RANGES.to_string(),
        ],
        vmm_available,
        vmm_binary_path,
        vmm_binary_version,
        kvm_device_present,
        orphan_pid_check_clean,
        pvh_boot_layout: SnapshotCloneProbeLayoutSummary {
            entry_vaddr_hex: format!("{:#010x}", PURE_NOBLE_OS_NOS3_BOOT_LAYOUT.entry_vaddr),
            pml4_vaddr_hex: format!("{:#010x}", PURE_NOBLE_OS_NOS3_BOOT_LAYOUT.pml4_vaddr),
            guard_vaddr_hex: format!("{:#010x}", PURE_NOBLE_OS_NOS3_BOOT_LAYOUT.guard_vaddr),
            active_exec_count: PURE_NOBLE_OS_NOS3_BOOT_LAYOUT.active_exec_count,
            expected_elf_bytes: NOS3_EXPECTED_ELF_BYTES,
            verified_kernel_bytes: NOS3_VERIFIED_KERNEL_BYTES,
            max_trampoline_bytes: NOS3_MAX_TRAMPOLINE_BYTES,
        },
        fail_closed_error_codes,
        residual_tcb_boundaries: boundaries,
        probe_blake3: String::new(),
    };
    receipt.probe_blake3 = compute_snapshot_probe_blake3(&receipt);

    let rendered_json = serde_json::to_string_pretty(&receipt).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_PROTOCOL,
            format!("serialize snapshot-clone-probe receipt: {e}"),
        )
    })?;
    if let Some(ref path) = out_path {
        write_json_out_file(path, &rendered_json)?;
    }
    if json_mode {
        println!("{rendered_json}");
    } else {
        println!(
            "noble-exec snapshot-clone-probe: vmm_available={} version={} kvm={} preferred_mode={} vm_memory_mib={} probe_blake3={}",
            receipt.vmm_available,
            receipt.vmm_binary_version.as_deref().unwrap_or("none"),
            receipt.kvm_device_present,
            receipt.preferred_memory_restore_mode,
            receipt.vm_memory_mib,
            receipt.probe_blake3
        );
    }
    Ok(())
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    if raw_args.get(1).is_some_and(|a| a == "eval") {
        return run_eval_subcommand(&raw_args);
    }
    if raw_args.get(1).is_some_and(|a| a == "mcp-eval") {
        return run_mcp_eval_subcommand(&raw_args);
    }
    if raw_args.get(1).is_some_and(|a| a == "rsi-eval") {
        return run_rsi_eval_subcommand(&raw_args);
    }
    if raw_args.get(1).is_some_and(|a| a == "snapshot-clone-probe") {
        return run_snapshot_clone_probe_subcommand(&raw_args);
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
