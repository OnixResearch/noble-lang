#![forbid(unsafe_code)]
//! `noble-execd` — Persistent Unix-socket `.npkg` verification & content-addressed cache daemon.

const MAX_PUBKEY_JSON_BYTES: u64 = 64 * 1024;
const DEFAULT_SOCKET_MODE: u32 = 0o600;

struct CliOptions {
    socket_path: std::path::PathBuf,
    cache_dir: std::path::PathBuf,
    pubkey_json: Option<std::path::PathBuf>,
    pubkey_hex: Option<String>,
    is_require_replayed: bool,
    symbol_exports_dir: Option<std::path::PathBuf>,
    lean_bin: std::path::PathBuf,
    nanoda_bin: Option<std::path::PathBuf>,
    con_ron_bin: Option<std::path::PathBuf>,
    leanchecker_paranoid_bin: Option<std::path::PathBuf>,
    timeout_ms: u64,
    fsverity_mode: noble_execd::cache::FsVerityMode,
    fsverity_bin: Option<std::path::PathBuf>,
    cache_verify_mode: noble_execd::cache::VerifyMode,
    socket_mode: u32,
    allowed_npkg_roots: Vec<std::path::PathBuf>,
    max_in_flight_bytes: u64,
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, noble_execd::error::Failure> {
    let next = idx.saturating_add(1);
    let val = args.get(next).ok_or_else(|| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("flag `{flag}` requires a value"),
        )
    })?;
    *idx = idx.saturating_add(2);
    Ok(val.clone())
}

fn parse_octal_mode(raw: &str) -> Result<u32, noble_execd::error::Failure> {
    let trimmed = raw.strip_prefix("0o").unwrap_or(raw);
    let parsed = u32::from_str_radix(trimmed, 8).map_err(|e| {
        noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("invalid --socket-mode `{raw}`: {e}"),
        )
    })?;
    if parsed > 0o777 {
        return Err(noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            format!("--socket-mode `{raw}` exceeds 0o777"),
        ));
    }
    Ok(parsed)
}

fn parse_cli(args: &[String]) -> Result<CliOptions, noble_execd::error::Failure> {
    let mut opts = CliOptions {
        socket_path: std::path::PathBuf::from(noble_execd::DEFAULT_SOCKET_PATH),
        cache_dir: std::path::PathBuf::from(noble_execd::DEFAULT_CACHE_DIR),
        pubkey_json: None,
        pubkey_hex: None,
        is_require_replayed: false,
        symbol_exports_dir: None,
        lean_bin: std::path::PathBuf::from(noble_pcc::pcc_elf::DEFAULT_LEAN_BIN),
        nanoda_bin: None,
        con_ron_bin: None,
        leanchecker_paranoid_bin: None,
        timeout_ms: noble_pcc::release::custody::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
        fsverity_mode: noble_execd::cache::FsVerityMode::Auto,
        fsverity_bin: None,
        cache_verify_mode: noble_execd::cache::VerifyMode::Rehash,
        socket_mode: DEFAULT_SOCKET_MODE,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: noble_execd::daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    };

    let mut idx = 1usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "--socket" => opts.socket_path = std::path::PathBuf::from(next_arg(args, &mut idx, "--socket")?),
            "--cache-dir" => opts.cache_dir = std::path::PathBuf::from(next_arg(args, &mut idx, "--cache-dir")?),
            "--pubkey-json" => opts.pubkey_json = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--pubkey-json")?)),
            "--pubkey-hex" => opts.pubkey_hex = Some(next_arg(args, &mut idx, "--pubkey-hex")?),
            "--require-replayed" => {
                opts.is_require_replayed = true;
                idx = idx.saturating_add(1);
            }
            "--symbol-exports-dir" => opts.symbol_exports_dir = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--symbol-exports-dir")?)),
            "--lean-bin" => opts.lean_bin = std::path::PathBuf::from(next_arg(args, &mut idx, "--lean-bin")?),
            "--nanoda-bin" => opts.nanoda_bin = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--nanoda-bin")?)),
            "--con-ron-bin" => opts.con_ron_bin = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--con-ron-bin")?)),
            "--leanchecker-paranoid-bin" => opts.leanchecker_paranoid_bin = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--leanchecker-paranoid-bin")?)),
            "--timeout-ms" => {
                let raw = next_arg(args, &mut idx, "--timeout-ms")?;
                opts.timeout_ms = raw.parse::<u64>().map_err(|e| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        format!("invalid --timeout-ms `{raw}`: {e}"),
                    )
                })?;
            }
            "--fsverity" => opts.fsverity_mode = noble_execd::cache::FsVerityMode::parse(&next_arg(args, &mut idx, "--fsverity")?)?,
            "--fsverity-bin" => opts.fsverity_bin = Some(std::path::PathBuf::from(next_arg(args, &mut idx, "--fsverity-bin")?)),
            "--cache-verify" => opts.cache_verify_mode = noble_execd::cache::VerifyMode::parse(&next_arg(args, &mut idx, "--cache-verify")?)?,
            "--socket-mode" => opts.socket_mode = parse_octal_mode(&next_arg(args, &mut idx, "--socket-mode")?)?,
            "--allowed-npkg-root" => opts.allowed_npkg_roots.push(std::path::PathBuf::from(next_arg(args, &mut idx, "--allowed-npkg-root")?)),
            "--max-in-flight-bytes" => {
                let raw = next_arg(args, &mut idx, "--max-in-flight-bytes")?;
                opts.max_in_flight_bytes = raw.parse::<u64>().map_err(|e| {
                    noble_execd::error::Failure::new(
                        noble_execd::error::E_USAGE,
                        format!("invalid --max-in-flight-bytes `{raw}`: {e}"),
                    )
                })?;
            }
            "--help" | "-h" => {
                print_usage();
                std::process::exit(0);
            }
            other => {
                return Err(noble_execd::error::Failure::new(
                    noble_execd::error::E_USAGE,
                    format!("unknown argument `{other}`"),
                ));
            }
        }
    }
    Ok(opts)
}

fn load_pubkey(opts: &CliOptions) -> Result<noble_pcc::pqc_lms::LmsPublicKey, noble_execd::error::Failure> {
    let pk = match (&opts.pubkey_json, &opts.pubkey_hex) {
        (Some(_), Some(_)) => Err(noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "provide exactly one of --pubkey-json or --pubkey-hex, not both",
        )),
        (None, None) => Err(noble_execd::error::Failure::new(
            noble_execd::error::E_USAGE,
            "pinned root key required: pass --pubkey-json <PATH> or --pubkey-hex <HEX>",
        )),
        (Some(path), None) => {
            let raw = noble_execd::io::read_regular_utf8_bounded(
                path,
                MAX_PUBKEY_JSON_BYTES,
                "pubkey-json",
                "E_WITNESS_INVALID_PUBKEY_JSON",
            )?;
            noble_witness_check::parse_lms_pubkey_json(&raw)
                .map_err(|e| noble_execd::error::Failure::from_witness(&e))
        }
        (None, Some(hex)) => noble_witness_check::parse_lms_pubkey_hex(hex)
            .map_err(|e| noble_execd::error::Failure::from_witness(&e)),
    }?;
    noble_execd::admit::reject_dev_ci_pubkey(&pk)?;
    Ok(pk)
}

fn print_usage() {
    eprintln!(
        "Usage: noble-execd [--socket PATH] [--cache-dir DIR] (--pubkey-json PATH | --pubkey-hex HEX) \
         [--require-replayed] [--fsverity auto|required|off] [--cache-verify rehash|trust-immutable] \
         [--socket-mode OCTAL]"
    );
}

fn run() -> Result<(), noble_execd::error::Failure> {
    let args: Vec<String> = std::env::args().collect();
    let opts = parse_cli(&args)?;
    let pubkey = load_pubkey(&opts)?;
    let live_replay = if opts.is_require_replayed {
        Some(noble_witness_check::PackageSoLiveReplayConfig {
            symbol_exports_dir: opts.symbol_exports_dir.map(|p| p.to_string_lossy().into_owned()),
            lean_bin: opts.lean_bin.to_string_lossy().into_owned(),
            nanoda_bin: opts.nanoda_bin.map(|p| p.to_string_lossy().into_owned()),
            con_ron_bin: opts.con_ron_bin.map(|p| p.to_string_lossy().into_owned()),
            leanchecker_paranoid_bin: opts
                .leanchecker_paranoid_bin
                .map(|p| p.to_string_lossy().into_owned()),
            timeout_ms: opts.timeout_ms,
        })
    } else {
        None
    };

    let config = noble_execd::daemon::Config {
        socket_path: opts.socket_path,
        cache_dir: opts.cache_dir,
        pubkey,
        live_replay,
        fsverity_mode: opts.fsverity_mode,
        fsverity_bin: opts.fsverity_bin,
        cache_verify_mode: opts.cache_verify_mode,
        socket_mode: opts.socket_mode,
        allowed_npkg_roots: opts.allowed_npkg_roots,
        max_in_flight_bytes: opts.max_in_flight_bytes,
    };
    noble_execd::daemon::run_foreground(config)
}

fn main() {
    if let Err(err) = run() {
        eprintln!("{err}");
        std::process::exit(1);
    }
}
