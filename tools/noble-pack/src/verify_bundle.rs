//! Turnkey consumer release-bundle verification (`noble-pack verify-bundle`).
//!
//! Replaces `tools/noble-release/verify-and-run.sh` with a typed, `#![forbid(unsafe_code)]`
//! standalone verifier implementing all 6 consumer verification gates:
//! - `[1/6]` Verify `lib/libnoble_crypto.npkg` (14 symbols, live NLD1 replay + LMS or keyless pins)
//! - `[2/6]` Verify `lib/libnoble_parse.npkg` (3 symbols, live NLD1 replay + LMS or keyless pins)
//! - `[3/6]` Verify 4-ISA fat `lib/libnoble_crypto_fat.npkg` via `bin/noble-pack inspect-isa`
//! - `[4/6]` Compile `examples/ff-consumer-demo/demo.c` with stock C99 compiler (`$CC`/`cc`, zero `-ldl`)
//! - `[5/6]` Run C loader integrity check on all 3 `.npkg` bundles (and `--run-unadmitted-demo` if requested)
//! - `[6/6]` Prove live fail-closed rejections (1-bit `.npkg` tamper, 1-bit `.nld1`/proof_table tamper,
//!   default unreplayed refusal, dev-key refusal, and mismatched `--base-closure-blake3`)

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, DeltaCodeBinding, DeltaVerifyPolicy,
    KernelCheckLimits, BYTEARRAY_REF_MAX_CIC_STEPS,
};
use noble_verify_core::npkg_v3_core::{verify_npkg_v3_structural_bytes, NpkgV3StructuralView};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst, OptionBNoStdLevelAst};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::encode_hex;
use serde::Serialize;
use serde_json::Value;

const MAX_BUNDLE_FILE_BYTES: u64 = 64 * 1024 * 1024;
const MAX_JSON_SCAN_DEPTH: usize = 64;
const MAX_POLICY_UNIVERSE_LEVEL: u64 = 64;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o100_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NOFOLLOW_FLAG: i32 = 0x0100;

const EXPECTED_CRYPTO_SYMBOLS: u64 = 14;
const EXPECTED_PARSE_SYMBOLS: u64 = 3;
const EXPECTED_AARCH64_BLAKE3: &str =
    "9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a";
const EXPECTED_AARCH64_SIZE_BYTES: u64 = 448;
const FAT_EXEC_TAMPER_OFFSET: u64 = 4096;
const EXPECTED_FAT_PROFILES: [&str; 4] =
    ["x86_64-avx512vl", "x86_64-avx2", "aarch64-neon", "wasm32"];

const AUTH_MODE_LMS_PUBKEY: &str = "lms_pubkey";
const AUTH_MODE_PINNED_SPEC_ZERO_KEY: &str = "pinned_spec_id_zero_key";

static WORK_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyBundleAction {
    Help,
    Run(VerifyBundleOptions),
}

/// Closed consumer authentication mode for `noble-pack verify-bundle`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum BundleAuthMode {
    /// Default discovery: uses packaged `pins/root-h10x10-pubkey.json` if present, otherwise
    /// dev/bundle keyless replay (never admitted without explicit production auth + policies).
    #[default]
    DevCiDefault,
    /// Explicit SP 800-208 LMS/HSS public key JSON (`--pubkey` / `--pubkey-json`).
    LmsPubkey(PathBuf),
    /// Keyless exact-code BLAKE3 pin admission (`--require-admitted --keyless-pins`) using
    /// explicit out-of-band `--crypto-pins` and `--parse-pins` manifests.
    KeylessOutOfBandPins {
        crypto_pins: PathBuf,
        parse_pins: PathBuf,
    },
}

/// Closed kernel-replay assurance mode for `noble-pack verify-bundle`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum BundleReplayKernelMode {
    /// Default consumer replay: `#![no_std]` `NoStdLeanKernel` only (`independent_kernel_verified: false`).
    #[default]
    SingleKernelNoStd,
    /// Dual-kernel replay: `#![no_std]` `NoStdLeanKernel` + pinned `con-ron --verified --jobs=1`
    /// backstop (`--require-con-ron <con-ron-bin>`, `independent_kernel_verified: true`).
    DualKernelConRon { con_ron_bin: PathBuf },
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VerifyBundleOptions {
    pub bundle_dir: Option<PathBuf>,
    pub run_unadmitted_demo: bool,
    pub allow_unreplayed_auth_only: bool,
    pub auth_mode: BundleAuthMode,
    pub replay_kernel_mode: BundleReplayKernelMode,
    pub base_ndjson: Option<PathBuf>,
    pub base_closure_blake3: Option<String>,
    pub cc_bin: Option<PathBuf>,
    pub crypto_policy_json: Option<PathBuf>,
    pub parse_policy_json: Option<PathBuf>,
    pub require_admitted: bool,
}

/// Sealed, non-forgeable summary minted SOLELY by [`run_verify_bundle`]
/// (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_pack::verify_bundle::VerifyBundleSummary;
///
/// fn forge() -> VerifyBundleSummary {
///     VerifyBundleSummary {
///         bundle_dir: String::new(),
///         mode: "live_admitted",
///         auth_mode: "lms_pubkey",
///         admitted: true,
///         spec_verified: true,
///         bytearray_ref_verified_symbols: 0,
///         independent_kernel_verified: true,
///         run_unadmitted_demo: false,
///         crypto_npkg_blake3: String::new(),
///         crypto_abi_id: String::new(),
///         crypto_exec_text_len: 0,
///         crypto_uncovered_text_bytes: 0,
///         parse_npkg_blake3: String::new(),
///         parse_exec_text_len: 0,
///         parse_uncovered_text_bytes: 0,
///         fat_host_selected_isa: String::new(),
///         fat_spec_id: String::new(),
///         elapsed_secs: 0,
///         gates_passed: 6,
///     }
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifyBundleSummary {
    bundle_dir: String,
    mode: &'static str,
    auth_mode: &'static str,
    admitted: bool,
    spec_verified: bool,
    bytearray_ref_verified_symbols: usize,
    independent_kernel_verified: bool,
    run_unadmitted_demo: bool,
    crypto_npkg_blake3: String,
    crypto_abi_id: String,
    crypto_exec_text_len: u64,
    crypto_uncovered_text_bytes: u64,
    parse_npkg_blake3: String,
    parse_exec_text_len: u64,
    parse_uncovered_text_bytes: u64,
    fat_host_selected_isa: String,
    fat_spec_id: String,
    elapsed_secs: u64,
    gates_passed: u8,
}

impl VerifyBundleSummary {
    #[must_use]
    pub fn bundle_dir(&self) -> &str {
        &self.bundle_dir
    }

    #[must_use]
    pub const fn mode(&self) -> &'static str {
        self.mode
    }

    #[must_use]
    pub const fn auth_mode(&self) -> &'static str {
        self.auth_mode
    }

    #[must_use]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[must_use]
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }

    #[must_use]
    pub const fn bytearray_ref_verified_symbols(&self) -> usize {
        self.bytearray_ref_verified_symbols
    }

    #[must_use]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[must_use]
    pub const fn run_unadmitted_demo(&self) -> bool {
        self.run_unadmitted_demo
    }

    #[must_use]
    pub fn crypto_npkg_blake3(&self) -> &str {
        &self.crypto_npkg_blake3
    }

    #[must_use]
    pub fn crypto_abi_id(&self) -> &str {
        &self.crypto_abi_id
    }

    #[must_use]
    pub const fn crypto_exec_text_len(&self) -> u64 {
        self.crypto_exec_text_len
    }

    #[must_use]
    pub const fn crypto_uncovered_text_bytes(&self) -> u64 {
        self.crypto_uncovered_text_bytes
    }

    #[must_use]
    pub fn parse_npkg_blake3(&self) -> &str {
        &self.parse_npkg_blake3
    }

    #[must_use]
    pub const fn parse_exec_text_len(&self) -> u64 {
        self.parse_exec_text_len
    }

    #[must_use]
    pub const fn parse_uncovered_text_bytes(&self) -> u64 {
        self.parse_uncovered_text_bytes
    }

    #[must_use]
    pub fn fat_host_selected_isa(&self) -> &str {
        &self.fat_host_selected_isa
    }

    #[must_use]
    pub fn fat_spec_id(&self) -> &str {
        &self.fat_spec_id
    }

    #[must_use]
    pub const fn elapsed_secs(&self) -> u64 {
        self.elapsed_secs
    }

    #[must_use]
    pub const fn gates_passed(&self) -> u8 {
        self.gates_passed
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReplayCheckMode {
    LiveReplay,
    LiveAdmitted,
    UnreplayedAuthOnly,
}

/// Exact authentication mode expected in `noble-witness-check` JSON verdicts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuthCheckKind {
    LmsPubkey,
    KeylessPinnedSpec,
}

impl AuthCheckKind {
    pub const fn expected_json_auth_mode(self) -> &'static str {
        match self {
            Self::LmsPubkey => AUTH_MODE_LMS_PUBKEY,
            Self::KeylessPinnedSpec => AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        }
    }
}

#[derive(Debug)]
pub struct ParsedWitnessVerdict {
    pub npkg_blake3: String,
    pub abi_id: String,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub uncovered_text_bytes: u64,
}

struct WorkDirGuard {
    path: PathBuf,
}

impl WorkDirGuard {
    fn new() -> Result<Self, String> {
        let base = env::temp_dir();
        let pid = std::process::id();
        for _ in 0..64u32 {
            let seq = WORK_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("noble-verify-bundle-{pid}-{seq}"));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                builder.mode(0o700);
            }
            match builder.create(&candidate) {
                Ok(()) => return Ok(Self { path: candidate }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "[FAIL] Failed creating temporary work directory {}: {e}",
                        candidate.display()
                    ));
                }
            }
        }
        Err("[FAIL] Failed allocating unique temporary work directory".to_string())
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for WorkDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Default)]
struct RawCliFlags {
    bundle_dir: Option<PathBuf>,
    run_unadmitted_demo: bool,
    allow_unreplayed_auth_only: bool,
    pubkey_json: Option<PathBuf>,
    base_ndjson: Option<PathBuf>,
    base_closure_blake3: Option<String>,
    crypto_policy_json: Option<PathBuf>,
    parse_policy_json: Option<PathBuf>,
    crypto_pins_json: Option<PathBuf>,
    parse_pins_json: Option<PathBuf>,
    require_admitted: bool,
    keyless_pins: bool,
    con_ron_bin: Option<PathBuf>,
}

enum ResolvedBundleAuth {
    LmsPubkey {
        pubkey_json: PathBuf,
        bundle_crypto_pins: PathBuf,
        bundle_parse_pins: PathBuf,
    },
    DevCiLiveKeyless {
        dev_pubkey_json: PathBuf,
        bundle_crypto_pins: PathBuf,
        bundle_parse_pins: PathBuf,
    },
    DevCiUnreplayedLms {
        pubkey_json: PathBuf,
        bundle_crypto_pins: PathBuf,
        bundle_parse_pins: PathBuf,
    },
    KeylessOutOfBandPins {
        crypto_pins: PathBuf,
        parse_pins: PathBuf,
    },
}

impl ResolvedBundleAuth {
    fn primary_auth_kind(&self) -> AuthCheckKind {
        match self {
            Self::LmsPubkey {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            } => AuthCheckKind::LmsPubkey,
            Self::DevCiLiveKeyless {
                dev_pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            }
            | Self::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins: _,
            } => AuthCheckKind::KeylessPinnedSpec,
        }
    }

    fn summary_auth_mode(&self) -> &'static str {
        self.primary_auth_kind().expected_json_auth_mode()
    }

    fn crypto_release_auth_args(&self) -> Vec<String> {
        match self {
            Self::LmsPubkey {
                pubkey_json,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            } => vec!["--pubkey-json".to_string(), path_arg(pubkey_json)],
            Self::DevCiLiveKeyless {
                dev_pubkey_json: _,
                bundle_crypto_pins,
                bundle_parse_pins: _,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json: _,
                bundle_crypto_pins,
                bundle_parse_pins: _,
            } => vec![
                "--pinned-spec-manifest".to_string(),
                path_arg(bundle_crypto_pins),
            ],
            Self::KeylessOutOfBandPins {
                crypto_pins,
                parse_pins: _,
            } => vec!["--pinned-spec-manifest".to_string(), path_arg(crypto_pins)],
        }
    }

    fn parse_release_auth_args(&self) -> Vec<String> {
        match self {
            Self::LmsPubkey {
                pubkey_json,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            } => vec!["--pubkey-json".to_string(), path_arg(pubkey_json)],
            Self::DevCiLiveKeyless {
                dev_pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins,
            } => vec![
                "--pinned-spec-manifest".to_string(),
                path_arg(bundle_parse_pins),
            ],
            Self::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins,
            } => vec!["--pinned-spec-manifest".to_string(), path_arg(parse_pins)],
        }
    }

    fn crypto_pins_path(&self) -> &Path {
        match self {
            Self::LmsPubkey {
                pubkey_json: _,
                bundle_crypto_pins,
                bundle_parse_pins: _,
            }
            | Self::DevCiLiveKeyless {
                dev_pubkey_json: _,
                bundle_crypto_pins,
                bundle_parse_pins: _,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json: _,
                bundle_crypto_pins,
                bundle_parse_pins: _,
            } => bundle_crypto_pins.as_path(),
            Self::KeylessOutOfBandPins {
                crypto_pins,
                parse_pins: _,
            } => crypto_pins.as_path(),
        }
    }

    fn parse_pins_path(&self) -> &Path {
        match self {
            Self::LmsPubkey {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins,
            }
            | Self::DevCiLiveKeyless {
                dev_pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins,
            } => bundle_parse_pins.as_path(),
            Self::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins,
            } => parse_pins.as_path(),
        }
    }

    fn tamper_pubkey_json(&self) -> Option<&Path> {
        match self {
            Self::LmsPubkey {
                pubkey_json,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            }
            | Self::DevCiUnreplayedLms {
                pubkey_json,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            } => Some(pubkey_json.as_path()),
            Self::DevCiLiveKeyless {
                dev_pubkey_json,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            } => Some(dev_pubkey_json.as_path()),
            Self::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins: _,
            } => None,
        }
    }

    fn run_secondary_bundle_keyless_check(&self) -> bool {
        !matches!(
            self,
            Self::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins: _,
            }
        )
    }
}

struct BundlePaths {
    bundle_dir: PathBuf,
    witness_bin: PathBuf,
    pack_bin: PathBuf,
    crypto_npkg: PathBuf,
    parse_npkg: PathBuf,
    fat_npkg: PathBuf,
    root_pubkey_json: PathBuf,
    dev_pubkey_json: PathBuf,
    bundle_spec_pins: PathBuf,
    bundle_parse_spec_pins: PathBuf,
    unified_admission_policy: PathBuf,
    dropin_manifest: PathBuf,
    dropin_pinned_spec: PathBuf,
    demo_src: PathBuf,
    proofs_dir: PathBuf,
    include_dir: PathBuf,
}

impl BundlePaths {
    fn from_dir(bundle_dir: PathBuf) -> Self {
        Self {
            witness_bin: bundle_dir.join("bin/noble-witness-check"),
            pack_bin: bundle_dir.join("bin/noble-pack"),
            crypto_npkg: bundle_dir.join("lib/libnoble_crypto.npkg"),
            parse_npkg: bundle_dir.join("lib/libnoble_parse.npkg"),
            fat_npkg: bundle_dir.join("lib/libnoble_crypto_fat.npkg"),
            root_pubkey_json: bundle_dir.join("pins/root-h10x10-pubkey.json"),
            dev_pubkey_json: bundle_dir.join("pins/dev-ci-lms-pubkey.json"),
            bundle_spec_pins: bundle_dir.join("pins/spec-pins.json"),
            bundle_parse_spec_pins: bundle_dir.join("pins/parse-spec-pins.json"),
            unified_admission_policy: bundle_dir.join("pins/admission-policy.json"),
            dropin_manifest: bundle_dir.join("manifest.json"),
            dropin_pinned_spec: bundle_dir.join("pins/pinned-spec-manifest.json"),
            demo_src: bundle_dir.join("examples/ff-consumer-demo/demo.c"),
            proofs_dir: bundle_dir.join("proofs"),
            include_dir: bundle_dir.join("include"),
            bundle_dir,
        }
    }
}

struct BundleRunCtx<'a> {
    paths: &'a BundlePaths,
    mode: ReplayCheckMode,
    auth: &'a ResolvedBundleAuth,
    kernel_mode: &'a BundleReplayKernelMode,
    base_ndjson: Option<&'a Path>,
    base_closure_pin: Option<&'a str>,
    crypto_policy: Option<&'a Path>,
    parse_policy: Option<&'a Path>,
}

pub fn verify_bundle_usage() -> &'static str {
    "\
Usage: noble-pack verify-bundle [OPTIONS]

Run the 6-gate standalone consumer verification and fail-closed tamper suite on an unpacked
Noble consumer release bundle (zero Nix, zero Lean, zero Rust toolchain, zero dlopen).

Options:
  --bundle-dir <DIR>            Unpacked consumer bundle root (default: auto-detect from cwd or executable path)
  --run-unadmitted-demo         Execute demo kernels as explicitly unadmitted code (default: integrity check only)
  --allow-unreplayed-auth-only  Explicitly run non-replayed auth with admitted=false (default: mandatory NLD1 replay)
  --pubkey <JSON>               Custom SP 800-208 LMS/HSS public key JSON (alias: --pubkey-json)
  --base-ndjson <PATH>          Custom base NDJSON/NLD1 checkpoint file
  --base-closure-blake3 <HEX>   Pin expected 64-hex base closure BLAKE3 digest
  --crypto-policy <JSON>        Consumer-owned noble-npkg-v3-admission-policy/v1 JSON for libnoble_crypto.npkg
  --parse-policy <JSON>         Consumer-owned noble-npkg-v3-admission-policy/v1 JSON for libnoble_parse.npkg
  --crypto-pins <JSON>          Out-of-band noble-pinned-spec-manifest/v2 JSON for libnoble_crypto.npkg (requires --keyless-pins)
  --parse-pins <JSON>           Out-of-band noble-pinned-spec-manifest/v2 JSON for libnoble_parse.npkg (requires --keyless-pins)
  --require-admitted            Require full production admission (admitted=true AND spec_verified=true)
  --keyless-pins                Use out-of-band keyless BLAKE3 pins + DeltaCodeBinding instead of LMS pubkey (requires --require-admitted, --crypto-pins, --parse-pins, --crypto-policy, --parse-policy)
  --require-con-ron <PATH>      Run pinned con-ron dual-kernel backstop (independent_kernel_verified=true)
  -h, --help                    Show this help message and exit
"
}

fn take_opt_val(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    let raw = &args[*idx];
    if let Some(eq_pos) = raw.find('=') {
        let val = &raw[eq_pos + 1..];
        if val.is_empty() {
            return Err(format!("[FAIL] {flag} requires a non-empty value"));
        }
        *idx += 1;
        return Ok(val.to_string());
    }
    let val = args
        .get(*idx + 1)
        .ok_or_else(|| format!("[FAIL] {flag} requires a value"))?;
    if val.is_empty() {
        return Err(format!("[FAIL] {flag} requires a non-empty value"));
    }
    *idx += 2;
    Ok(val.clone())
}

fn parse_one_cli_flag(
    args: &[String],
    idx: &mut usize,
    raw: &mut RawCliFlags,
) -> Result<bool, String> {
    let arg = args[*idx].as_str();
    if arg == "-h" || arg == "--help" {
        return Ok(true);
    } else if arg == "--bundle-dir" || arg.starts_with("--bundle-dir=") {
        raw.bundle_dir = Some(PathBuf::from(take_opt_val(args, idx, "--bundle-dir")?));
    } else if arg == "--run-unadmitted-demo" {
        raw.run_unadmitted_demo = true;
        *idx += 1;
    } else if arg == "--allow-unreplayed-auth-only" {
        raw.allow_unreplayed_auth_only = true;
        *idx += 1;
    } else if arg == "--pubkey" || arg.starts_with("--pubkey=") {
        raw.pubkey_json = Some(PathBuf::from(take_opt_val(args, idx, "--pubkey")?));
    } else if arg == "--pubkey-json" || arg.starts_with("--pubkey-json=") {
        raw.pubkey_json = Some(PathBuf::from(take_opt_val(args, idx, "--pubkey-json")?));
    } else if arg == "--base-ndjson" || arg.starts_with("--base-ndjson=") {
        raw.base_ndjson = Some(PathBuf::from(take_opt_val(args, idx, "--base-ndjson")?));
    } else if arg == "--base-closure-blake3" || arg.starts_with("--base-closure-blake3=") {
        raw.base_closure_blake3 = Some(take_opt_val(args, idx, "--base-closure-blake3")?);
    } else if arg == "--crypto-policy" || arg.starts_with("--crypto-policy=") {
        raw.crypto_policy_json = Some(PathBuf::from(take_opt_val(args, idx, "--crypto-policy")?));
    } else if arg == "--parse-policy" || arg.starts_with("--parse-policy=") {
        raw.parse_policy_json = Some(PathBuf::from(take_opt_val(args, idx, "--parse-policy")?));
    } else if arg == "--crypto-pins" || arg.starts_with("--crypto-pins=") {
        raw.crypto_pins_json = Some(PathBuf::from(take_opt_val(args, idx, "--crypto-pins")?));
    } else if arg == "--parse-pins" || arg.starts_with("--parse-pins=") {
        raw.parse_pins_json = Some(PathBuf::from(take_opt_val(args, idx, "--parse-pins")?));
    } else if arg == "--require-admitted" {
        raw.require_admitted = true;
        *idx += 1;
    } else if arg == "--keyless-pins" {
        raw.keyless_pins = true;
        *idx += 1;
    } else if arg == "--require-con-ron" || arg.starts_with("--require-con-ron=") {
        raw.con_ron_bin = Some(PathBuf::from(take_opt_val(args, idx, "--require-con-ron")?));
    } else {
        return Err(format!("[FAIL] Unknown argument: {arg}"));
    }
    Ok(false)
}

fn build_options_from_raw(raw: RawCliFlags) -> Result<VerifyBundleOptions, String> {
    let has_pins_flag = raw.crypto_pins_json.is_some() || raw.parse_pins_json.is_some();
    let has_policy_flag = raw.crypto_policy_json.is_some() || raw.parse_policy_json.is_some();
    if raw.allow_unreplayed_auth_only
        && (raw.require_admitted
            || has_policy_flag
            || raw.keyless_pins
            || has_pins_flag
            || raw.con_ron_bin.is_some())
    {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --require-admitted/--crypto-policy/--parse-policy/--keyless-pins/--crypto-pins/--parse-pins/--require-con-ron cannot be combined with --allow-unreplayed-auth-only"
                .to_string(),
        );
    }
    if has_pins_flag && !raw.keyless_pins {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --crypto-pins and --parse-pins require --keyless-pins --require-admitted"
                .to_string(),
        );
    }
    if raw.keyless_pins && raw.pubkey_json.is_some() {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --keyless-pins cannot be combined with --pubkey"
                .to_string(),
        );
    }
    if raw.keyless_pins && !raw.require_admitted {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED: --keyless-pins requires --require-admitted"
                .to_string(),
        );
    }
    let auth_mode = if raw.keyless_pins {
        let (Some(crypto_pins), Some(parse_pins)) = (raw.crypto_pins_json, raw.parse_pins_json)
        else {
            return Err(
                "[FAIL] E_KEYLESS_PINS_REQUIRED: --keyless-pins requires explicit out-of-band --crypto-pins <JSON> and --parse-pins <JSON>"
                    .to_string(),
            );
        };
        BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins,
            parse_pins,
        }
    } else if let Some(pk) = raw.pubkey_json {
        BundleAuthMode::LmsPubkey(pk)
    } else {
        BundleAuthMode::DevCiDefault
    };
    let replay_kernel_mode = match raw.con_ron_bin {
        Some(con_ron_bin) => BundleReplayKernelMode::DualKernelConRon { con_ron_bin },
        None => BundleReplayKernelMode::SingleKernelNoStd,
    };
    let opts = VerifyBundleOptions {
        bundle_dir: raw.bundle_dir,
        run_unadmitted_demo: raw.run_unadmitted_demo,
        allow_unreplayed_auth_only: raw.allow_unreplayed_auth_only,
        auth_mode,
        replay_kernel_mode,
        base_ndjson: raw.base_ndjson,
        base_closure_blake3: raw.base_closure_blake3,
        cc_bin: None,
        crypto_policy_json: raw.crypto_policy_json,
        parse_policy_json: raw.parse_policy_json,
        require_admitted: raw.require_admitted,
    };
    validate_verify_bundle_option_flags(&opts)?;
    Ok(opts)
}

pub fn parse_verify_bundle_args(args: &[String]) -> Result<VerifyBundleAction, String> {
    let mut raw = RawCliFlags::default();
    let mut i = 0usize;
    while i < args.len() {
        if parse_one_cli_flag(args, &mut i, &mut raw)? {
            return Ok(VerifyBundleAction::Help);
        }
    }
    let opts = build_options_from_raw(raw)?;
    Ok(VerifyBundleAction::Run(opts))
}

fn validate_verify_bundle_option_flags(opts: &VerifyBundleOptions) -> Result<(), String> {
    let has_policy_flag = opts.crypto_policy_json.is_some() || opts.parse_policy_json.is_some();
    let is_keyless = matches!(
        opts.auth_mode,
        BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins: _,
            parse_pins: _,
        }
    );
    let is_dual_kernel = matches!(
        opts.replay_kernel_mode,
        BundleReplayKernelMode::DualKernelConRon { con_ron_bin: _ }
    );
    if opts.allow_unreplayed_auth_only
        && (opts.require_admitted || has_policy_flag || is_keyless || is_dual_kernel)
    {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --require-admitted/--crypto-policy/--parse-policy/--keyless-pins/--require-con-ron cannot be combined with --allow-unreplayed-auth-only"
                .to_string(),
        );
    }
    if is_keyless && !opts.require_admitted {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED: --keyless-pins requires --require-admitted"
                .to_string(),
        );
    }
    if has_policy_flag && !opts.require_admitted {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED: --crypto-policy and --parse-policy require --require-admitted"
                .to_string(),
        );
    }
    if is_keyless && (opts.crypto_policy_json.is_none() || opts.parse_policy_json.is_none()) {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --keyless-pins --require-admitted requires explicit out-of-band --crypto-policy <JSON> and --parse-policy <JSON>"
                .to_string(),
        );
    }
    Ok(())
}

fn warn_if_path_inside_bundle(label: &str, path: &Path, bundle_dir: &Path) {
    let canon_bundle = fs::canonicalize(bundle_dir).unwrap_or_else(|_| bundle_dir.to_path_buf());
    let canon_path = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    if canon_path.starts_with(&canon_bundle) {
        eprintln!(
            "[WARN] {label} ({}) resides inside the bundle directory ({}); out-of-band consumer storage is recommended",
            path.display(),
            bundle_dir.display()
        );
    }
}

fn resolve_keyless_admission_policies(
    opts: &VerifyBundleOptions,
    bundle_dir: &Path,
    crypto_pins: &Path,
    parse_pins: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    for (name, path) in [
        ("out-of-band crypto pins", crypto_pins),
        ("out-of-band parse pins", parse_pins),
    ] {
        if !path.is_file() {
            return Err(format!(
                "[FAIL] E_KEYLESS_PINS_REQUIRED: missing {name} file: {}",
                path.display()
            ));
        }
        warn_if_path_inside_bundle(name, path, bundle_dir);
    }
    let Some(crypto_path) = opts.crypto_policy_json.clone() else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --keyless-pins --require-admitted requires explicit --crypto-policy <JSON>"
                .to_string(),
        );
    };
    let Some(parse_path) = opts.parse_policy_json.clone() else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --keyless-pins --require-admitted requires explicit --parse-policy <JSON>"
                .to_string(),
        );
    };
    warn_if_path_inside_bundle("crypto admission policy", &crypto_path, bundle_dir);
    warn_if_path_inside_bundle("parse admission policy", &parse_path, bundle_dir);
    Ok((crypto_path, parse_path))
}

fn resolve_lms_admission_policies(
    opts: &VerifyBundleOptions,
    bundle_dir: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    let BundleAuthMode::LmsPubkey(pubkey_path) = &opts.auth_mode else {
        return Err(
            "[FAIL] E_PRODUCTION_PUBKEY_REQUIRED: --require-admitted requires an explicit \
             out-of-band production LMS/HSS public key (--pubkey <JSON>) or --keyless-pins \
             (silent in-bundle pins/root-h10x10-pubkey.json fallback is forbidden)"
                .to_string(),
        );
    };
    if !pubkey_path.is_file() {
        return Err(format!(
            "[FAIL] E_PRODUCTION_PUBKEY_REQUIRED: missing explicit --pubkey file: {}",
            pubkey_path.display()
        ));
    }
    warn_if_path_inside_bundle("LMS pubkey", pubkey_path, bundle_dir);
    let Some(crypto_path) = opts.crypto_policy_json.clone() else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --require-admitted requires explicit \
             out-of-band --crypto-policy <JSON> (silent in-bundle policy fallback is forbidden)"
                .to_string(),
        );
    };
    let Some(parse_path) = opts.parse_policy_json.clone() else {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_REQUIRED: --require-admitted requires explicit \
             out-of-band --parse-policy <JSON> (silent in-bundle policy fallback is forbidden)"
                .to_string(),
        );
    };
    warn_if_path_inside_bundle("crypto admission policy", &crypto_path, bundle_dir);
    warn_if_path_inside_bundle("parse admission policy", &parse_path, bundle_dir);
    Ok((crypto_path, parse_path))
}

pub fn resolve_admission_policies(
    opts: &VerifyBundleOptions,
    bundle_dir: &Path,
) -> Result<Option<(PathBuf, PathBuf)>, String> {
    validate_verify_bundle_option_flags(opts)?;
    if !opts.require_admitted {
        return Ok(None);
    }
    let (crypto_path, parse_path) = match &opts.auth_mode {
        BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins,
            parse_pins,
        } => resolve_keyless_admission_policies(opts, bundle_dir, crypto_pins, parse_pins)?,
        BundleAuthMode::LmsPubkey(_) | BundleAuthMode::DevCiDefault => {
            resolve_lms_admission_policies(opts, bundle_dir)?
        }
    };
    for (name, path) in [
        ("crypto admission policy", &crypto_path),
        ("parse admission policy", &parse_path),
    ] {
        if !path.is_file() {
            return Err(format!(
                "[FAIL] E_ADMISSION_POLICY_REQUIRED: missing {name} file: {}",
                path.display()
            ));
        }
    }
    Ok(Some((crypto_path, parse_path)))
}

fn expected_ikv_for_kernel_mode(kernel_mode: &BundleReplayKernelMode) -> bool {
    match kernel_mode {
        BundleReplayKernelMode::SingleKernelNoStd => false,
        BundleReplayKernelMode::DualKernelConRon { con_ron_bin: _ } => true,
    }
}

fn validate_admitted_witness_verdict(
    val: &Value,
    label: &str,
    auth_kind: AuthCheckKind,
    kernel_mode: &BundleReplayKernelMode,
    expected_symbols: u64,
    raw_stdout: &str,
) -> Result<(), String> {
    let status = val.get("status").and_then(Value::as_str).unwrap_or("");
    let status_ok = status == "verified_live_replayed" || status == "spec_verified";
    let admitted = val.get("admitted").and_then(Value::as_bool);
    let authenticated = val.get("authenticated").and_then(Value::as_bool);
    let verified = val.get("verified").and_then(Value::as_bool);
    let code_bound = val.get("code_bound").and_then(Value::as_bool);
    let live_replayed = val.get("live_replayed").and_then(Value::as_bool);
    let auth_mode = val.get("auth_mode").and_then(Value::as_str);
    let expected_auth_mode = auth_kind.expected_json_auth_mode();
    let ikv = val
        .get("independent_kernel_verified")
        .and_then(Value::as_bool);
    let expected_ikv = expected_ikv_for_kernel_mode(kernel_mode);
    let exported_syms = val.get("exported_symbol_count").and_then(Value::as_u64);
    let replayed_syms = val.get("replayed_symbol_count").and_then(Value::as_u64);
    let verified_syms = val.get("verified_symbol_count").and_then(Value::as_u64);
    let spec_verified_ok = match (val.get("spec_verified"), val.get("verification_depth")) {
        (Some(sv), Some(dv)) => sv.as_bool() == Some(true) && dv.as_str() == Some("spec_verified"),
        (Some(sv), None) => sv.as_bool() == Some(true),
        (None, Some(dv)) => dv.as_str() == Some("spec_verified"),
        (None, None) => false,
    };
    let statement_bound_ok = match val.get("statement_bound") {
        Some(sb) => sb.as_bool() == Some(true),
        // `noble-witness-check-npkg/v1` omits the separate `statement_bound` key and encodes
        // `statement_bound && code_bound` via `admitted == true`, `code_bound == true`, and
        // `verification_depth == "spec_verified"`.
        None => true,
    };
    if !status_ok
        || admitted != Some(true)
        || authenticated != Some(true)
        || !spec_verified_ok
        || !statement_bound_ok
        || verified != Some(true)
        || code_bound != Some(true)
        || live_replayed != Some(true)
        || auth_mode != Some(expected_auth_mode)
        || ikv != Some(expected_ikv)
        || exported_syms != Some(expected_symbols)
        || replayed_syms != Some(expected_symbols)
        || verified_syms != Some(expected_symbols)
    {
        return Err(format!(
            "[FAIL] E_BUNDLE_NOT_ADMITTED: {label} did not satisfy admitted spec_verified verdict \
             (expected auth_mode={expected_auth_mode}, independent_kernel_verified={expected_ikv}):\n{raw_stdout}"
        ));
    }
    Ok(())
}

fn validate_live_replay_verdict(
    val: &Value,
    label: &str,
    auth_kind: AuthCheckKind,
    kernel_mode: &BundleReplayKernelMode,
    expected_symbols: u64,
    raw_stdout: &str,
) -> Result<(), String> {
    let status = val.get("status").and_then(Value::as_str).unwrap_or("");
    let admitted = val.get("admitted").and_then(Value::as_bool);
    let authenticated = val.get("authenticated").and_then(Value::as_bool);
    let live_replayed = val.get("live_replayed").and_then(Value::as_bool);
    let auth_mode = val.get("auth_mode").and_then(Value::as_str);
    let expected_auth_mode = auth_kind.expected_json_auth_mode();
    let ikv = val
        .get("independent_kernel_verified")
        .and_then(Value::as_bool);
    let expected_ikv = expected_ikv_for_kernel_mode(kernel_mode);
    let exported_symbol_count = val.get("exported_symbol_count").and_then(Value::as_u64);
    let replayed_symbol_count = val.get("replayed_symbol_count").and_then(Value::as_u64);
    if status != "replayed_unbound_unadmitted"
        || authenticated != Some(true)
        || live_replayed != Some(true)
        || admitted != Some(false)
        || auth_mode != Some(expected_auth_mode)
        || ikv != Some(expected_ikv)
        || exported_symbol_count != Some(expected_symbols)
        || replayed_symbol_count != Some(expected_symbols)
    {
        return Err(format!(
            "[FAIL] Unexpected {label} replay verdict (expected auth_mode={expected_auth_mode}, independent_kernel_verified={expected_ikv}):\n{raw_stdout}"
        ));
    }
    Ok(())
}

fn validate_unreplayed_verdict(
    val: &Value,
    label: &str,
    auth_kind: AuthCheckKind,
    expected_symbols: u64,
    raw_stdout: &str,
) -> Result<(), String> {
    let status = val.get("status").and_then(Value::as_str).unwrap_or("");
    let admitted = val.get("admitted").and_then(Value::as_bool);
    let authenticated = val.get("authenticated").and_then(Value::as_bool);
    let verified = val.get("verified").and_then(Value::as_bool);
    let auth_mode = val.get("auth_mode").and_then(Value::as_str);
    let expected_auth_mode = auth_kind.expected_json_auth_mode();
    let exported_symbol_count = val.get("exported_symbol_count").and_then(Value::as_u64);
    let verified_symbol_count = val.get("verified_symbol_count").and_then(Value::as_u64);
    let auth_specific_ok = match auth_kind {
        AuthCheckKind::LmsPubkey => verified == Some(false) && authenticated == Some(true),
        AuthCheckKind::KeylessPinnedSpec => {
            authenticated == Some(true) && val.get("pinned_spec_ids").is_some_and(Value::is_null)
        }
    };
    if status != "authenticated_unreplayed"
        || admitted != Some(false)
        || auth_mode != Some(expected_auth_mode)
        || exported_symbol_count != Some(expected_symbols)
        || verified_symbol_count != Some(0)
        || !auth_specific_ok
    {
        return Err(format!(
            "[FAIL] Unexpected {label} LMS/auth verdict (expected auth_mode={expected_auth_mode}):\n{raw_stdout}"
        ));
    }
    Ok(())
}

fn validate_text_coverage_and_extract(
    val: &Value,
    label: &str,
    mode: ReplayCheckMode,
) -> Result<ParsedWitnessVerdict, String> {
    // Symbol coverage is measured, not assumed (audit F7).
    let exec_text_len = val
        .get("exec_text_len")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing exec_text_len in verdict"))?;
    let unverified_text_bytes = val
        .get("unverified_text_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing unverified_text_bytes in verdict"))?;
    let uncovered_text_bytes = val
        .get("uncovered_text_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing uncovered_text_bytes in verdict"))?;
    if uncovered_text_bytes > exec_text_len {
        return Err(format!(
            "[FAIL] {label}: uncovered_text_bytes={uncovered_text_bytes} must be <= exec_text_len={exec_text_len}"
        ));
    }
    if mode == ReplayCheckMode::LiveAdmitted {
        if unverified_text_bytes > uncovered_text_bytes {
            return Err(format!(
                "[FAIL] E_BUNDLE_NOT_ADMITTED: {label}: unverified_text_bytes={unverified_text_bytes} exceeds uncovered_text_bytes={uncovered_text_bytes}"
            ));
        }
    } else if unverified_text_bytes != exec_text_len {
        return Err(format!(
            "[FAIL] {label}: unverified_text_bytes={unverified_text_bytes} must equal exec_text_len={exec_text_len} while admitted=false"
        ));
    }
    let exec_text_off = val
        .get("exec_text_off")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("[FAIL] {label}: missing exec_text_off in verdict"))?;
    let npkg_blake3 = val
        .get("npkg_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] {label}: missing npkg_blake3 in verdict"))?
        .to_string();
    let abi_id = val
        .get("abi_id")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] {label}: missing abi_id in verdict"))?
        .to_string();
    Ok(ParsedWitnessVerdict {
        npkg_blake3,
        abi_id,
        exec_text_off,
        exec_text_len,
        uncovered_text_bytes,
    })
}

pub fn parse_and_validate_witness_verdict(
    output: &Output,
    label: &str,
    mode: ReplayCheckMode,
    auth_kind: AuthCheckKind,
    kernel_mode: &BundleReplayKernelMode,
    expected_symbols: u64,
) -> Result<ParsedWitnessVerdict, String> {
    if !output.status.success() {
        return Err(format!(
            "[FAIL] {label} failed (exit={}):\n{}",
            output.status,
            combined_output_text(output)
        ));
    }
    let raw_stdout = String::from_utf8_lossy(&output.stdout);
    let val: Value =
        parse_json_strict_str(&raw_stdout, label).map_err(|e| format!("{e}\n{raw_stdout}"))?;
    match mode {
        ReplayCheckMode::LiveReplay => {
            validate_live_replay_verdict(
                &val,
                label,
                auth_kind,
                kernel_mode,
                expected_symbols,
                &raw_stdout,
            )?;
        }
        ReplayCheckMode::LiveAdmitted => {
            validate_admitted_witness_verdict(
                &val,
                label,
                auth_kind,
                kernel_mode,
                expected_symbols,
                &raw_stdout,
            )?;
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            validate_unreplayed_verdict(&val, label, auth_kind, expected_symbols, &raw_stdout)?;
        }
    }
    validate_text_coverage_and_extract(&val, label, mode)
}

fn resolve_bundle_dir(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(dir) = explicit {
        return Ok(fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf()));
    }
    let cwd = env::current_dir()
        .map_err(|e| format!("[FAIL] Failed resolving current directory: {e}"))?;
    if cwd.join("lib/libnoble_crypto.npkg").exists() {
        return Ok(fs::canonicalize(&cwd).unwrap_or(cwd));
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(grandparent) = exe.parent().and_then(Path::parent) {
            if grandparent.join("lib/libnoble_crypto.npkg").exists() {
                return Ok(
                    fs::canonicalize(grandparent).unwrap_or_else(|_| grandparent.to_path_buf())
                );
            }
        }
    }
    Ok(cwd)
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn find_program_in_path(prog: &str) -> Option<PathBuf> {
    let as_path = Path::new(prog);
    if as_path.components().count() > 1 {
        return is_executable_file(as_path).then(|| as_path.to_path_buf());
    }
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(prog);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn discover_cc_bin(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(cc) = explicit {
        if is_executable_file(cc) {
            return Ok(cc.to_path_buf());
        }
        return Err(format!(
            "[FAIL] Explicit C compiler is not executable: {}",
            cc.display()
        ));
    }
    if let Ok(cc_env) = env::var("CC") {
        let trimmed = cc_env.trim();
        if !trimmed.is_empty() {
            if let Some(found) = find_program_in_path(trimmed) {
                return Ok(found);
            }
            return Err(format!(
                "[FAIL] $CC compiler `{trimmed}` not found or not executable"
            ));
        }
    }
    for cand in ["cc", "gcc", "clang"] {
        if let Some(found) = find_program_in_path(cand) {
            return Ok(found);
        }
    }
    Err("[FAIL] No C99 compiler found (tried $CC, cc, gcc, clang)".to_string())
}

fn flip_bit_at(file: &Path, offset: u64) -> Result<(), String> {
    reject_symlink_in_path(file, "tamper file")?;
    let mut opts = OpenOptions::new();
    opts.read(true).write(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }
    let mut handle = opts.open(file).map_err(|e| {
        format!(
            "[FAIL] Failed opening {} for tamper flip: {e}",
            file.display()
        )
    })?;
    let meta = handle
        .metadata()
        .map_err(|e| format!("[FAIL] Failed stat {}: {e}", file.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "[FAIL] Tamper target {} is not a regular file",
            file.display()
        ));
    }
    let file_len = meta.len();
    if offset >= file_len {
        return Err(format!(
            "[FAIL] Tamper offset {offset} out of bounds for {} (len={file_len})",
            file.display()
        ));
    }
    handle.seek(SeekFrom::Start(offset)).map_err(|e| {
        format!(
            "[FAIL] Failed seeking to offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    let mut byte = [0u8; 1];
    handle.read_exact(&mut byte).map_err(|e| {
        format!(
            "[FAIL] Failed reading byte at offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    byte[0] ^= 1;
    handle.seek(SeekFrom::Start(offset)).map_err(|e| {
        format!(
            "[FAIL] Failed rewinding to offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    handle.write_all(&byte).map_err(|e| {
        format!(
            "[FAIL] Failed writing flipped byte at offset {offset} in {}: {e}",
            file.display()
        )
    })?;
    handle
        .flush()
        .map_err(|e| format!("[FAIL] Failed flushing {}: {e}", file.display()))?;
    Ok(())
}

fn combined_output_text(output: &Output) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    match (stdout.trim().is_empty(), stderr.trim().is_empty()) {
        (true, true) => String::new(),
        (false, true) => stdout.into_owned(),
        (true, false) => stderr.into_owned(),
        (false, false) => format!("{stdout}\n{stderr}"),
    }
}

fn extract_inline_error_code(text: &str) -> Option<String> {
    let key = "\"error_code\"";
    let pos = text.find(key)?;
    let rest = &text[pos + key.len()..];
    let colon = rest.find(':')?;
    let quoted = rest[colon + 1..].trim_start().strip_prefix('"')?;
    let end_q = quoted.find('"')?;
    Some(quoted[..end_q].to_string())
}

fn extract_error_code(text: &str) -> String {
    if let Ok(val) = serde_json::from_str::<Value>(text.trim()) {
        if let Some(code) = val.get("error_code").and_then(Value::as_str) {
            return code.to_string();
        }
    }
    for line in text.lines() {
        if let Ok(val) = serde_json::from_str::<Value>(line.trim()) {
            if let Some(code) = val.get("error_code").and_then(Value::as_str) {
                return code.to_string();
            }
        }
    }
    extract_inline_error_code(text).unwrap_or_else(|| "rejected".to_string())
}

fn run_capture(program: &Path, args: &[String], label: &str) -> Result<Output, String> {
    Command::new(program)
        .args(args)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| {
            format!(
                "[FAIL] Failed spawning {label} ({}): {e}",
                program.display()
            )
        })
}

fn push_opt_base_pin(args: &mut Vec<String>, base_closure_pin: Option<&str>) {
    if let Some(pin) = base_closure_pin {
        args.push("--base-closure-blake3".to_string());
        args.push(pin.to_string());
    }
}

fn push_kernel_mode_args(args: &mut Vec<String>, kernel_mode: &BundleReplayKernelMode) {
    if let BundleReplayKernelMode::DualKernelConRon { con_ron_bin } = kernel_mode {
        args.push("--require-con-ron".to_string());
        args.push("--con-ron-bin".to_string());
        args.push(path_arg(con_ron_bin));
    }
}

fn path_arg(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn resolve_bundle_auth(
    opts: &VerifyBundleOptions,
    mode: ReplayCheckMode,
    paths: &BundlePaths,
) -> ResolvedBundleAuth {
    match &opts.auth_mode {
        BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins,
            parse_pins,
        } => ResolvedBundleAuth::KeylessOutOfBandPins {
            crypto_pins: crypto_pins.clone(),
            parse_pins: parse_pins.clone(),
        },
        BundleAuthMode::LmsPubkey(pk) => ResolvedBundleAuth::LmsPubkey {
            pubkey_json: pk.clone(),
            bundle_crypto_pins: paths.bundle_spec_pins.clone(),
            bundle_parse_pins: paths.bundle_parse_spec_pins.clone(),
        },
        BundleAuthMode::DevCiDefault => match mode {
            ReplayCheckMode::UnreplayedAuthOnly => ResolvedBundleAuth::DevCiUnreplayedLms {
                pubkey_json: paths.dev_pubkey_json.clone(),
                bundle_crypto_pins: paths.bundle_spec_pins.clone(),
                bundle_parse_pins: paths.bundle_parse_spec_pins.clone(),
            },
            ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
                if paths.root_pubkey_json.is_file() {
                    ResolvedBundleAuth::LmsPubkey {
                        pubkey_json: paths.root_pubkey_json.clone(),
                        bundle_crypto_pins: paths.bundle_spec_pins.clone(),
                        bundle_parse_pins: paths.bundle_parse_spec_pins.clone(),
                    }
                } else {
                    ResolvedBundleAuth::DevCiLiveKeyless {
                        dev_pubkey_json: paths.dev_pubkey_json.clone(),
                        bundle_crypto_pins: paths.bundle_spec_pins.clone(),
                        bundle_parse_pins: paths.bundle_parse_spec_pins.clone(),
                    }
                }
            }
        },
    }
}

fn check_required_bundle_files(
    paths: &BundlePaths,
    auth: &ResolvedBundleAuth,
    kernel_mode: &BundleReplayKernelMode,
) -> Result<(), String> {
    let inc_npkg = paths.include_dir.join("noble_npkg.h");
    let inc_crypto = paths.include_dir.join("noble_crypto.h");
    let inc_parse = paths.include_dir.join("noble_parse.h");
    let mut required: Vec<&Path> = vec![
        paths.witness_bin.as_path(),
        paths.pack_bin.as_path(),
        paths.crypto_npkg.as_path(),
        paths.parse_npkg.as_path(),
        paths.fat_npkg.as_path(),
        paths.demo_src.as_path(),
        inc_npkg.as_path(),
        inc_crypto.as_path(),
        inc_parse.as_path(),
    ];
    match auth {
        ResolvedBundleAuth::LmsPubkey {
            pubkey_json,
            bundle_crypto_pins,
            bundle_parse_pins,
        }
        | ResolvedBundleAuth::DevCiUnreplayedLms {
            pubkey_json,
            bundle_crypto_pins,
            bundle_parse_pins,
        } => {
            required.push(pubkey_json.as_path());
            required.push(bundle_crypto_pins.as_path());
            required.push(bundle_parse_pins.as_path());
        }
        ResolvedBundleAuth::DevCiLiveKeyless {
            dev_pubkey_json,
            bundle_crypto_pins,
            bundle_parse_pins,
        } => {
            required.push(dev_pubkey_json.as_path());
            required.push(bundle_crypto_pins.as_path());
            required.push(bundle_parse_pins.as_path());
        }
        ResolvedBundleAuth::KeylessOutOfBandPins {
            crypto_pins,
            parse_pins,
        } => {
            required.push(crypto_pins.as_path());
            required.push(parse_pins.as_path());
        }
    }
    if let BundleReplayKernelMode::DualKernelConRon { con_ron_bin } = kernel_mode {
        required.push(con_ron_bin.as_path());
    }
    for req in required {
        if !req.exists() {
            return Err(format!(
                "[FAIL] Missing required consumer bundle file: {}",
                req.display()
            ));
        }
    }
    Ok(())
}

fn print_banner(ctx: &BundleRunCtx<'_>) {
    let kernel_desc = match ctx.kernel_mode {
        BundleReplayKernelMode::SingleKernelNoStd => {
            "#![no_std] NLD1 CIC replay (independent_kernel_verified=false)"
        }
        BundleReplayKernelMode::DualKernelConRon { con_ron_bin: _ } => {
            "#![no_std] NLD1 CIC replay + pinned con-ron dual-kernel backstop (independent_kernel_verified=true)"
        }
    };
    println!("=== Noble Consumer 60-Second Turnkey Verification ===");
    println!("Bundle: {}", ctx.paths.bundle_dir.display());
    match (ctx.mode, ctx.auth) {
        (
            ReplayCheckMode::LiveReplay,
            ResolvedBundleAuth::LmsPubkey {
                pubkey_json: _,
                bundle_crypto_pins: _,
                bundle_parse_pins: _,
            },
        ) => {
            println!(
                "Mode:   live replay (mandatory {kernel_desc} + prod LMS pubkey; admitted=false without --require-admitted & consumer code bindings)"
            );
        }
        (ReplayCheckMode::LiveReplay, _) => {
            println!(
                "Mode:   live replay (DEFAULT: mandatory {kernel_desc} + bundle BLAKE3 pins; admitted=false without --require-admitted & consumer code bindings)"
            );
        }
        (
            ReplayCheckMode::LiveAdmitted,
            ResolvedBundleAuth::KeylessOutOfBandPins {
                crypto_pins: _,
                parse_pins: _,
            },
        ) => {
            println!(
                "Mode:   live admitted (--require-admitted --keyless-pins: mandatory {kernel_desc} + \
                 keyless out-of-band BLAKE3 pins + DeltaCodeBinding; admitted=true & spec_verified=true)"
            );
        }
        (ReplayCheckMode::LiveAdmitted, _) => {
            println!(
                "Mode:   live admitted (--require-admitted: mandatory {kernel_desc} + \
                 prod LMS pubkey + consumer admission policies; admitted=true & spec_verified=true)"
            );
        }
        (ReplayCheckMode::UnreplayedAuthOnly, _) => {
            println!(
                "Mode:   authenticated_unreplayed (EXPLICIT --allow-unreplayed-auth-only; admitted=false)"
            );
        }
    }
}

fn run_primary_npkg_check(
    ctx: &BundleRunCtx<'_>,
    npkg_path: &Path,
    auth_args: &[String],
    policy_path: Option<&Path>,
    label: &str,
    expected_symbols: u64,
) -> Result<ParsedWitnessVerdict, String> {
    let args = match ctx.mode {
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
            let base = ctx
                .base_ndjson
                .ok_or_else(|| "[FAIL] Missing base checkpoint in live replay mode".to_string())?;
            let mut a = vec![
                "verify-npkg".to_string(),
                "--release".to_string(),
                "--npkg".to_string(),
                path_arg(npkg_path),
            ];
            a.extend(auth_args.iter().cloned());
            a.push("--base-ndjson".to_string());
            a.push(path_arg(base));
            push_opt_base_pin(&mut a, ctx.base_closure_pin);
            push_kernel_mode_args(&mut a, ctx.kernel_mode);
            if let Some(pol) = policy_path {
                a.push("--admission-policy-json".to_string());
                a.push(path_arg(pol));
            }
            a
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            let pk = ctx.auth.tamper_pubkey_json().ok_or_else(|| {
                "[FAIL] Unreplayed auth-only mode requires an LMS pubkey".to_string()
            })?;
            vec![
                "verify-npkg".to_string(),
                "--allow-unreplayed-auth-only".to_string(),
                "--npkg".to_string(),
                path_arg(npkg_path),
                "--pubkey-json".to_string(),
                path_arg(pk),
            ]
        }
    };
    let out = run_capture(&ctx.paths.witness_bin, &args, "noble-witness-check")?;
    parse_and_validate_witness_verdict(
        &out,
        label,
        ctx.mode,
        ctx.auth.primary_auth_kind(),
        ctx.kernel_mode,
        expected_symbols,
    )
}

fn run_secondary_keyless_check(
    ctx: &BundleRunCtx<'_>,
    npkg_path: &Path,
    pins_path: &Path,
    label: &str,
    expected_symbols: u64,
    pass_line: &str,
) -> Result<(), String> {
    let keyless_mode = match ctx.mode {
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => ReplayCheckMode::LiveReplay,
        ReplayCheckMode::UnreplayedAuthOnly => ReplayCheckMode::UnreplayedAuthOnly,
    };
    let mut args = vec!["verify-npkg".to_string()];
    match keyless_mode {
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted => {
            let base = ctx
                .base_ndjson
                .ok_or_else(|| "[FAIL] Missing base checkpoint in live replay mode".to_string())?;
            args.push("--release".to_string());
            args.push("--npkg".to_string());
            args.push(path_arg(npkg_path));
            args.push("--pinned-spec-manifest".to_string());
            args.push(path_arg(pins_path));
            args.push("--base-ndjson".to_string());
            args.push(path_arg(base));
            push_opt_base_pin(&mut args, ctx.base_closure_pin);
            push_kernel_mode_args(&mut args, ctx.kernel_mode);
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            args.push("--allow-unreplayed-auth-only".to_string());
            args.push("--npkg".to_string());
            args.push(path_arg(npkg_path));
            args.push("--pinned-spec-manifest".to_string());
            args.push(path_arg(pins_path));
        }
    }
    let out = run_capture(&ctx.paths.witness_bin, &args, "noble-witness-check")?;
    let _ = parse_and_validate_witness_verdict(
        &out,
        label,
        keyless_mode,
        AuthCheckKind::KeylessPinnedSpec,
        ctx.kernel_mode,
        expected_symbols,
    )?;
    println!("{pass_line}");
    Ok(())
}

fn print_npkg_gate_result(
    mode: ReplayCheckMode,
    auth: &ResolvedBundleAuth,
    name: &str,
    symbols: u64,
    verdict: &ParsedWitnessVerdict,
) {
    match mode {
        ReplayCheckMode::LiveReplay => {
            println!(
                "[PASS] {name} live NLD1 replay: {symbols}/{symbols} symbols replayed, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={} (status=replayed_unbound_unadmitted: not bound to the bytes, admitted=false)",
                verdict.exec_text_len, verdict.uncovered_text_bytes, verdict.exec_text_len
            );
        }
        ReplayCheckMode::LiveAdmitted => {
            let auth_desc = match auth {
                ResolvedBundleAuth::KeylessOutOfBandPins {
                    crypto_pins: _,
                    parse_pins: _,
                } => "keyless out-of-band BLAKE3 pins + DeltaCodeBinding",
                _ => "LMS pubkey + DeltaCodeBinding",
            };
            println!(
                "[PASS] {name} live NLD1 admission ({auth_desc}): {symbols}/{symbols} symbols admitted & spec_verified, .text={} B, uncovered_text_bytes={}",
                verdict.exec_text_len, verdict.uncovered_text_bytes
            );
        }
        ReplayCheckMode::UnreplayedAuthOnly => {
            println!(
                "[PASS] {name} LMS authentication: status=authenticated_unreplayed, admitted=false, bytes {symbols}/{symbols} authenticated, .text={} B, uncovered_text_bytes={} (outside every symbol span), unverified_text_bytes={}",
                verdict.exec_text_len, verdict.uncovered_text_bytes, verdict.exec_text_len
            );
        }
    }
    println!("       npkg_blake3={}", verdict.npkg_blake3);
}

fn run_gate_fat_isa(paths: &BundlePaths) -> Result<(String, String), String> {
    println!();
    println!("[3/6] Verifying 4-ISA Multi-ISA Fat lib/libnoble_crypto_fat.npkg via bin/noble-pack inspect-isa...");
    let fat_host_out = run_capture(
        &paths.pack_bin,
        &[
            "inspect-isa".to_string(),
            path_arg(&paths.fat_npkg),
            "--detect-host".to_string(),
        ],
        "noble-pack inspect-isa",
    )?;
    if !fat_host_out.status.success() {
        return Err(format!(
            "[FAIL] noble-pack inspect-isa --detect-host failed:\n{}",
            combined_output_text(&fat_host_out)
        ));
    }
    let fat_host_raw = String::from_utf8_lossy(&fat_host_out.stdout);
    let fat_host_json: Value = parse_json_strict_str(&fat_host_raw, "inspect-isa --detect-host")
        .map_err(|e| format!("{e}\n{fat_host_raw}"))?;
    if fat_host_json
        .get("is_fat_multi_isa")
        .and_then(Value::as_bool)
        != Some(true)
    {
        return Err(format!(
            "[FAIL] Expected is_fat_multi_isa=true in libnoble_crypto_fat.npkg:\n{fat_host_raw}"
        ));
    }
    let host_selected_isa = fat_host_json
        .get("selected_isa_profile")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] Missing selected_isa_profile:\n{fat_host_raw}"))?
        .to_string();
    let fat_spec_id = fat_host_json
        .get("spec_id")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("[FAIL] Missing spec_id in fat inspect-isa:\n{fat_host_raw}"))?
        .to_string();
    for isa_prof in EXPECTED_FAT_PROFILES {
        verify_fat_isa_profile(paths, isa_prof)?;
    }
    println!("[PASS] libnoble_crypto_fat.npkg integrity: 4 ISA slices (declared AUTHENTICATED_BYTES; aarch64-neon 448 B BLAKE3 pinned; no proof verdict)");
    println!("       host_selected_isa={host_selected_isa}, shared spec_id={fat_spec_id}");
    println!("       aarch64-neon exec_blake3={EXPECTED_AARCH64_BLAKE3}");
    Ok((host_selected_isa, fat_spec_id))
}

fn verify_fat_isa_profile(paths: &BundlePaths, isa_prof: &str) -> Result<(), String> {
    let isa_out = run_capture(
        &paths.pack_bin,
        &[
            "inspect-isa".to_string(),
            path_arg(&paths.fat_npkg),
            "--host-isa".to_string(),
            isa_prof.to_string(),
        ],
        "noble-pack inspect-isa",
    )?;
    if !isa_out.status.success() {
        return Err(format!(
            "[FAIL] inspect-isa --host-isa {isa_prof} failed:\n{}",
            combined_output_text(&isa_out)
        ));
    }
    let isa_raw = String::from_utf8_lossy(&isa_out.stdout);
    let isa_json: Value = parse_json_strict_str(&isa_raw, &format!("inspect-isa {isa_prof}"))
        .map_err(|e| format!("{e}\n{isa_raw}"))?;
    if isa_json.get("selected_isa_profile").and_then(Value::as_str) != Some(isa_prof) {
        return Err(format!(
            "[FAIL] inspect-isa --host-isa {isa_prof} did not select {isa_prof}:\n{isa_raw}"
        ));
    }
    if isa_prof != "aarch64-neon" {
        return Ok(());
    }
    let selected = isa_json
        .get("selected_slice")
        .ok_or_else(|| format!("[FAIL] Missing selected_slice for aarch64-neon:\n{isa_raw}"))?;
    let tier_ok = selected
        .get("declared_verification_tier")
        .and_then(Value::as_str)
        == Some("AUTHENTICATED_BYTES");
    let b3_ok =
        selected.get("exec_blake3").and_then(Value::as_str) == Some(EXPECTED_AARCH64_BLAKE3);
    let sz_ok =
        selected.get("size_bytes").and_then(Value::as_u64) == Some(EXPECTED_AARCH64_SIZE_BYTES);
    if !tier_ok || !b3_ok || !sz_ok {
        return Err(format!(
            "[FAIL] aarch64-neon slice in libnoble_crypto_fat.npkg failed AUTHENTICATED_BYTES / 448 B / BLAKE3 pin check:\n{isa_raw}"
        ));
    }
    Ok(())
}

fn run_gate_compile_demo(
    paths: &BundlePaths,
    work_dir: &Path,
    explicit_cc: Option<&Path>,
) -> Result<PathBuf, String> {
    let cc_bin = discover_cc_bin(explicit_cc)?;
    println!();
    println!(
        "[4/6] Compiling examples/ff-consumer-demo/demo.c with {} (zero -ldl, zero Nix/Rust/Lean)...",
        cc_bin.display()
    );
    let demo_bin = work_dir.join("demo");
    let cc_args = vec![
        "-std=c99".to_string(),
        "-O2".to_string(),
        "-Wall".to_string(),
        "-Wextra".to_string(),
        "-Werror".to_string(),
        format!("-I{}", paths.include_dir.display()),
        path_arg(&paths.demo_src),
        "-o".to_string(),
        path_arg(&demo_bin),
    ];
    let cc_out = run_capture(&cc_bin, &cc_args, "C99 compiler")?;
    if !cc_out.status.success() {
        return Err(format!(
            "[FAIL] C99 compilation of demo.c failed ({}):\n{}",
            cc_out.status,
            combined_output_text(&cc_out)
        ));
    }
    println!("[PASS] Compiled {} cleanly", demo_bin.display());
    Ok(demo_bin)
}

fn run_gate_demo_check(
    paths: &BundlePaths,
    demo_bin: &Path,
    run_unadmitted_demo: bool,
) -> Result<(), String> {
    println!();
    let mut demo_args = Vec::new();
    if run_unadmitted_demo {
        println!("[5/6] --run-unadmitted-demo: executing UNADMITTED kernels from all 3 shipped .npkg bundles");
        println!("      (integrity checked and replayed, but admitted=false: the proofs are not bound to these bytes)...");
        demo_args.push("--run-unadmitted".to_string());
    } else {
        println!("[5/6] Checking all 3 shipped .npkg bundles with the C loader (nothing is executed: admitted=false)...");
    }
    demo_args.push(path_arg(&paths.crypto_npkg));
    demo_args.push(path_arg(&paths.parse_npkg));
    demo_args.push(path_arg(&paths.fat_npkg));
    let demo_status = Command::new(demo_bin)
        .args(&demo_args)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("[FAIL] Failed running {}: {e}", demo_bin.display()))?;
    if !demo_status.success() {
        return Err(format!(
            "[FAIL] Consumer demo failed with status {demo_status}"
        ));
    }
    if !run_unadmitted_demo {
        println!("[INFO] Kernels not executed. Pass --run-unadmitted-demo to run them as unadmitted code.");
    }
    Ok(())
}

fn copy_and_flip_bit(src: &Path, dst: &Path, offset: u64) -> Result<(), String> {
    fs::copy(src, dst).map_err(|e| {
        format!(
            "[FAIL] Failed copying {} to {}: {e}",
            src.display(),
            dst.display()
        )
    })?;
    flip_bit_at(dst, offset)
}

struct NpkgTamperTarget<'a> {
    src_npkg: &'a Path,
    tampered_path: &'a Path,
    pins_path: &'a Path,
    exec_off: u64,
    short_name: &'a str,
    pkg_name: &'a str,
    demo_extra_flag: Option<&'a str>,
}

fn check_demo_rejects_tampered(
    demo_bin: &Path,
    target: &NpkgTamperTarget<'_>,
) -> Result<(), String> {
    let mut check_args = Vec::new();
    let mut run_args = vec!["--run-unadmitted".to_string()];
    if let Some(flag) = target.demo_extra_flag {
        check_args.push(flag.to_string());
        run_args.push(flag.to_string());
    }
    check_args.push(path_arg(target.tampered_path));
    run_args.push(path_arg(target.tampered_path));
    let demo_check = run_capture(demo_bin, &check_args, "demo (tamper check)")?;
    let demo_run = run_capture(demo_bin, &run_args, "demo (tamper unadmitted)")?;
    if demo_check.status.success() || demo_run.status.success() {
        return Err(format!(
            "[FAIL] SECURITY FAILURE: the C loader accepted a 1-bit tampered {}!",
            target.pkg_name
        ));
    }
    println!(
        "[PASS] noble_npkg_check_integrity() and noble_npkg_open_unadmitted() rejected 1-bit tampered {} BEFORE any RX mapping",
        target.pkg_name
    );
    Ok(())
}

fn run_gate_6ab_npkg_tamper(
    ctx: &BundleRunCtx<'_>,
    demo_bin: &Path,
    target: &NpkgTamperTarget<'_>,
) -> Result<(), String> {
    copy_and_flip_bit(target.src_npkg, target.tampered_path, target.exec_off)?;
    if let Some(pk) = ctx.auth.tamper_pubkey_json() {
        let lms_out = run_capture(
            &ctx.paths.witness_bin,
            &[
                "verify-npkg".to_string(),
                "--npkg".to_string(),
                path_arg(target.tampered_path),
                "--pubkey-json".to_string(),
                path_arg(pk),
            ],
            "noble-witness-check (LMS tamper)",
        )?;
        if lms_out.status.success() {
            return Err(format!(
                "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered {}!",
                target.pkg_name
            ));
        }
        let err = extract_error_code(&combined_output_text(&lms_out));
        println!(
            "[PASS] {} LMS verify-npkg rejected 1-bit tamper at offset {} ({err})",
            target.short_name, target.exec_off
        );
    }
    let keyless_out = run_capture(
        &ctx.paths.witness_bin,
        &[
            "verify-npkg".to_string(),
            "--npkg".to_string(),
            path_arg(target.tampered_path),
            "--pinned-spec-manifest".to_string(),
            path_arg(target.pins_path),
        ],
        "noble-witness-check (keyless tamper)",
    )?;
    if keyless_out.status.success() {
        return Err(format!(
            "[FAIL] SECURITY FAILURE: {} --pinned-spec-manifest admitted a 1-bit tampered {}!",
            target.short_name, target.pkg_name
        ));
    }
    let keyless_err = extract_error_code(&combined_output_text(&keyless_out));
    println!(
        "[PASS] {} keyless --pinned-spec-manifest rejected 1-bit tamper ({keyless_err})",
        target.short_name
    );
    check_demo_rejects_tampered(demo_bin, target)
}

fn run_gate_6c_fat_tamper(
    paths: &BundlePaths,
    demo_bin: &Path,
    work_dir: &Path,
) -> Result<(), String> {
    let tampered_fat = work_dir.join("libnoble_crypto_fat_tampered.npkg");
    copy_and_flip_bit(&paths.fat_npkg, &tampered_fat, FAT_EXEC_TAMPER_OFFSET)?;
    let fat_insp = run_capture(
        &paths.pack_bin,
        &[
            "inspect-isa".to_string(),
            path_arg(&tampered_fat),
            "--detect-host".to_string(),
        ],
        "noble-pack inspect-isa (fat tamper)",
    )?;
    let demo_check = run_capture(
        demo_bin,
        &["--fat-only".to_string(), path_arg(&tampered_fat)],
        "demo (fat tamper)",
    )?;
    let demo_run = run_capture(
        demo_bin,
        &[
            "--run-unadmitted".to_string(),
            "--fat-only".to_string(),
            path_arg(&tampered_fat),
        ],
        "demo (fat tamper unadmitted)",
    )?;
    if fat_insp.status.success() || demo_check.status.success() || demo_run.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: 1-bit tampered libnoble_crypto_fat.npkg was accepted!"
                .to_string(),
        );
    }
    println!("[PASS] libnoble_crypto_fat.npkg 1-bit tamper rejected fail-closed by noble-pack inspect-isa, noble_npkg_check_integrity() AND noble_npkg_open_unadmitted()");
    Ok(())
}

fn run_gate_6de_release_refusals(
    ctx: &BundleRunCtx<'_>,
    crypto_auth_args: &[String],
) -> Result<(), String> {
    // 6d. Default unreplayed refusal (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT).
    // Uses `crypto_auth_args` (never the dev key) and asserts the exact error code so a dev-key
    // rejection can never masquerade as an unreplayed refusal.
    let mut unreplayed_args = vec![
        "verify-npkg".to_string(),
        "--release".to_string(),
        "--npkg".to_string(),
        path_arg(&ctx.paths.crypto_npkg),
    ];
    unreplayed_args.extend(crypto_auth_args.iter().cloned());
    let unreplayed_refuse = run_capture(
        &ctx.paths.witness_bin,
        &unreplayed_args,
        "noble-witness-check (unreplayed refuse)",
    )?;
    let unreplayed_text = combined_output_text(&unreplayed_refuse);
    if unreplayed_refuse.status.success()
        || !unreplayed_text.contains("E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT")
    {
        return Err(format!(
            "[FAIL] SECURITY FAILURE: --release without base-ndjson/proof replay was not rejected with E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT!\n{unreplayed_text}"
        ));
    }
    println!("[PASS] --release without proof replay rejected fail-closed (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT)");

    // 6e. Dev CI LMS key refusal in release profile (E_RELEASE_DEV_KEY_FORBIDDEN)
    if ctx.paths.dev_pubkey_json.exists() {
        if let Some(base) = ctx.base_ndjson {
            let devkey_refuse = run_capture(
                &ctx.paths.witness_bin,
                &[
                    "verify-npkg".to_string(),
                    "--release".to_string(),
                    "--npkg".to_string(),
                    path_arg(&ctx.paths.crypto_npkg),
                    "--pubkey-json".to_string(),
                    path_arg(&ctx.paths.dev_pubkey_json),
                    "--base-ndjson".to_string(),
                    path_arg(base),
                ],
                "noble-witness-check (dev-key refuse)",
            )?;
            let devkey_text = combined_output_text(&devkey_refuse);
            if devkey_refuse.status.success()
                || !devkey_text.contains("E_RELEASE_DEV_KEY_FORBIDDEN")
            {
                return Err(format!(
                    "[FAIL] SECURITY FAILURE: --release did not reject DEV_CI_LMS_PUBKEY_BLAKE3 with E_RELEASE_DEV_KEY_FORBIDDEN!\n{devkey_text}"
                ));
            }
            println!("[PASS] --release rejected dev CI LMS key fail-closed (E_RELEASE_DEV_KEY_FORBIDDEN)");
        }
    }
    Ok(())
}

fn run_gate_6f_proof_table_tamper(
    ctx: &BundleRunCtx<'_>,
    work_dir: &Path,
    base: &Path,
    crypto_auth_args: &[String],
) -> Result<(), String> {
    let tampered_proof = work_dir.join("libnoble_crypto_proof_tampered.npkg");
    let file_len = fs::metadata(&ctx.paths.crypto_npkg)
        .map_err(|e| {
            format!(
                "[FAIL] Failed stat {}: {e}",
                ctx.paths.crypto_npkg.display()
            )
        })?
        .len();
    let last_off = file_len
        .checked_sub(1)
        .ok_or_else(|| "[FAIL] libnoble_crypto.npkg is empty".to_string())?;
    copy_and_flip_bit(&ctx.paths.crypto_npkg, &tampered_proof, last_off)?;

    let mut proof_args = vec![
        "verify-npkg".to_string(),
        "--release".to_string(),
        "--npkg".to_string(),
        path_arg(&tampered_proof),
    ];
    proof_args.extend(crypto_auth_args.iter().cloned());
    proof_args.push("--base-ndjson".to_string());
    proof_args.push(path_arg(base));
    push_kernel_mode_args(&mut proof_args, ctx.kernel_mode);
    if let Some(pol) = ctx.crypto_policy {
        proof_args.push("--admission-policy-json".to_string());
        proof_args.push(path_arg(pol));
    }
    let proof_tamper = run_capture(
        &ctx.paths.witness_bin,
        &proof_args,
        "noble-witness-check (proof_table tamper)",
    )?;
    if proof_tamper.status.success() {
        return Err(
            "[FAIL] SECURITY FAILURE: 1-bit tampered embedded proof_table/.nld1 was admitted!"
                .to_string(),
        );
    }
    println!("[PASS] 1-bit tampered embedded proof_table/.nld1 rejected fail-closed");
    Ok(())
}

fn run_gate_6g_base_closure_pin_mismatch(
    ctx: &BundleRunCtx<'_>,
    base: &Path,
    pin: &str,
    crypto_auth_args: &[String],
) -> Result<(), String> {
    let zero_pin = "0000000000000000000000000000000000000000000000000000000000000000";
    let bad_pin = if pin == zero_pin {
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
    } else {
        zero_pin
    };
    let mut pin_args = vec![
        "verify-npkg".to_string(),
        "--release".to_string(),
        "--npkg".to_string(),
        path_arg(&ctx.paths.crypto_npkg),
    ];
    pin_args.extend(crypto_auth_args.iter().cloned());
    pin_args.push("--base-ndjson".to_string());
    pin_args.push(path_arg(base));
    pin_args.push("--base-closure-blake3".to_string());
    pin_args.push(bad_pin.to_string());
    push_kernel_mode_args(&mut pin_args, ctx.kernel_mode);
    if let Some(pol) = ctx.crypto_policy {
        pin_args.push("--admission-policy-json".to_string());
        pin_args.push(path_arg(pol));
    }
    let base_pin_refuse = run_capture(
        &ctx.paths.witness_bin,
        &pin_args,
        "noble-witness-check (base closure mismatch)",
    )?;
    let base_pin_text = combined_output_text(&base_pin_refuse);
    if base_pin_refuse.status.success()
        || !base_pin_text.contains("E_NPKG_V3_BASE_CLOSURE_MISMATCH")
    {
        return Err(format!(
            "[FAIL] SECURITY FAILURE: mismatched --base-closure-blake3 was not rejected with E_NPKG_V3_BASE_CLOSURE_MISMATCH!\n{base_pin_text}"
        ));
    }
    println!("[PASS] mismatched --base-closure-blake3 rejected fail-closed (E_NPKG_V3_BASE_CLOSURE_MISMATCH)");
    Ok(())
}

fn run_gates_1_and_2(
    ctx: &BundleRunCtx<'_>,
    crypto_auth_args: &[String],
    parse_auth_args: &[String],
) -> Result<(ParsedWitnessVerdict, ParsedWitnessVerdict), String> {
    println!();
    println!("[1/6] Verifying lib/libnoble_crypto.npkg (14 symbols) via bin/noble-witness-check verify-npkg...");
    let crypto_verdict = run_primary_npkg_check(
        ctx,
        &ctx.paths.crypto_npkg,
        crypto_auth_args,
        ctx.crypto_policy,
        "libnoble_crypto.npkg",
        EXPECTED_CRYPTO_SYMBOLS,
    )?;
    print_npkg_gate_result(
        ctx.mode,
        ctx.auth,
        "libnoble_crypto.npkg",
        EXPECTED_CRYPTO_SYMBOLS,
        &crypto_verdict,
    );
    println!("       abi_id={}", crypto_verdict.abi_id);
    if ctx.auth.run_secondary_bundle_keyless_check() {
        run_secondary_keyless_check(
            ctx,
            &ctx.paths.crypto_npkg,
            ctx.auth.crypto_pins_path(),
            "libnoble_crypto.npkg keyless",
            EXPECTED_CRYPTO_SYMBOLS,
            "[PASS] libnoble_crypto.npkg keyless BLAKE3 pin check (--pinned-spec-manifest): 14/14 symbols pinned",
        )?;
    }
    println!();
    println!("[2/6] Verifying lib/libnoble_parse.npkg (3 zero-CVE parsers) via bin/noble-witness-check verify-npkg...");
    let parse_verdict = run_primary_npkg_check(
        ctx,
        &ctx.paths.parse_npkg,
        parse_auth_args,
        ctx.parse_policy,
        "libnoble_parse.npkg",
        EXPECTED_PARSE_SYMBOLS,
    )?;
    print_npkg_gate_result(
        ctx.mode,
        ctx.auth,
        "libnoble_parse.npkg",
        EXPECTED_PARSE_SYMBOLS,
        &parse_verdict,
    );
    if ctx.auth.run_secondary_bundle_keyless_check() {
        run_secondary_keyless_check(
            ctx,
            &ctx.paths.parse_npkg,
            ctx.auth.parse_pins_path(),
            "libnoble_parse.npkg keyless",
            EXPECTED_PARSE_SYMBOLS,
            "[PASS] libnoble_parse.npkg keyless BLAKE3 pin check (pins/parse-spec-pins.json): 3/3 symbols pinned",
        )?;
    }
    Ok((crypto_verdict, parse_verdict))
}

fn run_gate_6_tamper_suite(
    ctx: &BundleRunCtx<'_>,
    demo_bin: &Path,
    work_dir: &Path,
    crypto_auth_args: &[String],
    crypto_exec_off: u64,
    parse_exec_off: u64,
) -> Result<(), String> {
    println!();
    println!("[6/6] Running live 1-bit executable-code tamper tests (all must fail closed)...");
    let tampered_crypto = work_dir.join("libnoble_crypto_tampered.npkg");
    run_gate_6ab_npkg_tamper(
        ctx,
        demo_bin,
        &NpkgTamperTarget {
            src_npkg: &ctx.paths.crypto_npkg,
            tampered_path: &tampered_crypto,
            pins_path: ctx.auth.crypto_pins_path(),
            exec_off: crypto_exec_off,
            short_name: "crypto",
            pkg_name: "libnoble_crypto.npkg",
            demo_extra_flag: None,
        },
    )?;
    let tampered_parse = work_dir.join("libnoble_parse_tampered.npkg");
    run_gate_6ab_npkg_tamper(
        ctx,
        demo_bin,
        &NpkgTamperTarget {
            src_npkg: &ctx.paths.parse_npkg,
            tampered_path: &tampered_parse,
            pins_path: ctx.auth.parse_pins_path(),
            exec_off: parse_exec_off,
            short_name: "parse",
            pkg_name: "libnoble_parse.npkg",
            demo_extra_flag: Some("--parse-only"),
        },
    )?;
    run_gate_6c_fat_tamper(ctx.paths, demo_bin, work_dir)?;
    run_gate_6de_release_refusals(ctx, crypto_auth_args)?;
    if matches!(
        ctx.mode,
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted
    ) {
        let base = ctx
            .base_ndjson
            .ok_or_else(|| "[FAIL] Missing base checkpoint in live replay mode".to_string())?;
        run_gate_6f_proof_table_tamper(ctx, work_dir, base, crypto_auth_args)?;
        if let Some(pin) = ctx.base_closure_pin {
            run_gate_6g_base_closure_pin_mismatch(ctx, base, pin, crypto_auth_args)?;
        }
    }
    Ok(())
}

fn discover_base_ndjson(explicit: Option<&Path>, proofs_dir: &Path) -> Option<PathBuf> {
    if let Some(custom) = explicit {
        return Some(custom.to_path_buf());
    }
    let ndjson = proofs_dir.join("base-checkpoint.ndjson");
    if ndjson.exists() {
        return Some(ndjson);
    }
    let nld1 = proofs_dir.join("base-checkpoint.nld1");
    if nld1.exists() {
        return Some(nld1);
    }
    None
}

fn build_verify_bundle_summary(
    ctx: &BundleRunCtx<'_>,
    opts: &VerifyBundleOptions,
    crypto_verdict: ParsedWitnessVerdict,
    parse_verdict: ParsedWitnessVerdict,
    fat_info: (String, String),
    elapsed_secs: u64,
) -> VerifyBundleSummary {
    let is_live_mode = matches!(
        ctx.mode,
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted
    );
    let admitted = ctx.mode == ReplayCheckMode::LiveAdmitted;
    VerifyBundleSummary {
        bundle_dir: path_arg(&ctx.paths.bundle_dir),
        mode: match ctx.mode {
            ReplayCheckMode::LiveReplay => "live_replay",
            ReplayCheckMode::LiveAdmitted => "live_admitted",
            ReplayCheckMode::UnreplayedAuthOnly => "authenticated_unreplayed",
        },
        auth_mode: ctx.auth.summary_auth_mode(),
        admitted,
        spec_verified: admitted,
        bytearray_ref_verified_symbols: 0,
        independent_kernel_verified: is_live_mode
            && expected_ikv_for_kernel_mode(&opts.replay_kernel_mode),
        run_unadmitted_demo: opts.run_unadmitted_demo,
        crypto_npkg_blake3: crypto_verdict.npkg_blake3,
        crypto_abi_id: crypto_verdict.abi_id,
        crypto_exec_text_len: crypto_verdict.exec_text_len,
        crypto_uncovered_text_bytes: crypto_verdict.uncovered_text_bytes,
        parse_npkg_blake3: parse_verdict.npkg_blake3,
        parse_exec_text_len: parse_verdict.exec_text_len,
        parse_uncovered_text_bytes: parse_verdict.uncovered_text_bytes,
        fat_host_selected_isa: fat_info.0,
        fat_spec_id: fat_info.1,
        elapsed_secs,
        gates_passed: 6,
    }
}

fn reject_symlink_in_path(path: &Path, label: &str) -> Result<(), String> {
    if path.as_os_str().is_empty() || path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(format!(
            "[FAIL] E_BUNDLE_INVALID_PATH: unsafe {label} path `{}`",
            path.display()
        ));
    }
    let mut prefix = PathBuf::new();
    for component in path.components() {
        prefix.push(component);
        let meta = fs::symlink_metadata(&prefix).map_err(|e| {
            format!(
                "[FAIL] E_BUNDLE_IO: failed stat {label} component `{}`: {e}",
                prefix.display()
            )
        })?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "[FAIL] E_BUNDLE_SYMLINK_FORBIDDEN: symlink `{}` in {label} path is forbidden",
                prefix.display()
            ));
        }
    }
    Ok(())
}

fn read_regular_file_bounded(path: &Path, max_bytes: u64, label: &str) -> Result<Vec<u8>, String> {
    reject_symlink_in_path(path, label)?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }
    let file = opts.open(path).map_err(|e| {
        if e.raw_os_error() == Some(40) || e.raw_os_error() == Some(62) {
            format!(
                "[FAIL] E_BUNDLE_SYMLINK_FORBIDDEN: symlink refused opening {label} `{}`: {e}",
                path.display()
            )
        } else {
            format!("[FAIL] Failed opening {label} `{}`: {e}", path.display())
        }
    })?;
    let meta = file
        .metadata()
        .map_err(|e| format!("[FAIL] Failed fstat {label} `{}`: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "[FAIL] E_BUNDLE_IO: {label} `{}` is not a regular file",
            path.display()
        ));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "[FAIL] E_BUNDLE_FILE_TOO_LARGE: {label} `{}` exceeds max allowed size ({} > {max_bytes})",
            path.display(),
            meta.len()
        ));
    }
    let mut out = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut out)
        .map_err(|e| format!("[FAIL] Failed reading {label} `{}`: {e}", path.display()))?;
    if (out.len() as u64) > max_bytes {
        return Err(format!(
            "[FAIL] E_BUNDLE_FILE_TOO_LARGE: {label} `{}` grew past max allowed size ({max_bytes})",
            path.display()
        ));
    }
    Ok(out)
}

fn reject_duplicate_json_keys(input: &str, label: &str) -> Result<(), String> {
    struct Scanner<'a> {
        bytes: &'a [u8],
        pos: usize,
        label: &'a str,
    }

    impl<'a> Scanner<'a> {
        fn invalid(&self, msg: impl Into<String>) -> String {
            format!(
                "[FAIL] E_BUNDLE_INVALID_JSON: {}: {}",
                self.label,
                msg.into()
            )
        }

        fn dup(&self, key: &str) -> String {
            format!(
                "[FAIL] E_BUNDLE_DUPLICATE_JSON_KEY: {}: duplicate JSON key `{key}`",
                self.label
            )
        }

        fn advance_while(&mut self, pred: impl Fn(u8) -> bool) {
            while self.bytes.get(self.pos).copied().is_some_and(&pred) {
                self.pos += 1;
            }
        }

        fn skip_ws(&mut self) {
            self.advance_while(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'));
        }

        fn consume_if(&mut self, expected: u8) -> bool {
            if self.bytes.get(self.pos) == Some(&expected) {
                self.pos += 1;
                true
            } else {
                false
            }
        }

        fn expect_byte(&mut self, expected: u8, msg: &str) -> Result<(), String> {
            if self.consume_if(expected) {
                Ok(())
            } else {
                Err(self.invalid(msg))
            }
        }

        fn parse_string(&mut self) -> Result<String, String> {
            self.expect_byte(b'"', "expected JSON string")?;
            let mut out = String::new();
            while let Some(&b) = self.bytes.get(self.pos) {
                self.pos += 1;
                match b {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = *self
                            .bytes
                            .get(self.pos)
                            .ok_or_else(|| self.invalid("unterminated escape"))?;
                        self.pos += 1;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'b' => out.push('\u{0008}'),
                            b'f' => out.push('\u{000C}'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            b'u' => {
                                let end = self.pos.saturating_add(4);
                                let hex_slice = self
                                    .bytes
                                    .get(self.pos..end)
                                    .ok_or_else(|| self.invalid("truncated \\u escape"))?;
                                self.pos = end;
                                if !hex_slice.iter().all(u8::is_ascii_hexdigit) {
                                    return Err(self.invalid("invalid \\u hex escape"));
                                }
                                let hex_str = std::str::from_utf8(hex_slice)
                                    .map_err(|_| self.invalid("non-ASCII \\u escape"))?;
                                let code = u32::from_str_radix(hex_str, 16)
                                    .map_err(|_| self.invalid("invalid \\u hex escape"))?;
                                let ch = char::from_u32(code).ok_or_else(|| {
                                    self.invalid("invalid unicode scalar in \\u escape")
                                })?;
                                out.push(ch);
                            }
                            _ => return Err(self.invalid("unsupported JSON escape")),
                        }
                    }
                    c if c < 0x20 => {
                        return Err(self.invalid("unescaped control character in JSON string"));
                    }
                    first => {
                        if first.is_ascii() {
                            out.push(first as char);
                        } else {
                            let start = self.pos - 1;
                            let mut end = self.pos;
                            while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                                end += 1;
                            }
                            let s = std::str::from_utf8(&self.bytes[start..end])
                                .map_err(|_| self.invalid("invalid UTF-8"))?;
                            out.push_str(s);
                            self.pos = end;
                        }
                    }
                }
            }
            Err(self.invalid("unterminated JSON string"))
        }

        fn scan_delimited_next(&mut self, close: u8, err_msg: &str) -> Result<bool, String> {
            self.skip_ws();
            if self.consume_if(b',') {
                Ok(false)
            } else if self.consume_if(close) {
                Ok(true)
            } else {
                Err(self.invalid(err_msg))
            }
        }

        fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
            let end = self.pos.saturating_add(lit.len());
            if self.bytes.get(self.pos..end) == Some(lit) {
                self.pos = end;
                Ok(())
            } else {
                Err(self.invalid("unexpected JSON literal"))
            }
        }

        fn scan_value(&mut self, depth: usize) -> Result<(), String> {
            if depth > MAX_JSON_SCAN_DEPTH {
                return Err(self.invalid("JSON nesting depth exceeded"));
            }
            self.skip_ws();
            let &b = self
                .bytes
                .get(self.pos)
                .ok_or_else(|| self.invalid("unexpected EOF in JSON"))?;
            match b {
                b'{' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.consume_if(b'}') {
                        return Ok(());
                    }
                    let mut seen = BTreeSet::new();
                    loop {
                        self.skip_ws();
                        let key = self.parse_string()?;
                        if !seen.insert(key.clone()) {
                            return Err(self.dup(&key));
                        }
                        self.skip_ws();
                        self.expect_byte(b':', "expected `:` after JSON key")?;
                        self.scan_value(depth + 1)?;
                        if self.scan_delimited_next(b'}', "expected `,` or `}` in JSON object")? {
                            return Ok(());
                        }
                    }
                }
                b'[' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.consume_if(b']') {
                        return Ok(());
                    }
                    loop {
                        self.scan_value(depth + 1)?;
                        if self.scan_delimited_next(b']', "expected `,` or `]` in JSON array")? {
                            return Ok(());
                        }
                    }
                }
                b'"' => {
                    let _ = self.parse_string()?;
                    Ok(())
                }
                b't' => self.expect_lit(b"true"),
                b'f' => self.expect_lit(b"false"),
                b'n' => self.expect_lit(b"null"),
                b'-' | b'0'..=b'9' => {
                    self.advance_while(|nb| {
                        matches!(nb, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                    });
                    Ok(())
                }
                _ => Err(self.invalid(format!("unexpected JSON token byte 0x{b:02x}"))),
            }
        }
    }

    let mut scanner = Scanner {
        bytes: input.as_bytes(),
        pos: 0,
        label,
    };
    scanner.scan_value(0)?;
    scanner.skip_ws();
    if scanner.pos != scanner.bytes.len() {
        return Err(scanner.invalid("trailing bytes after JSON document"));
    }
    Ok(())
}

pub fn parse_json_strict_str(input: &str, label: &str) -> Result<Value, String> {
    reject_duplicate_json_keys(input, label)?;
    serde_json::from_str(input)
        .map_err(|e| format!("[FAIL] E_BUNDLE_INVALID_JSON: {label}: invalid JSON: {e}"))
}

fn parse_json_strict_bytes(bytes: &[u8], label: &str) -> Result<Value, String> {
    let text = std::str::from_utf8(bytes)
        .map_err(|e| format!("[FAIL] E_BUNDLE_INVALID_JSON: {label}: invalid UTF-8: {e}"))?;
    parse_json_strict_str(text, label)
}

fn validate_bundle_rel_path<'a>(raw: &'a str, label: &str) -> Result<&'a Path, String> {
    if raw.is_empty() {
        return Err(format!("[FAIL] E_BUNDLE_INVALID_PATH: empty {label}"));
    }
    let p = Path::new(raw);
    if p.is_absolute()
        || p.components().any(|c| {
            matches!(
                c,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            )
        })
    {
        return Err(format!(
            "[FAIL] E_BUNDLE_INVALID_PATH: unsafe {label} `{raw}`"
        ));
    }
    Ok(p)
}

fn decode_hex32_str(hex: &str, label: &str) -> Result<[u8; 32], String> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(format!(
            "[FAIL] E_BUNDLE_INVALID_HEX: {label} must be 64 lowercase hex chars"
        ));
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = decode_lower_nibble(bytes[i * 2], label)?;
        let lo = decode_lower_nibble(bytes[i * 2 + 1], label)?;
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

fn decode_lower_nibble(b: u8, label: &str) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => Err(format!(
            "[FAIL] E_BUNDLE_INVALID_HEX: invalid lowercase hex char in {label}"
        )),
    }
}

pub fn parse_policy_level_json(v: &Value, depth: usize) -> Result<OptionBNoStdLevelAst, String> {
    if depth > 64 {
        return Err("[FAIL] E_BUNDLE_POLICY_AST: universe level depth exceeded".to_string());
    }
    if let Some(n) = v.as_u64() {
        if n > MAX_POLICY_UNIVERSE_LEVEL || depth.saturating_add(n as usize) > 64 {
            return Err(format!(
                "[FAIL] E_BUNDLE_POLICY_AST: universe level {n} exceeds max {MAX_POLICY_UNIVERSE_LEVEL}"
            ));
        }
        let mut lvl = OptionBNoStdLevelAst::Zero;
        for _ in 0..n {
            lvl = OptionBNoStdLevelAst::Succ(Box::new(lvl));
        }
        return Ok(lvl);
    }
    if let Some(obj) = v.as_object() {
        if obj.len() != 1 {
            return Err(
                "[FAIL] E_BUNDLE_POLICY_AST: universe level object must have exactly one key"
                    .to_string(),
            );
        }
        if let Some(inner) = obj.get("succ") {
            return Ok(OptionBNoStdLevelAst::Succ(Box::new(
                parse_policy_level_json(inner, depth + 1)?,
            )));
        }
        if let Some(p) = obj.get("param").and_then(Value::as_str) {
            return Ok(OptionBNoStdLevelAst::Param(p.to_string()));
        }
        if let Some(arr) = obj.get("max").and_then(Value::as_array) {
            if arr.len() == 2 {
                return Ok(OptionBNoStdLevelAst::Max(
                    Box::new(parse_policy_level_json(&arr[0], depth + 1)?),
                    Box::new(parse_policy_level_json(&arr[1], depth + 1)?),
                ));
            }
        }
        if let Some(arr) = obj.get("imax").and_then(Value::as_array) {
            if arr.len() == 2 {
                return Ok(OptionBNoStdLevelAst::IMax(
                    Box::new(parse_policy_level_json(&arr[0], depth + 1)?),
                    Box::new(parse_policy_level_json(&arr[1], depth + 1)?),
                ));
            }
        }
    }
    Err("[FAIL] E_BUNDLE_POLICY_AST: invalid universe level JSON".to_string())
}

fn require_exact_ast_keys(
    obj: &serde_json::Map<String, Value>,
    expected: &[&str],
    ctx: &str,
) -> Result<(), String> {
    if obj.len() != expected.len() || !expected.iter().all(|k| obj.contains_key(*k)) {
        return Err(format!(
            "[FAIL] E_BUNDLE_POLICY_AST: ambiguous or unexpected keys in {ctx}; expected exact keys {expected:?}"
        ));
    }
    Ok(())
}

fn parse_policy_binder_json(
    inner: &serde_json::Map<String, Value>,
    label: &str,
    depth: usize,
) -> Result<(Box<OptionBNoStdExprAst>, Box<OptionBNoStdExprAst>), String> {
    if inner.len() != 2 || !inner.contains_key("body") {
        return Err(format!(
            "[FAIL] E_BUNDLE_POLICY_AST: {label} must have exact keys (ty|type, body)"
        ));
    }
    let ty_val = match (inner.get("ty"), inner.get("type")) {
        (Some(v), None) | (None, Some(v)) => v,
        _ => {
            return Err(format!(
                "[FAIL] E_BUNDLE_POLICY_AST: {label} must specify exactly one of `ty` or `type`"
            ));
        }
    };
    let body_val = &inner["body"];
    Ok((
        Box::new(parse_policy_stmt_ast_json(ty_val, depth + 1)?),
        Box::new(parse_policy_stmt_ast_json(body_val, depth + 1)?),
    ))
}

pub fn parse_policy_stmt_ast_json(v: &Value, depth: usize) -> Result<OptionBNoStdExprAst, String> {
    if depth > 64 {
        return Err("[FAIL] E_BUNDLE_POLICY_AST: statement AST depth exceeded".to_string());
    }
    let Some(obj) = v.as_object() else {
        return Err(
            "[FAIL] E_BUNDLE_POLICY_AST: statement AST node must be a JSON object".to_string(),
        );
    };
    if obj.contains_key("const") {
        let Some(c) = obj.get("const").and_then(Value::as_str) else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: const value must be a string".to_string());
        };
        if obj.len() == 1 {
            return Ok(OptionBNoStdExprAst::Const(c.to_string()));
        }
        require_exact_ast_keys(obj, &["const", "levels"], "const statement AST")?;
        let Some(lvls) = obj.get("levels").and_then(Value::as_array) else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: const levels must be an array".to_string());
        };
        let mut parsed = Vec::with_capacity(lvls.len());
        for lv in lvls {
            parsed.push(parse_policy_level_json(lv, depth + 1)?);
        }
        return Ok(OptionBNoStdExprAst::ConstLevels(c.to_string(), parsed));
    }
    if obj.len() != 1 {
        return Err(format!(
            "[FAIL] E_BUNDLE_POLICY_AST: ambiguous statement AST object with {} keys",
            obj.len()
        ));
    }
    if let Some(app_v) = obj.get("app") {
        let Some(app) = app_v.as_object() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: app must be an object".to_string());
        };
        require_exact_ast_keys(app, &["fn", "arg"], "app statement AST")?;
        return Ok(OptionBNoStdExprAst::App(
            Box::new(parse_policy_stmt_ast_json(&app["fn"], depth + 1)?),
            Box::new(parse_policy_stmt_ast_json(&app["arg"], depth + 1)?),
        ));
    }
    if let Some(n_v) = obj.get("bvar") {
        let Some(n) = n_v.as_u64() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: bvar must be an unsigned integer".to_string());
        };
        return Ok(OptionBNoStdExprAst::BVar(n));
    }
    if let Some(n_v) = obj.get("sort") {
        let Some(n) = n_v.as_u64() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: sort must be an unsigned integer".to_string());
        };
        if n > MAX_POLICY_UNIVERSE_LEVEL {
            return Err(format!(
                "[FAIL] E_BUNDLE_POLICY_AST: sort level {n} exceeds max {MAX_POLICY_UNIVERSE_LEVEL}"
            ));
        }
        return Ok(OptionBNoStdExprAst::Sort(n));
    }
    if let Some(s_v) = obj.get("nat") {
        let Some(s) = s_v.as_str() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: nat must be a string".to_string());
        };
        return Ok(OptionBNoStdExprAst::NatVal(s.to_string()));
    }
    if let Some(s_v) = obj.get("str") {
        let Some(s) = s_v.as_str() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: str must be a string".to_string());
        };
        return Ok(OptionBNoStdExprAst::StrVal(s.to_string()));
    }
    if let Some(lam_v) = obj.get("lam") {
        let Some(lam) = lam_v.as_object() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: lam must be an object".to_string());
        };
        let (ty, body) = parse_policy_binder_json(lam, "lam", depth)?;
        return Ok(OptionBNoStdExprAst::Lam { ty, body });
    }
    if let Some(fa_v) = obj.get("forall") {
        let Some(fa) = fa_v.as_object() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: forall must be an object".to_string());
        };
        let (ty, body) = parse_policy_binder_json(fa, "forall", depth)?;
        return Ok(OptionBNoStdExprAst::ForallE { ty, body });
    }
    if let Some(let_v) = obj.get("let") {
        let Some(le) = let_v.as_object() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: let must be an object".to_string());
        };
        require_exact_ast_keys(le, &["ty", "val", "body"], "let statement AST")?;
        return Ok(OptionBNoStdExprAst::LetE {
            ty: Box::new(parse_policy_stmt_ast_json(&le["ty"], depth + 1)?),
            val: Box::new(parse_policy_stmt_ast_json(&le["val"], depth + 1)?),
            body: Box::new(parse_policy_stmt_ast_json(&le["body"], depth + 1)?),
        });
    }
    if let Some(proj_v) = obj.get("proj") {
        let Some(pr) = proj_v.as_object() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: proj must be an object".to_string());
        };
        require_exact_ast_keys(
            pr,
            &["type_name", "idx", "struct_expr"],
            "proj statement AST",
        )?;
        let Some(type_name) = pr["type_name"].as_str() else {
            return Err("[FAIL] E_BUNDLE_POLICY_AST: proj.type_name must be a string".to_string());
        };
        let Some(idx) = pr["idx"].as_u64() else {
            return Err(
                "[FAIL] E_BUNDLE_POLICY_AST: proj.idx must be an unsigned integer".to_string(),
            );
        };
        return Ok(OptionBNoStdExprAst::Proj {
            type_name: type_name.to_string(),
            idx,
            struct_expr: Box::new(parse_policy_stmt_ast_json(&pr["struct_expr"], depth + 1)?),
        });
    }
    Err(format!(
        "[FAIL] E_BUNDLE_POLICY_AST: unsupported statement AST node: {v}"
    ))
}

fn parse_policy_code_layout(raw: &str) -> Result<ByteListLayout, String> {
    match raw {
        "flat_u8" => Ok(ByteListLayout::FlatU8),
        "chunked_list_u8" => Ok(ByteListLayout::ChunkedListU8),
        "blake3_bytearray_ref" => Ok(ByteListLayout::Blake3ByteArrayRef),
        other => Err(format!(
            "[FAIL] E_BUNDLE_POLICY_LAYOUT: unsupported code_layout `{other}`"
        )),
    }
}

/// Compute exact uncovered `.text` bytes outside the interval union of all symbol spans in
/// `NpkgV3StructuralView` (matching `witness_verify_core::compute_uncovered_span_bytes`).
fn compute_uncovered_text_bytes(view: &NpkgV3StructuralView<'_>) -> u64 {
    let len = view.exec_text_len();
    let mut spans: Vec<(u32, u32)> = view
        .symbols()
        .iter()
        .map(|s| (s.exec_offset(), s.size_bytes()))
        .collect();
    spans.sort_unstable();
    let mut covered: u64 = 0;
    let mut hi: u64 = 0;
    for (o_u32, sz_u32) in spans {
        let o = u64::from(o_u32);
        let sz = u64::from(sz_u32);
        let a = o.min(len);
        let e = a.saturating_add(sz).min(len);
        let start = a.max(hi);
        if e > start {
            covered = covered.saturating_add(e - start);
        }
        if e > hi {
            hi = e;
        }
    }
    len.saturating_sub(covered)
}

struct DropInPolicySymbol {
    stmt_ast: OptionBNoStdExprAst,
    code_def: String,
    code_layout: ByteListLayout,
    meaning_closure_blake3: [u8; 32],
    bytearray_ref: Option<DropInByteArrayRefSpec>,
}

struct DropInByteArrayRefSpec {
    nld1_rel_path: String,
    code_def: String,
    target_root: String,
    stmt_ast: OptionBNoStdExprAst,
    meaning_closure_blake3: [u8; 32],
}

fn parse_dropin_policy_symbols(
    policy_val: &Value,
) -> Result<BTreeMap<(String, String), DropInPolicySymbol>, String> {
    if policy_val.get("schema").and_then(Value::as_str) != Some("noble-npkg-v3-admission-policy/v1")
    {
        return Err(
            "[FAIL] E_ADMISSION_POLICY_INVALID: pins/admission-policy.json schema must be noble-npkg-v3-admission-policy/v1"
                .to_string(),
        );
    }
    let syms = policy_val
        .get("symbols")
        .and_then(Value::as_array)
        .filter(|arr| !arr.is_empty())
        .ok_or_else(|| {
            "[FAIL] E_ADMISSION_POLICY_INVALID: pins/admission-policy.json must have non-empty symbols"
                .to_string()
        })?;
    let mut out = BTreeMap::new();
    for entry in syms {
        let isa = entry
            .get("isa_profile")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing isa_profile".to_string()
            })?;
        let sym = entry.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing symbol".to_string()
        })?;
        let code_def = entry
            .get("code_def")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing code_def".to_string()
            })?;
        let layout_str = entry
            .get("code_layout")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing code_layout".to_string()
            })?;
        let mc_hex = entry
            .get("meaning_closure_blake3")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing meaning_closure_blake3"
                    .to_string()
            })?;
        let stmt_val = entry.get("expected_statement").ok_or_else(|| {
            "[FAIL] E_ADMISSION_POLICY_INVALID: symbol missing expected_statement".to_string()
        })?;
        let bytearray_ref = if let Some(br) = entry.get("bytearray_ref").and_then(Value::as_object)
        {
            let rel = br
                .get("nld1_rel_path")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    "[FAIL] E_ADMISSION_POLICY_INVALID: bytearray_ref missing nld1_rel_path"
                        .to_string()
                })?;
            let br_cdef = br.get("code_def").and_then(Value::as_str).ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: bytearray_ref missing code_def".to_string()
            })?;
            let br_root = br
                .get("target_root")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    "[FAIL] E_ADMISSION_POLICY_INVALID: bytearray_ref missing target_root"
                        .to_string()
                })?;
            let br_mc = br
                .get("meaning_closure_blake3")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    "[FAIL] E_ADMISSION_POLICY_INVALID: bytearray_ref missing meaning_closure_blake3"
                        .to_string()
                })?;
            let br_stmt = br.get("expected_statement").ok_or_else(|| {
                "[FAIL] E_ADMISSION_POLICY_INVALID: bytearray_ref missing expected_statement"
                    .to_string()
            })?;
            Some(DropInByteArrayRefSpec {
                nld1_rel_path: rel.to_string(),
                code_def: br_cdef.to_string(),
                target_root: br_root.to_string(),
                stmt_ast: parse_policy_stmt_ast_json(br_stmt, 0)?,
                meaning_closure_blake3: decode_hex32_str(
                    br_mc,
                    "bytearray_ref.meaning_closure_blake3",
                )?,
            })
        } else {
            None
        };
        let key = (isa.to_string(), sym.to_string());
        if out.contains_key(&key) {
            return Err(format!(
                "[FAIL] E_ADMISSION_POLICY_INVALID: duplicate policy entry ({isa}, {sym})"
            ));
        }
        out.insert(
            key,
            DropInPolicySymbol {
                stmt_ast: parse_policy_stmt_ast_json(stmt_val, 0)?,
                code_def: code_def.to_string(),
                code_layout: parse_policy_code_layout(layout_str)?,
                meaning_closure_blake3: decode_hex32_str(mc_hex, "meaning_closure_blake3")?,
                bytearray_ref,
            },
        );
    }
    Ok(out)
}

fn verify_dropin_pinned_spec_manifest(
    paths: &BundlePaths,
    npkg_bytes: &[u8],
    view: &NpkgV3StructuralView<'_>,
) -> Result<Value, String> {
    if !paths.dropin_pinned_spec.is_file() {
        return Err(format!(
            "[FAIL] E_KEYLESS_PINS_REQUIRED: missing {}",
            paths.dropin_pinned_spec.display()
        ));
    }
    let raw = read_regular_file_bounded(
        &paths.dropin_pinned_spec,
        MAX_BUNDLE_FILE_BYTES,
        "pins/pinned-spec-manifest.json",
    )?;
    let val = parse_json_strict_bytes(&raw, "pins/pinned-spec-manifest.json")?;
    if val.get("schema").and_then(Value::as_str) != Some("noble-pinned-spec-manifest/v2") {
        return Err(
            "[FAIL] E_KEYLESS_PINS_INVALID: pins/pinned-spec-manifest.json schema must be noble-pinned-spec-manifest/v2"
                .to_string(),
        );
    }
    let actual_npkg = encode_hex(blake3::hash(npkg_bytes).as_bytes());
    let actual_spec = encode_hex(view.spec_id());
    let actual_contract = encode_hex(view.contract_id());
    let actual_abi = encode_hex(view.abi_id());
    let actual_exec = encode_hex(view.exec_text_blake3());
    let actual_art = encode_hex(view.artifact_blake3());
    let actual_proof_table = encode_hex(view.proof_table_blake3());
    for (field, actual) in [
        ("expected_npkg_blake3", actual_npkg.as_str()),
        ("expected_spec_id", actual_spec.as_str()),
        ("expected_contract_id", actual_contract.as_str()),
        ("expected_abi_id", actual_abi.as_str()),
        ("expected_exec_text_blake3", actual_exec.as_str()),
        ("expected_artifact_blake3", actual_art.as_str()),
        ("expected_proof_table_blake3", actual_proof_table.as_str()),
    ] {
        let pinned = val.get(field).and_then(Value::as_str).ok_or_else(|| {
            format!("[FAIL] E_KEYLESS_PINS_INVALID: missing `{field}` in pinned-spec-manifest.json")
        })?;
        let _ = decode_hex32_str(pinned, field)?;
        if pinned != actual {
            return Err(format!(
                "[FAIL] E_KEYLESS_PIN_MISMATCH: {field} mismatch (expected {pinned}, got {actual})"
            ));
        }
    }
    Ok(val)
}

fn check_dropin_pack_flag_compatibility(opts: &VerifyBundleOptions) -> Result<(), String> {
    if opts.run_unadmitted_demo {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: --run-unadmitted-demo is only for legacy bundles without pins/admission-policy.json"
                .to_string(),
        );
    }
    if opts.auth_mode != BundleAuthMode::DevCiDefault
        || opts.crypto_policy_json.is_some()
        || opts.parse_policy_json.is_some()
        || !matches!(
            opts.replay_kernel_mode,
            BundleReplayKernelMode::SingleKernelNoStd
        )
    {
        return Err(
            "[FAIL] E_VERIFY_BUNDLE_POLICY_CONFLICT: drop-in pack verification cannot silently \
             ignore caller-supplied --pubkey/--crypto-pins/--parse-pins/--crypto-policy/\
             --parse-policy/--require-con-ron flags"
                .to_string(),
        );
    }
    if opts.require_admitted {
        return Err(
            "[FAIL] E_BUNDLE_NOT_ADMITTED: drop-in packs carry Eq c c code-digest bindings only \
             (evidence_tier=CODE_DIGEST_BOUND_ONLY, admitted=false, spec_verified=false) and \
             cannot satisfy --require-admitted"
                .to_string(),
        );
    }
    Ok(())
}

fn run_verify_dropin_pack_bundle(
    paths: &BundlePaths,
    opts: &VerifyBundleOptions,
) -> Result<VerifyBundleSummary, String> {
    check_dropin_pack_flag_compatibility(opts)?;
    let base_closure_pin = opts
        .base_closure_blake3
        .clone()
        .or_else(|| {
            env::var("NOBLE_BASE_CLOSURE_BLAKE3")
                .ok()
                .filter(|v| !v.is_empty())
        })
        .ok_or_else(|| {
            "[FAIL] E_NPKG_V3_BASE_CLOSURE_PIN_REQUIRED: drop-in pack verification refuses \
             unpinned proofs/base-checkpoint.ndjson; pass explicit --base-closure-blake3 <64-hex> \
             (or NOBLE_BASE_CLOSURE_BLAKE3)"
                .to_string()
        })?;
    let _ = decode_hex32_str(&base_closure_pin, "base_closure_blake3")?;

    let started = Instant::now();
    let manifest_raw = read_regular_file_bounded(
        &paths.dropin_manifest,
        MAX_BUNDLE_FILE_BYTES,
        "manifest.json",
    )?;
    let manifest_val = parse_json_strict_bytes(&manifest_raw, "manifest.json")?;
    if manifest_val
        .get("execution_admitted")
        .and_then(Value::as_bool)
        != Some(false)
    {
        return Err(
            "[FAIL] E_DROPIN_MANIFEST_FORGED_ADMISSION: manifest.json must pin execution_admitted=false"
                .to_string(),
        );
    }
    let npkg_rel_str = manifest_val
        .get("npkg_filename")
        .and_then(Value::as_str)
        .or_else(|| {
            manifest_val
                .get("package_name")
                .and_then(Value::as_str)
                .map(|_| "")
        })
        .ok_or_else(|| {
            "[FAIL] E_DROPIN_MANIFEST_INVALID: manifest.json missing npkg_filename/package_name"
                .to_string()
        })?;
    let npkg_rel_owned = if npkg_rel_str.is_empty() {
        let pkg = manifest_val
            .get("package_name")
            .and_then(Value::as_str)
            .ok_or_else(|| "[FAIL] E_DROPIN_MANIFEST_INVALID: missing package_name".to_string())?;
        format!("{pkg}.npkg")
    } else {
        npkg_rel_str.to_string()
    };
    let npkg_path = paths
        .bundle_dir
        .join(validate_bundle_rel_path(&npkg_rel_owned, "npkg_filename")?);
    let npkg_bytes = read_regular_file_bounded(&npkg_path, MAX_BUNDLE_FILE_BYTES, &npkg_rel_owned)?;
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        format!(
            "[FAIL] E_NPKG_V3_STRUCTURAL_INVALID: {} failed structural verification: {e}",
            npkg_path.display()
        )
    })?;
    let pins_val = verify_dropin_pinned_spec_manifest(paths, &npkg_bytes, &view)?;

    let policy_raw = read_regular_file_bounded(
        &paths.unified_admission_policy,
        MAX_BUNDLE_FILE_BYTES,
        "pins/admission-policy.json",
    )?;
    let policy_val = parse_json_strict_bytes(&policy_raw, "pins/admission-policy.json")?;
    let sym_policies = parse_dropin_policy_symbols(&policy_val)?;
    if sym_policies.len() != view.proof_entries().len() {
        return Err(format!(
            "[FAIL] E_ADMISSION_POLICY_INVALID: policy symbol count {} != .npkg proof_entries count {}",
            sym_policies.len(),
            view.proof_entries().len()
        ));
    }

    let base_path = discover_base_ndjson(opts.base_ndjson.as_deref(), &paths.proofs_dir)
        .ok_or_else(|| {
            "[FAIL] E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: missing proofs/base-checkpoint.ndjson"
                .to_string()
        })?;
    let base_bytes = read_regular_file_bounded(
        &base_path,
        MAX_BUNDLE_FILE_BYTES,
        "proofs/base-checkpoint.ndjson",
    )?;
    let limits = KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    };
    let checkpoint = checkpoint_base_env(
        &base_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .map_err(|e| format!("[FAIL] E_BASE_CHECKPOINT_INVALID: {}", e.message))?;
    let actual_pin = encode_hex(&checkpoint.closure_blake3());
    if actual_pin != base_closure_pin {
        return Err(format!(
            "[FAIL] E_NPKG_V3_BASE_CLOSURE_MISMATCH: expected {base_closure_pin}, got {actual_pin}"
        ));
    }
    if let Some(pins_base) = pins_val.get("base_closure_blake3").and_then(Value::as_str) {
        if pins_base != base_closure_pin {
            return Err(format!(
                "[FAIL] E_NPKG_V3_BASE_CLOSURE_MISMATCH: pinned-spec-manifest base_closure_blake3 {pins_base} != {base_closure_pin}"
            ));
        }
    }
    if let Some(pol_base) = policy_val
        .get("base_closure_blake3")
        .and_then(Value::as_str)
    {
        if pol_base != base_closure_pin {
            return Err(format!(
                "[FAIL] E_NPKG_V3_BASE_CLOSURE_MISMATCH: admission-policy base_closure_blake3 {pol_base} != {base_closure_pin}"
            ));
        }
    }

    let kernel = NoStdLeanKernel::new();
    let mut bref_verified_count = 0usize;
    let mut max_bref_steps = 0u64;
    for pe in view.proof_entries() {
        let key = (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        );
        let Some(sp) = sym_policies.get(&key) else {
            return Err(format!(
                "[FAIL] E_NPKG_V3_UNBOUND_STATEMENT: missing admission policy entry for ({}, {})",
                key.0, key.1
            ));
        };
        let mut dpol = DeltaVerifyPolicy::for_target_root(pe.target_root());
        dpol.expected_statement = Some(sp.stmt_ast.clone());
        dpol.limits = limits;
        let binding = DeltaCodeBinding {
            code_def: sp.code_def.clone(),
            code_layout: sp.code_layout,
            meaning_closure_blake3: sp.meaning_closure_blake3,
        };
        kernel
            .verify_binary_delta_export_with_code_binding(
                &checkpoint,
                pe.nld1_slice(),
                &dpol,
                &binding,
                pe.rx_bytes(),
            )
            .map_err(|e| {
                format!(
                    "[FAIL] E_NPKG_V3_CODE_BINDING_MISMATCH: symbol ({}, {}) failed code-bound replay: {}: {}",
                    key.0, key.1, e.code, e.message
                )
            })?;

        if let Some(br) = &sp.bytearray_ref {
            let br_path = paths.bundle_dir.join(validate_bundle_rel_path(
                &br.nld1_rel_path,
                "bytearray_ref.nld1_rel_path",
            )?);
            let br_nld1 =
                read_regular_file_bounded(&br_path, MAX_BUNDLE_FILE_BYTES, &br.nld1_rel_path)?;
            let mut br_pol = DeltaVerifyPolicy::for_target_root(br.target_root.as_str());
            br_pol.expected_statement = Some(br.stmt_ast.clone());
            br_pol.limits = limits;
            let br_rep = kernel
                .verify_binary_delta_export_with_bytearray_ref(
                    &checkpoint,
                    &br_nld1,
                    &br_pol,
                    br.code_def.clone(),
                    br.meaning_closure_blake3,
                    pe.rx_bytes(),
                )
                .map_err(|e| {
                    format!(
                        "[FAIL] E_BYTEARRAY_REF_REPLAY_FAILED: symbol ({}, {}) failed O(1) ByteArrayRef replay: {}: {}",
                        key.0, key.1, e.code, e.message
                    )
                })?;
            if br_rep.steps_used() >= BYTEARRAY_REF_MAX_CIC_STEPS {
                return Err(format!(
                    "[FAIL] E_BYTEARRAY_REF_STEP_BUDGET: symbol ({}, {}) used {} CIC steps (>= {})",
                    key.0,
                    key.1,
                    br_rep.steps_used(),
                    BYTEARRAY_REF_MAX_CIC_STEPS
                ));
            }
            max_bref_steps = max_bref_steps.max(br_rep.steps_used());
            bref_verified_count = bref_verified_count.saturating_add(1);
        }
    }

    // Live 1-bit tamper check on cloned exec_text bytes: structural verification MUST fail closed.
    let mut tampered = npkg_bytes.clone();
    let exec_off = usize::try_from(view.exec_text_off()).unwrap_or(0);
    if exec_off < tampered.len() {
        tampered[exec_off] ^= 0x01;
        if verify_npkg_v3_structural_bytes(&tampered).is_ok() {
            return Err(
                "[FAIL] SECURITY FAILURE: 1-bit tampered drop-in .npkg v3 passed structural verification!"
                    .to_string(),
            );
        }
    }

    let uncovered_text_bytes = compute_uncovered_text_bytes(&view);
    let elapsed_secs = started.elapsed().as_secs();
    println!("=== Noble Drop-In Pack Code-Digest Verification (CODE_DIGEST_BOUND_ONLY) ===");
    println!("Bundle: {}", paths.bundle_dir.display());
    println!(
        concat!(
            "[PASS] {} admitted=false spec_verified=false evidence_tier=CODE_DIGEST_BOUND_ONLY ",
            "symbols={} bytearray_ref_verified={} max_bref_cic_steps={} uncovered_text_bytes={}"
        ),
        npkg_rel_owned,
        view.proof_entries().len(),
        bref_verified_count,
        max_bref_steps,
        uncovered_text_bytes
    );
    let npkg_b3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let abi_b3 = encode_hex(view.abi_id());
    let spec_b3 = encode_hex(view.spec_id());
    let host_isa = view.proof_entries().first().map_or_else(
        || "x86_64-baseline".to_string(),
        |pe| pe.isa_profile().as_str().to_string(),
    );
    Ok(VerifyBundleSummary {
        bundle_dir: path_arg(&paths.bundle_dir),
        mode: "dropin_code_digest_bound_only",
        auth_mode: AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        admitted: false,
        spec_verified: false,
        bytearray_ref_verified_symbols: bref_verified_count,
        independent_kernel_verified: false,
        run_unadmitted_demo: false,
        crypto_npkg_blake3: npkg_b3,
        crypto_abi_id: abi_b3,
        crypto_exec_text_len: view.exec_text_len(),
        crypto_uncovered_text_bytes: uncovered_text_bytes,
        parse_npkg_blake3: String::new(),
        parse_exec_text_len: 0,
        parse_uncovered_text_bytes: 0,
        fat_host_selected_isa: host_isa,
        fat_spec_id: spec_b3,
        elapsed_secs,
        gates_passed: 6,
    })
}

fn resolve_base_closure_pin(opts: &VerifyBundleOptions, is_live_mode: bool) -> Option<String> {
    let pin = opts.base_closure_blake3.clone().or_else(|| {
        env::var("NOBLE_BASE_CLOSURE_BLAKE3")
            .ok()
            .filter(|v| !v.is_empty())
    });
    if is_live_mode && pin.is_none() {
        eprintln!(
            "[WARN] NOBLE_BASE_CLOSURE_BLAKE3 is not set: the in-tarball base checkpoint is unpinned and protects against corruption only"
        );
    }
    pin
}

pub fn run_verify_bundle(opts: &VerifyBundleOptions) -> Result<VerifyBundleSummary, String> {
    validate_verify_bundle_option_flags(opts)?;
    let paths = BundlePaths::from_dir(resolve_bundle_dir(opts.bundle_dir.as_deref())?);
    if !opts.allow_unreplayed_auth_only
        && !paths.crypto_npkg.exists()
        && paths.unified_admission_policy.is_file()
    {
        return run_verify_dropin_pack_bundle(&paths, opts);
    }
    let mode = if opts.allow_unreplayed_auth_only {
        ReplayCheckMode::UnreplayedAuthOnly
    } else if opts.require_admitted {
        ReplayCheckMode::LiveAdmitted
    } else {
        ReplayCheckMode::LiveReplay
    };
    let is_live_mode = matches!(
        mode,
        ReplayCheckMode::LiveReplay | ReplayCheckMode::LiveAdmitted
    );
    let admission_policies = resolve_admission_policies(opts, &paths.bundle_dir)?;
    let auth = resolve_bundle_auth(opts, mode, &paths);
    let base_ndjson = discover_base_ndjson(opts.base_ndjson.as_deref(), &paths.proofs_dir);
    check_required_bundle_files(&paths, &auth, &opts.replay_kernel_mode)?;
    if is_live_mode && base_ndjson.is_none() {
        return Err(
            "[FAIL] E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: missing proofs/base-checkpoint.ndjson for mandatory live NLD1 replay (pass --allow-unreplayed-auth-only to explicitly run non-replayed auth with admitted=false)"
                .to_string(),
        );
    }
    let base_closure_pin = resolve_base_closure_pin(opts, is_live_mode);
    let ctx = BundleRunCtx {
        paths: &paths,
        mode,
        auth: &auth,
        kernel_mode: &opts.replay_kernel_mode,
        base_ndjson: base_ndjson.as_deref(),
        base_closure_pin: base_closure_pin.as_deref(),
        crypto_policy: admission_policies.as_ref().map(|(c, _)| c.as_path()),
        parse_policy: admission_policies.as_ref().map(|(_, p)| p.as_path()),
    };
    let work_dir = WorkDirGuard::new()?;
    let started = Instant::now();
    print_banner(&ctx);
    let crypto_auth_args = auth.crypto_release_auth_args();
    let parse_auth_args = auth.parse_release_auth_args();
    let (crypto_verdict, parse_verdict) =
        run_gates_1_and_2(&ctx, &crypto_auth_args, &parse_auth_args)?;
    let fat_info = run_gate_fat_isa(&paths)?;
    let demo_bin = run_gate_compile_demo(&paths, work_dir.path(), opts.cc_bin.as_deref())?;
    run_gate_demo_check(&paths, &demo_bin, opts.run_unadmitted_demo)?;
    run_gate_6_tamper_suite(
        &ctx,
        &demo_bin,
        work_dir.path(),
        &crypto_auth_args,
        crypto_verdict.exec_text_off,
        parse_verdict.exec_text_off,
    )?;
    let elapsed_secs = started.elapsed().as_secs();
    println!();
    println!("=== ALL 6 CONSUMER VERIFICATION GATES PASSED ({elapsed_secs}s) ===");
    Ok(build_verify_bundle_summary(
        &ctx,
        opts,
        crypto_verdict,
        parse_verdict,
        fat_info,
        elapsed_secs,
    ))
}
