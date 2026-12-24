//! CLI input bounds and tool selection; package policy is enforced by the verifier.
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::{resolve_default_lean_bin, resolve_portable_tool_path, ToolchainSearchEnv};
use noble_pcc::release::custody::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
use super::*;

fn read_bounded_bytes(
    path: &str,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {label} `{path}`: {e}")))?;
    let cap = max_bytes.saturating_add(1);
    let mut buf = Vec::new();
    file.take(cap)
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {label} `{path}`: {e}")))?;
    let actual_u64 = u64::try_from(buf.len()).map_err(|_| {
        werr(
            too_large_code,
            format!("{label} `{path}` byte length exceeds u64"),
        )
    })?;
    if actual_u64 > max_bytes {
        return Err(werr(
            too_large_code,
            format!("{label} `{path}` exceeds {max_bytes}-byte cap"),
        ));
    }
    Ok(buf)
}

fn read_bounded_utf8(
    path: &str,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<String, WitnessCheckError> {
    let raw = read_bounded_bytes(path, max_bytes, label, too_large_code)?;
    String::from_utf8(raw)
        .map_err(|e| werr("E_IO", format!("{label} `{path}` is not valid UTF-8: {e}")))
}

/// CLI argument parser + dispatcher for `noble-witness-check verify-npkg`.
pub fn run_verify_npkg_cli(rest: &[String]) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let empty_env = ToolchainSearchEnv {
        toolchain_dir: None,
        path_dirs: Vec::new(),
    };
    run_verify_npkg_cli_with_env(rest, &empty_env)
}

/// FCIS CLI dispatcher accepting shell-captured `NOBLE_TOOLCHAIN_DIR` and `PATH` entries.
pub fn run_verify_npkg_cli_with_env(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let value_flags = [
        "--npkg", "--target-isa", "--pubkey-json", "--pubkey-hex", "--pinned-spec-manifest",
        "--manifest", "--symbol-receipts", "--symbol-exports-dir", "--lean-bin", "--nanoda-bin",
        "--con-ron-bin", "--leanchecker-paranoid-bin", "--timeout-ms", "--base-ndjson",
        "--base-closure-blake3", "--nld1-dir", "--admission-policy-json",
    ];
    let bool_flags = ["--require-replayed", "--require-con-ron", "--release", "--strict-v3", "--allow-unreplayed-auth-only"];
    let mut seen_bool = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if tok == "--pinned-spec-id" {
            return Err(werr(
                "E_USAGE",
                "verify-npkg: --pinned-spec-id was removed because a spec_id alone does not authenticate code; \
                 pass --pinned-spec-manifest with a noble-pinned-spec-manifest/v2 file (spec_id + artifact_blake3 + exec_offset)",
            ));
        }
        if value_flags.contains(&tok) {
            if idx.saturating_add(1) >= rest.len() {
                return Err(werr("E_USAGE", format!("verify-npkg: flag `{tok}` requires a value")));
            }
            idx = idx.saturating_add(2);
        } else if bool_flags.contains(&tok) {
            if !seen_bool.insert(tok) {
                return Err(werr("E_USAGE", format!("verify-npkg: duplicate flag `{tok}`")));
            }
            idx = idx.saturating_add(1);
        } else {
            return Err(werr("E_USAGE", format!("verify-npkg: unknown argument `{tok}`")));
        }
    }

    let opt = |flag: &str| cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message));
    let req = |flag: &str| {
        opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("verify-npkg requires {flag} <VALUE>")))
    };

    let npkg_path = req("--npkg")?;
    let pubkey_json_path = opt("--pubkey-json")?;
    let pubkey_hex_arg = opt("--pubkey-hex")?;
    let pubkey_opt = match (pubkey_json_path, pubkey_hex_arg) {
        (Some(_), Some(_)) => {
            return Err(werr(
                "E_USAGE",
                "verify-npkg accepts exactly one of --pubkey-json or --pubkey-hex, not both",
            ));
        }
        (Some(p), None) => {
            let raw = read_bounded_utf8(&p, MAX_PUBKEY_JSON_BYTES, "pubkey-json", "E_WITNESS_INVALID_PUBKEY_JSON")?;
            Some(parse_lms_pubkey_json(&raw)?)
        }
        (None, Some(hex)) => Some(parse_lms_pubkey_hex(&hex)?),
        (None, None) => None,
    };

    let pinned_policy_opt = match opt("--pinned-spec-manifest")? {
        Some(ref p) => {
            let raw = read_bounded_utf8(
                p,
                MAX_PINNED_SPEC_MANIFEST_BYTES,
                "pinned-spec-manifest",
                "E_NPKG_PINNED_SPEC_INVALID",
            )?;
            Some(parse_pinned_spec_manifest_json(&raw)?)
        }
        None => None,
    };

    let auth = match (pubkey_opt.as_ref(), pinned_policy_opt.as_ref()) {
        (None, None) => {
            return Err(werr(
                "E_USAGE",
                "verify-npkg requires either --pubkey-json/--pubkey-hex or --pinned-spec-manifest",
            ));
        }
        (Some(pk), None) => NpkgAuthPolicy::LmsPubkey(pk),
        (None, Some(pinned)) => NpkgAuthPolicy::PinnedSpecZeroKey(pinned),
        (Some(pk), Some(pinned)) => NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey: pk,
            pinned_specs: pinned,
        },
    };

    let target_isa = opt("--target-isa")?;
    let manifest_path = opt("--manifest")?;
    let sym_rcpts_path = opt("--symbol-receipts")?;
    let exports_dir_arg = opt("--symbol-exports-dir")?;
    let require_replayed = cli_has_flag(rest, "--require-replayed");
    let lean_bin = opt("--lean-bin")?
        .map(PathBuf::from)
        .unwrap_or_else(|| resolve_default_lean_bin(tc_env));
    let nanoda_explicit = opt("--nanoda-bin")?.map(PathBuf::from);
    let con_ron_explicit = opt("--con-ron-bin")?.map(PathBuf::from);
    let paranoid_explicit = opt("--leanchecker-paranoid-bin")?.map(PathBuf::from);
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);

    let npkg_bytes = read_bounded_bytes(&npkg_path, NPKG_MAX_FILE_BYTES, "npkg", "E_NPKG_TOO_LARGE")?;
    let manifest_override = match manifest_path {
        Some(ref p) => Some(read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "manifest", "E_IO")?),
        None => None,
    };
    let (sym_rcpts_override, rcpts_parent) = match sym_rcpts_path {
        Some(ref p) => {
            let text = read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "symbol-receipts", "E_IO")?;
            let parent = Path::new(p)
                .parent()
                .filter(|d| !d.as_os_str().is_empty())
                .map(Path::to_path_buf);
            (Some(text), parent)
        }
        None => (None, None),
    };
    let npkg_parent = Path::new(&npkg_path)
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .map(Path::to_path_buf);

    let replay_cfg = if require_replayed {
        let nanoda_bin = Some(resolve_portable_tool_path("nanoda_bin", nanoda_explicit.as_deref(), Some(&lean_bin), tc_env));
        let con_ron_bin = Some(resolve_portable_tool_path("con-ron", con_ron_explicit.as_deref(), Some(&lean_bin), tc_env));
        let leanchecker_paranoid_bin = Some(resolve_portable_tool_path("leanchecker-paranoid", paranoid_explicit.as_deref(), Some(&lean_bin), tc_env));
        Some(PackageSoLiveReplayConfig {
            symbol_exports_dir: exports_dir_arg.map(PathBuf::from).or(rcpts_parent).or(npkg_parent),
            lean_bin, nanoda_bin, con_ron_bin, leanchecker_paranoid_bin, timeout_ms,
        })
    } else {
        None
    };

    let replay_policy = match replay_cfg.as_ref() {
        Some(cfg) => NpkgReplayPolicy::RequireLiveReplay(cfg),
        None => NpkgReplayPolicy::StaticUnreplayed,
    };

    let opts = crate::npkg_v3::NpkgReleaseCliOptions {
        release_mode: cli_has_flag(rest, "--release"),
        strict_v3: cli_has_flag(rest, "--strict-v3"),
        allow_unreplayed_auth_only: cli_has_flag(rest, "--allow-unreplayed-auth-only"),
        require_con_ron: cli_has_flag(rest, "--require-con-ron"),
        con_ron_bin: con_ron_explicit,
        timeout_ms,
        base_ndjson_path: opt("--base-ndjson")?,
        base_closure_blake3: match opt("--base-closure-blake3")? {
            Some(hex) => Some(noble_verify_core::decode_hex32_strict(&hex).map_err(|e| {
                werr("E_USAGE", format!("verify-npkg: invalid --base-closure-blake3: {e:?}"))
            })?),
            None => None,
        },
        nld1_dir_path: opt("--nld1-dir")?,
        admission_policy_json_path: opt("--admission-policy-json")?,
    };
    crate::npkg_v3::run_verify_npkg_cli_dispatch(
        &NpkgVerifyPolicyRequest {
            npkg_bytes: &npkg_bytes, auth,
            manifest_override_json: manifest_override.as_deref(),
            symbol_receipts_override_json: sym_rcpts_override.as_deref(),
            replay_policy,
        },
        target_isa.as_deref(),
        &opts,
    )
}
