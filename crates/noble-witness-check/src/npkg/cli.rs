//! CLI input bounds and tool selection; package policy is enforced by the verifier.
use std::path::{Path, PathBuf};

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::ToolchainSearchEnv;
use noble_pcc::release::custody::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;

use super::*;

fn read_bounded_utf8(path: &str, max_bytes: u64, label: &str, too_large_code: &'static str) -> Result<String, WitnessCheckError> {
    String::from_utf8(crate::read_bounded_bytes(Path::new(path), max_bytes, label, too_large_code)?)
        .map_err(|e| werr("E_IO", format!("{label} `{path}` is not valid UTF-8: {e}")))
}

/// CLI argument parser + dispatcher for `noble-witness-check verify-npkg`.
pub fn run_verify_npkg_cli(rest: &[String]) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    run_verify_npkg_cli_with_env(rest, &ToolchainSearchEnv { toolchain_dir: None, path_dirs: Vec::new() })
}

/// FCIS CLI dispatcher accepting shell-captured `NOBLE_TOOLCHAIN_DIR` and `PATH` entries.
pub fn run_verify_npkg_cli_with_env(
    rest: &[String], _tc_env: &ToolchainSearchEnv,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let value_flags = [
        "--npkg", "--target-isa", "--pubkey-json", "--pubkey-hex", "--pinned-spec-manifest",
        "--manifest", "--symbol-receipts", "--con-ron-bin", "--timeout-ms", "--base-ndjson",
        "--base-closure-blake3", "--admission-policy-json",
    ];
    let bool_flags = ["--require-replayed", "--require-con-ron", "--release", "--strict-v3", "--allow-unreplayed-auth-only"];
    if rest.iter().any(|tok| tok == "--pinned-spec-id") {
        return Err(werr("E_USAGE", "verify-npkg: --pinned-spec-id was removed; pass --pinned-spec-manifest with noble-pinned-spec-manifest/v2"));
    }
    crate::check_flag_allowlist(rest, "verify-npkg", &value_flags, &bool_flags)?;

    let opt = |flag: &str| cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message));
    let req = |flag: &str| opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("verify-npkg requires {flag} <VALUE>")));
    let npkg_path = req("--npkg")?;
    let pubkey_opt = match (opt("--pubkey-json")?, opt("--pubkey-hex")?) {
        (Some(_), Some(_)) => return Err(werr("E_USAGE", "verify-npkg accepts exactly one of --pubkey-json or --pubkey-hex")),
        (Some(p), None) => Some(parse_lms_pubkey_json(&read_bounded_utf8(&p, MAX_PUBKEY_JSON_BYTES, "pubkey-json", "E_WITNESS_INVALID_PUBKEY_JSON")?)?),
        (None, Some(hex)) => Some(parse_lms_pubkey_hex(&hex)?),
        (None, None) => None,
    };
    let pinned_opt = match opt("--pinned-spec-manifest")? {
        Some(ref p) => Some(parse_pinned_spec_manifest_json(&read_bounded_utf8(p, MAX_PINNED_SPEC_MANIFEST_BYTES, "pinned-spec-manifest", "E_NPKG_PINNED_SPEC_INVALID")?)?),
        None => None,
    };
    let auth = match (pubkey_opt.as_ref(), pinned_opt.as_ref()) {
        (None, None) => return Err(werr("E_USAGE", "verify-npkg requires either --pubkey-json/--pubkey-hex or --pinned-spec-manifest")),
        (Some(pk), None) => NpkgAuthPolicy::LmsPubkey(pk),
        (None, Some(pinned)) => NpkgAuthPolicy::PinnedSpecZeroKey(pinned),
        (Some(pk), Some(pinned)) => NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs: pinned },
    };

    let target_isa = opt("--target-isa")?;
    let npkg_bytes = crate::read_bounded_bytes(Path::new(&npkg_path), NPKG_MAX_FILE_BYTES, "npkg", "E_NPKG_TOO_LARGE")?;
    let manifest_override = match opt("--manifest")? { Some(ref p) => Some(read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "manifest", "E_IO")?), None => None };
    let sym_rcpts_override = match opt("--symbol-receipts")? { Some(ref p) => Some(read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "symbol-receipts", "E_IO")?), None => None };
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms").map_err(|e| werr("E_USAGE", e.message))?.unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let replay_cfg = cli_has_flag(rest, "--require-replayed").then(|| PackageSoLiveReplayConfig {
        symbol_exports_dir: None, lean_bin: PathBuf::new(), nanoda_bin: None,
        con_ron_bin: opt("--con-ron-bin").ok().flatten().map(PathBuf::from),
        leanchecker_paranoid_bin: None, timeout_ms,
    });
    let replay_policy = match replay_cfg.as_ref() {
        Some(cfg) => NpkgReplayPolicy::RequireLiveReplay(cfg),
        None => NpkgReplayPolicy::StaticUnreplayed,
    };

    let opts = crate::npkg_v3::NpkgReleaseCliOptions {
        release_mode: cli_has_flag(rest, "--release"),
        strict_v3: cli_has_flag(rest, "--strict-v3"),
        allow_unreplayed_auth_only: cli_has_flag(rest, "--allow-unreplayed-auth-only"),
        require_con_ron: cli_has_flag(rest, "--require-con-ron"),
        con_ron_bin: opt("--con-ron-bin")?.map(PathBuf::from),
        timeout_ms,
        base_ndjson_path: opt("--base-ndjson")?,
        base_closure_blake3: match opt("--base-closure-blake3")? {
            Some(hex) => Some(noble_verify_core::decode_hex32_strict(&hex).map_err(|e| werr("E_USAGE", format!("invalid --base-closure-blake3: {e:?}")))?),
            None => None,
        },
        admission_policy_json_path: opt("--admission-policy-json")?,
    };
    crate::npkg_v3::run_verify_npkg_cli_dispatch(
        &NpkgVerifyPolicyRequest {
            npkg_bytes: &npkg_bytes, auth, manifest_override_json: manifest_override.as_deref(),
            symbol_receipts_override_json: sym_rcpts_override.as_deref(), replay_policy,
        },
        target_isa.as_deref(),
        &opts,
    )
}
