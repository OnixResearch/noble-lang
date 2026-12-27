use super::*;
use crate::{cli_opt, cli_req, cli_timeout_ms, read_bounded_bytes, read_bounded_utf8};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc::{cli::cli_has_flag, pcc_elf::ToolchainSearchEnv};
use noble_verify_core::ports::HostIoPort;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_npkg_cli<P: HostIoPort>(io: &P, rest: &[String]) -> WRes<VerifiedNpkgWitness> {
    let env = ToolchainSearchEnv {
        toolchain_dir: None,
        path_dirs: Vec::new(),
    };
    run_verify_npkg_cli_with_env(io, rest, &env)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_read_bounded<P: HostIoPort>(
    io: &P,
    rest: &[String],
    flag: &str,
    max: u64,
    lbl: &str,
    cap: &'static str,
) -> WRes<Option<String>> {
    match cli_opt(rest, flag)? {
        Some(p) => Ok(Some(read_bounded_utf8(io, p.as_str(), max, lbl, cap)?)),
        None => Ok(None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_npkg_cli_with_env<P: HostIoPort>(
    io: &P,
    rest: &[String],
    _env: &ToolchainSearchEnv,
) -> WRes<VerifiedNpkgWitness> {
    let mut ri: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= rest@.len(), decreases rest@.len() - ri))]
    while ri < rest.len() {
        if rest[ri].as_str() == "--pinned-spec-id" {
            return Err(werr("E_USAGE", "--pinned-spec-id removed".to_owned()));
        }
        ri = ri + 1;
    }
    let cmd = "verify-npkg";
    let vf: [&str; 12] = [
        "--npkg",
        "--target-isa",
        "--pubkey-json",
        "--pubkey-hex",
        "--pinned-spec-manifest",
        "--manifest",
        "--symbol-receipts",
        "--con-ron-bin",
        "--timeout-ms",
        "--base-ndjson",
        "--base-closure-blake3",
        "--admission-policy-json",
    ];
    let bf: [&str; 5] = [
        "--require-replayed",
        "--require-con-ron",
        "--release",
        "--strict-v3",
        "--allow-unreplayed-auth-only",
    ];
    crate::check_flag_allowlist(rest, cmd, &vf, &bf)?;
    let npkg_path = cli_req(rest, cmd, vf[0])?;
    let target_isa = cli_opt(rest, vf[1])?;
    let npkg = read_bounded_bytes(
        io,
        npkg_path.as_str(),
        NPKG_MAX_FILE_BYTES,
        "npkg",
        "E_NPKG_TOO_LARGE",
    )?;
    let pk_json = opt_read_bounded(
        io,
        rest,
        vf[2],
        MAX_PUBKEY_JSON_BYTES,
        "pk",
        "E_WITNESS_INVALID_PUBKEY_JSON",
    )?;
    let pk_hex = cli_opt(rest, vf[3])?;
    let pk = match (pk_json, pk_hex) {
        (Some(_), Some(_)) => return Err(werr("E_USAGE", "pubkey conflict".to_owned())),
        (Some(raw), None) => Some(parse_lms_pubkey_json(raw.as_str())?),
        (None, Some(hex)) => Some(parse_lms_pubkey_hex(hex.as_str())?),
        (None, None) => None,
    };
    let pin = match opt_read_bounded(
        io,
        rest,
        vf[4],
        MAX_PINNED_SPEC_MANIFEST_BYTES,
        "pin",
        "E_NPKG_PINNED_SPEC_INVALID",
    )? {
        Some(raw) => Some(parse_pinned_spec_manifest_json(raw.as_str())?),
        None => None,
    };
    let auth = match (pk.as_ref(), pin.as_ref()) {
        (None, None) => return Err(werr("E_USAGE", "auth required".to_owned())),
        (Some(k), None) => NpkgAuthPolicy::LmsPubkey(k),
        (None, Some(p)) => NpkgAuthPolicy::PinnedSpecZeroKey(p),
        (Some(k), Some(p)) => NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey: k,
            pinned_specs: p,
        },
    };
    let man = opt_read_bounded(io, rest, vf[5], NPKG_MAX_METADATA_BYTES, "man", "E_IO")?;
    let sym = opt_read_bounded(io, rest, vf[6], NPKG_MAX_METADATA_BYTES, "sym", "E_IO")?;
    let to = cli_timeout_ms(rest)?;
    let cb = cli_opt(rest, vf[7])?;
    let rcfg = if cli_has_flag(rest, bf[0]) {
        Some(PackageSoLiveReplayConfig {
            symbol_exports_dir: None,
            lean_bin: String::new(),
            nanoda_bin: None,
            con_ron_bin: cb.clone(),
            leanchecker_paranoid_bin: None,
            timeout_ms: to,
        })
    } else {
        None
    };
    let bc = match cli_opt(rest, vf[10])? {
        Some(h) => match noble_verify_core::decode_hex32_strict(h.as_str()) {
            Ok(v) => Some(v),
            Err(e) => return Err(werr("E_USAGE", e.message)),
        },
        None => None,
    };
    let man_ref: Option<&str> = match &man {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let sym_ref: Option<&str> = match &sym {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let tisa_ref: Option<&str> = match &target_isa {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let replay_policy = match rcfg.as_ref() {
        Some(cfg) => NpkgReplayPolicy::RequireLiveReplay(cfg),
        None => NpkgReplayPolicy::StaticUnreplayed,
    };
    crate::npkg_v3::run_verify_npkg_cli_dispatch(
        io,
        &NpkgVerifyPolicyRequest {
            npkg_bytes: npkg.as_slice(),
            auth,
            manifest_override_json: man_ref,
            symbol_receipts_override_json: sym_ref,
            replay_policy,
        },
        tisa_ref,
        &crate::npkg_v3::NpkgReleaseCliOptions {
            release_mode: cli_has_flag(rest, bf[2]),
            strict_v3: cli_has_flag(rest, bf[3]),
            allow_unreplayed_auth_only: cli_has_flag(rest, bf[4]),
            require_con_ron: cli_has_flag(rest, bf[1]),
            con_ron_bin: cb,
            timeout_ms: to,
            base_ndjson_path: cli_opt(rest, vf[9])?,
            base_closure_blake3: bc,
            admission_policy_json_path: cli_opt(rest, vf[11])?,
        },
    )
}
