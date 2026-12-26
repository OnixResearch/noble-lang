use super::*;
use crate::{cli_opt, cli_req, cli_timeout_ms, read_bounded_utf8};
use noble_pcc::{cli::cli_has_flag, pcc_elf::ToolchainSearchEnv};
use std::path::{Path, PathBuf};
pub fn run_verify_npkg_cli(rest: &[String]) -> WRes<VerifiedNpkgWitness> {
    run_verify_npkg_cli_with_env(rest, &ToolchainSearchEnv::default())
}
pub fn run_verify_npkg_cli_with_env(
    rest: &[String],
    _: &ToolchainSearchEnv,
) -> WRes<VerifiedNpkgWitness> {
    req_wc!(
        !rest.iter().any(|t| t == "--pinned-spec-id"),
        "E_USAGE",
        "--pinned-spec-id removed"
    );
    let cmd = "verify-npkg";
    let vf: Vec<_> = "--npkg --target-isa --pubkey-json --pubkey-hex --pinned-spec-manifest \
--manifest --symbol-receipts --con-ron-bin --timeout-ms --base-ndjson \
--base-closure-blake3 --admission-policy-json"
        .split(' ')
        .collect();
    let bf: Vec<_> = "--require-replayed --require-con-ron --release --strict-v3 \
--allow-unreplayed-auth-only"
        .split(' ')
        .collect();
    crate::check_flag_allowlist(rest, cmd, &vf, &bf)?;
    let (opt, has) = (
        |i: usize| cli_opt(rest, vf[i]),
        |i: usize| cli_has_flag(rest, bf[i]),
    );
    let ob = |i, m, l, c| opt(i)?.map(|p| read_bounded_utf8(&p, m, l, c)).transpose();
    let (target_isa, npkg) = (
        opt(1)?,
        crate::read_bounded_bytes(
            Path::new(&cli_req(rest, cmd, vf[0])?),
            NPKG_MAX_FILE_BYTES,
            "npkg",
            "E_NPKG_TOO_LARGE",
        )?,
    );
    let pk = match (
        ob(
            2,
            MAX_PUBKEY_JSON_BYTES,
            "pk",
            "E_WITNESS_INVALID_PUBKEY_JSON",
        )?,
        opt(3)?,
    ) {
        (Some(_), Some(_)) => return Err(werr("E_USAGE", "pubkey conflict")),
        (Some(raw), None) => Some(parse_lms_pubkey_json(&raw)?),
        (None, Some(hex)) => Some(parse_lms_pubkey_hex(&hex)?),
        (None, None) => None,
    };
    let pin = ob(
        4,
        MAX_PINNED_SPEC_MANIFEST_BYTES,
        "pin",
        "E_NPKG_PINNED_SPEC_INVALID",
    )?
    .map(|raw| parse_pinned_spec_manifest_json(&raw))
    .transpose()?;
    let auth = match (pk.as_ref(), pin.as_ref()) {
        (None, None) => return Err(werr("E_USAGE", "auth required")),
        (Some(k), None) => NpkgAuthPolicy::LmsPubkey(k),
        (None, Some(p)) => NpkgAuthPolicy::PinnedSpecZeroKey(p),
        (Some(k), Some(p)) => NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey: k,
            pinned_specs: p,
        },
    };
    let (man, sym, to, cb) = (
        ob(5, NPKG_MAX_METADATA_BYTES, "man", "E_IO")?,
        ob(6, NPKG_MAX_METADATA_BYTES, "sym", "E_IO")?,
        cli_timeout_ms(rest)?,
        opt(7)?.map(PathBuf::from),
    );
    let rcfg = has(0).then(|| PackageSoLiveReplayConfig {
        symbol_exports_dir: None,
        lean_bin: PathBuf::new(),
        nanoda_bin: None,
        con_ron_bin: cb.clone(),
        leanchecker_paranoid_bin: None,
        timeout_ms: to,
    });
    let bc = opt(10)?
        .map(|h| {
            noble_verify_core::decode_hex32_strict(&h)
                .map_err(|e| werr("E_USAGE", format!("{e:?}")))
        })
        .transpose()?;
    crate::npkg_v3::run_verify_npkg_cli_dispatch(
        &NpkgVerifyPolicyRequest {
            npkg_bytes: &npkg,
            auth,
            manifest_override_json: man.as_deref(),
            symbol_receipts_override_json: sym.as_deref(),
            replay_policy: rcfg.as_ref().map_or(
                NpkgReplayPolicy::StaticUnreplayed,
                NpkgReplayPolicy::RequireLiveReplay,
            ),
        },
        target_isa.as_deref(),
        &crate::npkg_v3::NpkgReleaseCliOptions {
            release_mode: has(2),
            strict_v3: has(3),
            allow_unreplayed_auth_only: has(4),
            require_con_ron: has(1),
            con_ron_bin: cb,
            timeout_ms: to,
            base_ndjson_path: opt(9)?,
            base_closure_blake3: bc,
            admission_policy_json_path: opt(11)?,
        },
    )
}
