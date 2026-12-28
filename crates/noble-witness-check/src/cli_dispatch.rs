use crate::{
    npkg::run_verify_npkg_cli_with_env, option_b::run_verify_option_b_export_cli,
    pretty_print_compact_json, run_verify_lms_manifest_cli, run_verify_receipt_cli,
    self_disclosure, WitnessCheckError,
};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc::pcc_elf::{ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_verify_core::ports::{concat_strs, split_path_env, HostIoPort, JsonWriter};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn tc_env_from_port<P: HostIoPort>(io: &P) -> ToolchainSearchEnv {
    let toolchain_dir = match io.env_var(NOBLE_TOOLCHAIN_DIR_ENV) {
        Some(v) => {
            if !v.as_str().is_empty() {
                Some(v)
            } else {
                None
            }
        }
        None => None,
    };
    let path_dirs = match io.env_var("PATH") {
        Some(ps) => split_path_env(ps.as_str()),
        None => Vec::new(),
    };
    ToolchainSearchEnv {
        toolchain_dir,
        path_dirs,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn emit_err<P: HostIoPort>(io: &P, code: &str, msg: &str, ec: i32) -> i32 {
    let status = if ec == 2 { "error" } else { "rejected" };
    let mut w = JsonWriter::new(true);
    w.begin_obj();
    w.field_str("status", status);
    w.field_bool("verified", false);
    w.field_str("error_code", code);
    w.field_str("error", msg);
    w.end_obj();
    let line = concat_strs(&[w.finish().as_str(), "\n"]);
    io.write_stdout(line.as_str());
    ec
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn emit_json_res<P: HostIoPort>(io: &P, res: Result<String, WitnessCheckError>) -> i32 {
    match res {
        Ok(json) => {
            let pretty = pretty_print_compact_json(json.as_str());
            let line = concat_strs(&[pretty.as_str(), "\n"]);
            io.write_stdout(line.as_str());
            0
        }
        Err(e) => {
            let ec = if e.code == "E_USAGE" || e.code == "E_IO" {
                2
            } else {
                1
            };
            emit_err(io, e.code, e.message.as_str(), ec)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn emit_usage<P: HostIoPort>(io: &P) {
    let v = env!("CARGO_PKG_VERSION");
    let msg = concat_strs(&[
        "noble-witness-check ",
        v,
        " — Standalone Out-of-Tree Noble PCC Witness Checker\n\
Subcommands: verify-lms-manifest | verify-receipt | \
verify-npkg | verify-option-b-export | self-disclosure\n",
    ]);
    io.write_stderr(msg.as_str());
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dispatch_witness_check_cli<P: HostIoPort>(io: &P, args: &[String]) -> i32 {
    if args.len() < 2 {
        emit_usage(io);
        return 2;
    }
    let sub = args[1].as_str();
    if args.len() == 2 {
        if sub == "--version" {
            let line = concat_strs(&["noble-witness-check ", env!("CARGO_PKG_VERSION"), "\n"]);
            io.write_stdout(line.as_str());
            return 0;
        }
        if sub == "--help" || sub == "-h" {
            emit_usage(io);
            return 0;
        }
    }
    let rest = &args[2..args.len()];
    if sub == "verify-lms-manifest" {
        let r = match run_verify_lms_manifest_cli(io, rest) {
            Ok(w) => Ok(w.json_str().to_owned()),
            Err(e) => Err(e),
        };
        return emit_json_res(io, r);
    }
    if sub == "verify-receipt" {
        let r = match run_verify_receipt_cli(io, rest) {
            Ok(w) => Ok(w.json_str().to_owned()),
            Err(e) => Err(e),
        };
        return emit_json_res(io, r);
    }
    if sub == "verify-npkg" {
        let env = tc_env_from_port(io);
        let r = match run_verify_npkg_cli_with_env(io, rest, &env) {
            Ok(w) => Ok(w.json_str().to_owned()),
            Err(e) => Err(e),
        };
        return emit_json_res(io, r);
    }
    if sub == "verify-option-b-export" {
        let env = tc_env_from_port(io);
        return emit_json_res(io, run_verify_option_b_export_cli(io, rest, &env));
    }
    if sub == "self-disclosure" {
        if rest.is_empty() {
            return emit_json_res(io, Ok(self_disclosure().json_str().to_owned()));
        }
        let msg = concat_strs(&[
            "self-disclosure accepts no arguments, got `",
            rest[0].as_str(),
            "`",
        ]);
        return emit_err(io, "E_USAGE", msg.as_str(), 2);
    }
    let msg = concat_strs(&["unknown subcommand `", sub, "`"]);
    emit_err(io, "E_USAGE", msg.as_str(), 2)
}
