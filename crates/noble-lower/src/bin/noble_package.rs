#![forbid(unsafe_code)]
//! `noble-package` CLI: build and verify Phase 2 standalone ELF64 PIC `.so` boundary bundles.
//!
//! `noble-package` belongs to untrusted `noble-lower` and explicitly tags all emitted manifests
//! `"admission_status": "unverified-build-artifact"` until independently certified by `noble-pcc`.

use noble_lower::package_so::{
    build_boundary_package_with_admission, verify_boundary_manifest, BoundaryAdmissionInputs,
    PackageError,
};
use std::path::PathBuf;
use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "Usage:\n\
         \x20 noble-package build --ssa <FILE.nssa> --dossier <DOSSIER.json> --out-dir <DIR> [--pcc-receipt <RECEIPT.json>] [--lms-envelope <LMS.json> --lms-pubkey-hex <112-HEX>] [--prebuilt-so <FILE.so>]\n\
         \x20 noble-package verify-manifest --bundle-dir <DIR>"
    );
}

fn emit_err(err: &PackageError) -> ExitCode {
    let payload = serde_json::json!({
        "status": "error",
        "error_code": err.code,
        "message": err.message,
    });
    eprintln!("{payload}");
    ExitCode::FAILURE
}

fn run_build(args: &[String]) -> Result<(), PackageError> {
    let mut ssa: Option<PathBuf> = None;
    let mut dossier: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut pcc_receipt: Option<PathBuf> = None;
    let mut lms_envelope: Option<PathBuf> = None;
    let mut lms_pubkey_hex: Option<String> = None;
    let mut prebuilt_so: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--ssa" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--ssa requires a path argument")
                })?;
                ssa = Some(PathBuf::from(val));
            }
            "--dossier" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--dossier requires a path argument")
                })?;
                dossier = Some(PathBuf::from(val));
            }
            "--out-dir" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--out-dir requires a directory argument")
                })?;
                out_dir = Some(PathBuf::from(val));
            }
            "--pcc-receipt" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--pcc-receipt requires a path argument")
                })?;
                pcc_receipt = Some(PathBuf::from(val));
            }
            "--lms-envelope" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--lms-envelope requires a path argument")
                })?;
                lms_envelope = Some(PathBuf::from(val));
            }
            "--lms-pubkey-hex" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_CLI_ARG",
                        "--lms-pubkey-hex requires a 112-hex public key argument",
                    )
                })?;
                lms_pubkey_hex = Some(val.clone());
            }
            "--prebuilt-so" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--prebuilt-so requires a path argument")
                })?;
                prebuilt_so = Some(PathBuf::from(val));
            }
            other => {
                return Err(PackageError::new(
                    "E_PKG_CLI_ARG",
                    format!("unknown flag `{other}` for `noble-package build`"),
                ));
            }
        }
        i += 1;
    }

    let ssa = ssa.ok_or_else(|| PackageError::new("E_PKG_CLI_ARG", "missing --ssa <FILE.nssa>"))?;
    let dossier = dossier
        .ok_or_else(|| PackageError::new("E_PKG_CLI_ARG", "missing --dossier <DOSSIER.json>"))?;
    let out_dir =
        out_dir.ok_or_else(|| PackageError::new("E_PKG_CLI_ARG", "missing --out-dir <DIR>"))?;

    if lms_envelope.is_some() && pcc_receipt.is_none() {
        return Err(PackageError::new(
            "E_PKG_CLI_ARG",
            "--lms-envelope requires --pcc-receipt <RECEIPT.json>",
        ));
    }
    if prebuilt_so.is_some() && pcc_receipt.is_none() {
        return Err(PackageError::new(
            "E_PKG_CLI_ARG",
            "--prebuilt-so requires --pcc-receipt <RECEIPT.json>",
        ));
    }

    let admission = pcc_receipt.as_deref().map(|receipt_path| BoundaryAdmissionInputs {
        pcc_receipt_path: receipt_path,
        lms_envelope_path: lms_envelope.as_deref(),
        lms_pubkey_hex: lms_pubkey_hex.as_deref(),
        prebuilt_so_path: prebuilt_so.as_deref(),
    });

    let report = build_boundary_package_with_admission(&ssa, &dossier, &out_dir, admission)?;
    let rendered = serde_json::to_string_pretty(&report).map_err(|e| {
        PackageError::new("E_PKG_SER", format!("failed serializing build report: {e}"))
    })?;
    println!("{rendered}");
    Ok(())
}

fn run_verify_manifest(args: &[String]) -> Result<(), PackageError> {
    let mut bundle_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--bundle-dir" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    PackageError::new("E_PKG_CLI_ARG", "--bundle-dir requires a directory argument")
                })?;
                bundle_dir = Some(PathBuf::from(val));
            }
            other => {
                return Err(PackageError::new(
                    "E_PKG_CLI_ARG",
                    format!("unknown flag `{other}` for `noble-package verify-manifest`"),
                ));
            }
        }
        i += 1;
    }

    let bundle_dir = bundle_dir
        .ok_or_else(|| PackageError::new("E_PKG_CLI_ARG", "missing --bundle-dir <DIR>"))?;

    let report = verify_boundary_manifest(&bundle_dir)?;
    let rendered = serde_json::to_string_pretty(&report).map_err(|e| {
        PackageError::new("E_PKG_SER", format!("failed serializing verify report: {e}"))
    })?;
    println!("{rendered}");
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let Some(cmd) = args.get(1).map(String::as_str) else {
        print_usage();
        return ExitCode::FAILURE;
    };

    let result = match cmd {
        "build" => run_build(&args[2..]),
        "verify-manifest" => run_verify_manifest(&args[2..]),
        "-h" | "--help" | "help" => {
            print_usage();
            return ExitCode::SUCCESS;
        }
        other => Err(PackageError::new(
            "E_PKG_CLI_CMD",
            format!("unknown subcommand `{other}` (expected `build` or `verify-manifest`)"),
        )),
    };

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => emit_err(&err),
    }
}
