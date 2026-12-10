#![forbid(unsafe_code)]
//! Strict CLI argument parser and command dispatcher for `noble-human-signer`.

use std::path::PathBuf;
use std::process::ExitCode;

use noble_pcc::pqc_lms::LmsTreeHeight;

use crate::hss_signer::{
    init_hss_key, sign_dossier, verify_dossier_approval, GitRepoKeyGuard, SignerError,
    E_SIGNER_CLI_ARGS,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Init {
        key_dir: PathBuf,
        height: LmsTreeHeight,
        owner: String,
        out_pubkey: PathBuf,
        git_guard: GitRepoKeyGuard,
    },
    SignDossier {
        key_dir: PathBuf,
        dossier: PathBuf,
        out_approval: PathBuf,
        approved_by: Option<String>,
        approved_at_utc: Option<String>,
        git_guard: GitRepoKeyGuard,
    },
    VerifyApproval {
        pubkey: PathBuf,
        dossier: PathBuf,
        approval: PathBuf,
    },
}

fn take_next_value(args: &[String], idx: &mut usize, flag: &str) -> Result<String, SignerError> {
    let next_idx = idx.saturating_add(1);
    let val = args.get(next_idx).ok_or_else(|| {
        SignerError::new(E_SIGNER_CLI_ARGS, format!("flag `{flag}` requires a value"))
    })?;
    *idx = next_idx;
    Ok(val.clone())
}

fn set_once<T>(slot: &mut Option<T>, val: T, flag: &str) -> Result<(), SignerError> {
    if slot.is_some() {
        return Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            format!("duplicate flag `{flag}`"),
        ));
    }
    *slot = Some(val);
    Ok(())
}

fn require_arg<T>(slot: Option<T>, flag: &str) -> Result<T, SignerError> {
    slot.ok_or_else(|| {
        SignerError::new(
            E_SIGNER_CLI_ARGS,
            format!("missing required flag `{flag}`"),
        )
    })
}

/// Parse CLI arguments (excluding argv[0]) strictly with zero unknown flags.
pub fn parse_args(args: &[String]) -> Result<Command, SignerError> {
    let subcmd = args.first().map(String::as_str).ok_or_else(|| {
        SignerError::new(
            E_SIGNER_CLI_ARGS,
            "usage: noble-human-signer <init|sign-dossier|verify-approval> [flags]",
        )
    })?;
    let rest = &args[1..];
    match subcmd {
        "init" => parse_init(rest),
        "sign-dossier" => parse_sign_dossier(rest),
        "verify-approval" => parse_verify_approval(rest),
        other => Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            format!("unknown subcommand `{other}`; expected `init`, `sign-dossier`, or `verify-approval`"),
        )),
    }
}

fn parse_init(args: &[String]) -> Result<Command, SignerError> {
    let mut key_dir: Option<PathBuf> = None;
    let mut height: Option<LmsTreeHeight> = None;
    let mut owner: Option<String> = None;
    let mut out_pubkey: Option<PathBuf> = None;
    let mut git_guard = GitRepoKeyGuard::EnforceOutsideGit;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--key-dir" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut key_dir, PathBuf::from(v), flag)?;
            }
            "--height" => {
                let v = take_next_value(args, &mut i, flag)?;
                let h = match v.as_str() {
                    "5" => LmsTreeHeight::H5,
                    "10" => LmsTreeHeight::H10,
                    other => {
                        return Err(SignerError::new(
                            E_SIGNER_CLI_ARGS,
                            format!("invalid --height `{other}`; expected `5` or `10`"),
                        ));
                    }
                };
                set_once(&mut height, h, flag)?;
            }
            "--owner" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut owner, v, flag)?;
            }
            "--out-pubkey" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut out_pubkey, PathBuf::from(v), flag)?;
            }
            "--allow-temp-for-test" => {
                git_guard = GitRepoKeyGuard::AllowTempForTest;
            }
            unknown => {
                return Err(SignerError::new(
                    E_SIGNER_CLI_ARGS,
                    format!("unknown flag `{unknown}` for `init`"),
                ));
            }
        }
        i = i.saturating_add(1);
    }

    Ok(Command::Init {
        key_dir: require_arg(key_dir, "--key-dir")?,
        height: require_arg(height, "--height")?,
        owner: require_arg(owner, "--owner")?,
        out_pubkey: require_arg(out_pubkey, "--out-pubkey")?,
        git_guard,
    })
}

fn parse_sign_dossier(args: &[String]) -> Result<Command, SignerError> {
    let mut key_dir: Option<PathBuf> = None;
    let mut dossier: Option<PathBuf> = None;
    let mut out_approval: Option<PathBuf> = None;
    let mut approved_by: Option<String> = None;
    let mut approved_at_utc: Option<String> = None;
    let mut git_guard = GitRepoKeyGuard::EnforceOutsideGit;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--key-dir" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut key_dir, PathBuf::from(v), flag)?;
            }
            "--dossier" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut dossier, PathBuf::from(v), flag)?;
            }
            "--out-approval" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut out_approval, PathBuf::from(v), flag)?;
            }
            "--approved-by" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut approved_by, v, flag)?;
            }
            "--approved-at-utc" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut approved_at_utc, v, flag)?;
            }
            "--allow-temp-for-test" => {
                git_guard = GitRepoKeyGuard::AllowTempForTest;
            }
            unknown => {
                return Err(SignerError::new(
                    E_SIGNER_CLI_ARGS,
                    format!("unknown flag `{unknown}` for `sign-dossier`"),
                ));
            }
        }
        i = i.saturating_add(1);
    }

    Ok(Command::SignDossier {
        key_dir: require_arg(key_dir, "--key-dir")?,
        dossier: require_arg(dossier, "--dossier")?,
        out_approval: require_arg(out_approval, "--out-approval")?,
        approved_by,
        approved_at_utc,
        git_guard,
    })
}

fn parse_verify_approval(args: &[String]) -> Result<Command, SignerError> {
    let mut pubkey: Option<PathBuf> = None;
    let mut dossier: Option<PathBuf> = None;
    let mut approval: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--pubkey" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut pubkey, PathBuf::from(v), flag)?;
            }
            "--dossier" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut dossier, PathBuf::from(v), flag)?;
            }
            "--approval" => {
                let v = take_next_value(args, &mut i, flag)?;
                set_once(&mut approval, PathBuf::from(v), flag)?;
            }
            unknown => {
                return Err(SignerError::new(
                    E_SIGNER_CLI_ARGS,
                    format!("unknown flag `{unknown}` for `verify-approval`"),
                ));
            }
        }
        i = i.saturating_add(1);
    }

    Ok(Command::VerifyApproval {
        pubkey: require_arg(pubkey, "--pubkey")?,
        dossier: require_arg(dossier, "--dossier")?,
        approval: require_arg(approval, "--approval")?,
    })
}

/// Execute a parsed [`Command`] and return JSON output on success.
pub fn execute(cmd: Command) -> Result<serde_json::Value, SignerError> {
    match cmd {
        Command::Init {
            key_dir,
            height,
            owner,
            out_pubkey,
            git_guard,
        } => {
            let exported = init_hss_key(&key_dir, height, &owner, &out_pubkey, git_guard)?;
            serde_json::to_value(&exported)
                .map_err(|e| SignerError::new(E_SIGNER_CLI_ARGS, format!("encode output: {e}")))
        }
        Command::SignDossier {
            key_dir,
            dossier,
            out_approval,
            approved_by,
            approved_at_utc,
            git_guard,
        } => {
            let approval = sign_dossier(
                &key_dir,
                &dossier,
                &out_approval,
                approved_by.as_deref(),
                approved_at_utc.as_deref(),
                git_guard,
            )?;
            serde_json::to_value(&approval)
                .map_err(|e| SignerError::new(E_SIGNER_CLI_ARGS, format!("encode output: {e}")))
        }
        Command::VerifyApproval {
            pubkey,
            dossier,
            approval,
        } => {
            let report = verify_dossier_approval(&pubkey, &dossier, &approval)?;
            serde_json::to_value(&report)
                .map_err(|e| SignerError::new(E_SIGNER_CLI_ARGS, format!("encode output: {e}")))
        }
    }
}

/// Binary entry point reading `std::env::args()`.
pub fn run_main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match parse_args(&args).and_then(execute) {
        Ok(val) => {
            if let Ok(pretty) = serde_json::to_string_pretty(&val) {
                println!("{pretty}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            let err_json = serde_json::json!({
                "ok": false,
                "error_code": err.code,
                "message": err.message,
            });
            eprintln!("{err_json}");
            ExitCode::FAILURE
        }
    }
}
