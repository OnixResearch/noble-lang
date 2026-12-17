#![forbid(unsafe_code)]
//! Strict CLI argument parsers for `ceremony-init`, `ceremony-delegate`,
//! `ceremony-sign-artifact`, and `ceremony-verify`.

use std::path::PathBuf;

use noble_verify_core::pqc_lms::LmsTreeHeight;

use crate::ceremony::{
    CeremonyDelegateRequest, CeremonyInitRequest, CeremonySignArtifactRequest,
    CeremonyVerifyRequest, DelegateSource,
};
use crate::hss_signer::{GitRepoKeyGuard, SignerError, E_SIGNER_CLI_ARGS};

fn take_val(args: &[String], idx: &mut usize, flag: &str) -> Result<String, SignerError> {
    let next = idx.saturating_add(1);
    let val = args.get(next).ok_or_else(|| {
        SignerError::new(E_SIGNER_CLI_ARGS, format!("flag `{flag}` requires a value"))
    })?;
    *idx = next;
    Ok(val.clone())
}

fn set_once<T>(slot: &mut Option<T>, val: T, flag: &str) -> Result<(), SignerError> {
    if slot.is_some() {
        return Err(SignerError::new(E_SIGNER_CLI_ARGS, format!("duplicate flag `{flag}`")));
    }
    *slot = Some(val);
    Ok(())
}

fn req_flag<T>(slot: Option<T>, flag: &str) -> Result<T, SignerError> {
    slot.ok_or_else(|| SignerError::new(E_SIGNER_CLI_ARGS, format!("missing required flag `{flag}`")))
}

fn parse_height(v: &str, flag: &str) -> Result<LmsTreeHeight, SignerError> {
    match v {
        "5" => Ok(LmsTreeHeight::H5),
        "10" => Ok(LmsTreeHeight::H10),
        other => Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            format!("invalid {flag} `{other}`; expected `5` or `10`"),
        )),
    }
}

fn parse_u32_flag(v: &str, flag: &str) -> Result<u32, SignerError> {
    v.parse::<u32>().map_err(|e| {
        SignerError::new(E_SIGNER_CLI_ARGS, format!("invalid u32 for {flag} `{v}`: {e}"))
    })
}

pub fn parse_ceremony_init(args: &[String]) -> Result<CeremonyInitRequest, SignerError> {
    let mut root_dir = None;
    let mut height = None;
    let mut owner = None;
    let mut ceremony_id = None;
    let mut out_root_pubkey = None;
    let mut out_transcript = None;
    let mut git_guard = GitRepoKeyGuard::EnforceOutsideGit;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--root-dir" => set_once(&mut root_dir, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--height" => set_once(&mut height, parse_height(&take_val(args, &mut i, flag)?, flag)?, flag)?,
            "--owner" => set_once(&mut owner, take_val(args, &mut i, flag)?, flag)?,
            "--ceremony-id" => set_once(&mut ceremony_id, take_val(args, &mut i, flag)?, flag)?,
            "--out-root-pubkey" => set_once(&mut out_root_pubkey, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--out-transcript" => set_once(&mut out_transcript, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--allow-temp-for-test" => git_guard = GitRepoKeyGuard::AllowTempForTest,
            other => return Err(SignerError::new(E_SIGNER_CLI_ARGS, format!("unknown flag `{other}` for `ceremony-init`"))),
        }
        i = i.saturating_add(1);
    }

    Ok(CeremonyInitRequest {
        root_dir: req_flag(root_dir, "--root-dir")?,
        height: height.unwrap_or(LmsTreeHeight::H10),
        owner: req_flag(owner, "--owner")?,
        ceremony_id: req_flag(ceremony_id, "--ceremony-id")?,
        out_root_pubkey: req_flag(out_root_pubkey, "--out-root-pubkey")?,
        out_transcript: req_flag(out_transcript, "--out-transcript")?,
        git_guard,
    })
}

pub fn parse_ceremony_delegate(args: &[String]) -> Result<CeremonyDelegateRequest, SignerError> {
    let mut root_dir = None;
    let mut delegate_pubkey = None;
    let mut generate_delegate_dir = None;
    let mut delegate_id = None;
    let mut delegate_height = None;
    let mut out_delegate_pubkey = None;
    let mut out_delegation = None;
    let mut expected_leaf_index = None;
    let mut git_guard = GitRepoKeyGuard::EnforceOutsideGit;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--root-dir" => set_once(&mut root_dir, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--delegate-pubkey" => set_once(&mut delegate_pubkey, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--generate-delegate-dir" => set_once(&mut generate_delegate_dir, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--delegate-id" => set_once(&mut delegate_id, take_val(args, &mut i, flag)?, flag)?,
            "--delegate-height" => set_once(&mut delegate_height, parse_height(&take_val(args, &mut i, flag)?, flag)?, flag)?,
            "--out-delegate-pubkey" => set_once(&mut out_delegate_pubkey, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--out-delegation" => set_once(&mut out_delegation, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--expected-leaf-index" => set_once(&mut expected_leaf_index, parse_u32_flag(&take_val(args, &mut i, flag)?, flag)?, flag)?,
            "--allow-temp-for-test" => git_guard = GitRepoKeyGuard::AllowTempForTest,
            other => return Err(SignerError::new(E_SIGNER_CLI_ARGS, format!("unknown flag `{other}` for `ceremony-delegate`"))),
        }
        i = i.saturating_add(1);
    }

    let delegate_source = match (delegate_pubkey, generate_delegate_dir) {
        (Some(p), None) => DelegateSource::ExistingPubkey(p),
        (None, Some(dir)) => DelegateSource::GenerateNew {
            delegate_dir: dir,
            delegate_id: req_flag(delegate_id, "--delegate-id")?,
            delegate_height: delegate_height.unwrap_or(LmsTreeHeight::H10),
            out_delegate_pubkey: req_flag(out_delegate_pubkey, "--out-delegate-pubkey")?,
        },
        (Some(_), Some(_)) => {
            return Err(SignerError::new(
                E_SIGNER_CLI_ARGS,
                "pass either --delegate-pubkey or --generate-delegate-dir, not both",
            ));
        }
        (None, None) => {
            return Err(SignerError::new(
                E_SIGNER_CLI_ARGS,
                "must pass either --delegate-pubkey or --generate-delegate-dir",
            ));
        }
    };

    Ok(CeremonyDelegateRequest {
        root_dir: req_flag(root_dir, "--root-dir")?,
        delegate_source,
        out_delegation: req_flag(out_delegation, "--out-delegation")?,
        expected_leaf_index,
        git_guard,
    })
}

pub fn parse_ceremony_sign_artifact(args: &[String]) -> Result<CeremonySignArtifactRequest, SignerError> {
    let mut delegate_dir = None;
    let mut delegation_path = None;
    let mut artifact_path = None;
    let mut artifact_label = None;
    let mut out_signature = None;
    let mut expected_leaf_index = None;
    let mut git_guard = GitRepoKeyGuard::EnforceOutsideGit;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--delegate-dir" => set_once(&mut delegate_dir, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--delegation" => set_once(&mut delegation_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--artifact" => set_once(&mut artifact_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--label" => set_once(&mut artifact_label, take_val(args, &mut i, flag)?, flag)?,
            "--out-signature" => set_once(&mut out_signature, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--expected-leaf-index" => set_once(&mut expected_leaf_index, parse_u32_flag(&take_val(args, &mut i, flag)?, flag)?, flag)?,
            "--allow-temp-for-test" => git_guard = GitRepoKeyGuard::AllowTempForTest,
            other => return Err(SignerError::new(E_SIGNER_CLI_ARGS, format!("unknown flag `{other}` for `ceremony-sign-artifact`"))),
        }
        i = i.saturating_add(1);
    }

    Ok(CeremonySignArtifactRequest {
        delegate_dir: req_flag(delegate_dir, "--delegate-dir")?,
        delegation_path: req_flag(delegation_path, "--delegation")?,
        artifact_path: req_flag(artifact_path, "--artifact")?,
        artifact_label: req_flag(artifact_label, "--label")?,
        out_signature: req_flag(out_signature, "--out-signature")?,
        expected_leaf_index,
        git_guard,
    })
}

pub fn parse_ceremony_verify(args: &[String]) -> Result<CeremonyVerifyRequest, SignerError> {
    let mut root_pubkey_path = None;
    let mut expected_root_blake3 = None;
    let mut delegation_path = None;
    let mut artifact_sig_path = None;
    let mut artifact_path = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--root-pubkey" => set_once(&mut root_pubkey_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--expected-root-blake3" => set_once(&mut expected_root_blake3, take_val(args, &mut i, flag)?, flag)?,
            "--delegation" => set_once(&mut delegation_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--artifact-sig" => set_once(&mut artifact_sig_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            "--artifact" => set_once(&mut artifact_path, PathBuf::from(take_val(args, &mut i, flag)?), flag)?,
            other => return Err(SignerError::new(E_SIGNER_CLI_ARGS, format!("unknown flag `{other}` for `ceremony-verify`"))),
        }
        i = i.saturating_add(1);
    }

    Ok(CeremonyVerifyRequest {
        root_pubkey_path: req_flag(root_pubkey_path, "--root-pubkey")?,
        expected_root_blake3: req_flag(expected_root_blake3, "--expected-root-blake3")?,
        delegation_path: req_flag(delegation_path, "--delegation")?,
        artifact_sig_path,
        artifact_path,
    })
}
