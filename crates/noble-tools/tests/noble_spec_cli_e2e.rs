#![forbid(unsafe_code)]
//! End-to-end integration tests for `noble spec` agent-onboarding CLI.

use std::path::PathBuf;
use std::process::Command;

use noble_tools::spec_guide::{
    parse_spec_cli_args, render_spec_guide_json, render_spec_guide_text, SpecCliAction,
    SpecGuideFormat, SpecGuideSection, E_NOBLE_SPEC_INVALID_SECTION, E_NOBLE_SPEC_USAGE,
    SPEC_GUIDE_SCHEMA_V1,
};
use serde_json::Value;

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

#[test]
fn noble_spec_default_text_covers_all_sections_prompt_and_cheatsheet() {
    let output = Command::new(noble_bin())
        .arg("spec")
        .output()
        .expect("run `noble spec`");

    assert!(
        output.status.success(),
        "expected exit 0, got {:?}; stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("valid utf-8 stdout");
    assert!(stdout.contains(SPEC_GUIDE_SCHEMA_V1));
    assert!(stdout.contains("execution_admitted=false"));
    assert!(stdout.contains("[nssa]"));
    assert!(stdout.contains("[identity]"));
    assert!(stdout.contains("[npkg]"));
    assert!(stdout.contains("[ratchets]"));
    assert!(stdout.contains("[dst]"));
    assert!(stdout.contains("READY-TO-COPY AGENT ONBOARDING PROMPT"));
    assert!(stdout.contains("CANONICAL COMMAND CHEAT SHEET"));
    assert!(stdout.contains("NPKG\\x03\\x00\\x00\\x00"));
    assert!(stdout.contains("DeltaCodeBinding"));
    assert!(stdout.contains("SealPermit"));
    assert!(stdout.contains("IcacheFlushWitness"));
    assert!(stdout.contains("noble-dst-ctl preflight-dst"));
    assert!(stdout.contains("workflows/noble-chaoscontrol-dst.ncl"));
    assert!(stdout.contains("cargo xtask check-tcb-hygiene"));
    assert!(stdout.contains("cargo xtask ratchet-scorecard"));
}

#[test]
fn noble_spec_json_emits_frozen_schema_and_all_five_sections() {
    let output = Command::new(noble_bin())
        .args(["spec", "--json"])
        .output()
        .expect("run `noble spec --json`");

    assert!(
        output.status.success(),
        "expected exit 0, got {:?}; stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: Value =
        serde_json::from_slice(&output.stdout).expect("stdout must be valid JSON");
    assert_eq!(parsed["schema"], SPEC_GUIDE_SCHEMA_V1);
    assert_eq!(parsed["tool"], "noble");
    assert_eq!(parsed["section"], "all");
    assert_eq!(parsed["execution_admitted"], false);

    let sections = parsed["sections"]
        .as_array()
        .expect("sections must be an array");
    let ids: Vec<&str> = sections
        .iter()
        .map(|s| s["id"].as_str().expect("section id string"))
        .collect();
    assert_eq!(ids, vec!["nssa", "identity", "npkg", "ratchets", "dst"]);

    let prompt = parsed["agent_onboarding_prompt"]
        .as_str()
        .expect("agent_onboarding_prompt string");
    assert!(prompt.contains("Noble SSA (.nssa)"));
    assert!(prompt.contains("DeltaCodeBinding"));

    let cheatsheet = parsed["command_cheat_sheet"]
        .as_array()
        .expect("command_cheat_sheet array");
    assert!(cheatsheet.len() >= 8);
}

#[test]
fn noble_spec_section_npkg_json_returns_exact_npkg_details() {
    let output = Command::new(noble_bin())
        .args(["spec", "--section", "npkg", "--json"])
        .output()
        .expect("run `noble spec --section npkg --json`");

    assert!(
        output.status.success(),
        "expected exit 0, got {:?}; stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: Value =
        serde_json::from_slice(&output.stdout).expect("stdout must be valid JSON");
    assert_eq!(parsed["schema"], SPEC_GUIDE_SCHEMA_V1);
    assert_eq!(parsed["section"], "npkg");
    assert_eq!(parsed["execution_admitted"], false);

    let sections = parsed["sections"]
        .as_array()
        .expect("sections array");
    assert_eq!(sections.len(), 1);
    let npkg = &sections[0];
    assert_eq!(npkg["id"], "npkg");
    let blob = serde_json::to_string(npkg).expect("serialize section");
    assert!(blob.contains("NPKG\\\\x03\\\\x00\\\\x00\\\\x00"));
    assert!(blob.contains("NLD1"));
    assert!(blob.contains("NPTB"));
    assert!(blob.contains("DeltaCodeBinding"));
    assert!(blob.contains("SealPermit"));
    assert!(blob.contains("IcacheFlushWitness"));
    assert!(blob.contains("LMS/HSS"));
}

#[test]
fn noble_spec_every_valid_section_renders_cleanly_in_text_and_json() {
    for raw in ["all", "nssa", "identity", "npkg", "ratchets", "dst"] {
        let eq_flag = format!("--section={raw}");
        let json_out = Command::new(noble_bin())
            .args(["spec", &eq_flag, "--json"])
            .output()
            .expect("run `noble spec --section=<x> --json`");
        assert!(json_out.status.success(), "section={raw} json failed");
        let parsed: Value = serde_json::from_slice(&json_out.stdout).expect("valid json");
        assert_eq!(parsed["schema"], SPEC_GUIDE_SCHEMA_V1);
        assert_eq!(parsed["section"], raw);
        let expected_len = if raw == "all" { 5 } else { 1 };
        assert_eq!(
            parsed["sections"].as_array().expect("sections array").len(),
            expected_len
        );

        let text_out = Command::new(noble_bin())
            .args(["spec", "--section", raw])
            .output()
            .expect("run `noble spec --section <x>`");
        assert!(text_out.status.success(), "section={raw} text failed");
        let text = String::from_utf8(text_out.stdout).expect("utf-8");
        assert!(text.contains(&format!("section={raw}")));
    }
}

#[test]
fn noble_spec_help_and_usage_advertise_spec_subcommand() {
    let spec_help = Command::new(noble_bin())
        .args(["spec", "--help"])
        .output()
        .expect("run `noble spec --help`");
    assert!(spec_help.status.success());
    let help_stdout = String::from_utf8(spec_help.stdout).expect("utf-8");
    assert!(help_stdout.contains("usage: noble spec [--json] [--section"));

    let top_help = Command::new(noble_bin())
        .arg("--help")
        .output()
        .expect("run `noble --help`");
    assert!(top_help.status.success());
    let top_stderr = String::from_utf8(top_help.stderr).expect("utf-8");
    assert!(top_stderr.contains("spec [--json] [--section <all|nssa|identity|npkg|ratchets|dst>]"));
}

#[test]
fn noble_spec_invalid_section_and_bad_args_fail_closed() {
    for bad_args in [
        vec!["spec", "--section", "bogus"],
        vec!["spec", "--section=bogus", "--json"],
    ] {
        let out = Command::new(noble_bin())
            .args(&bad_args)
            .output()
            .expect("run `noble spec` invalid section");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit code 2 for {:?}",
            bad_args
        );
        assert!(out.stdout.is_empty(), "fail-closed error must not emit stdout");
        let stderr = String::from_utf8(out.stderr).expect("utf-8 stderr");
        assert!(stderr.contains(E_NOBLE_SPEC_INVALID_SECTION));
    }

    for bad_usage in [
        vec!["spec", "--section"],
        vec!["spec", "--section="],
        vec!["spec", "--section", "nssa", "--section", "dst"],
        vec!["spec", "--unknown-flag"],
    ] {
        let out = Command::new(noble_bin())
            .args(&bad_usage)
            .output()
            .expect("run `noble spec` bad usage");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit code 2 for {:?}",
            bad_usage
        );
        assert!(out.stdout.is_empty(), "usage error must not emit stdout");
        let stderr = String::from_utf8(out.stderr).expect("utf-8 stderr");
        assert!(stderr.contains(E_NOBLE_SPEC_USAGE));
    }
}

#[test]
fn spec_guide_library_api_matches_cli_contract() {
    assert_eq!(SpecGuideSection::parse("dst"), Ok(SpecGuideSection::Dst));
    assert!(SpecGuideSection::parse("nope").is_err());

    let parsed = parse_spec_cli_args(&[
        "--section".to_string(),
        "ratchets".to_string(),
        "--json".to_string(),
    ])
    .expect("parse valid args");
    assert_eq!(
        parsed,
        SpecCliAction::Render {
            section: SpecGuideSection::Ratchets,
            format: SpecGuideFormat::Json,
        }
    );

    let dst_json = render_spec_guide_json(SpecGuideSection::Dst);
    assert_eq!(dst_json["schema"], SPEC_GUIDE_SCHEMA_V1);
    let dst_section = &dst_json["sections"][0];
    assert_eq!(dst_section["id"], "dst");
    let dst_boundary = dst_section["honest_boundary"]
        .as_str()
        .expect("honest_boundary string");
    assert!(dst_boundary.contains("OUTSIDE NOBLE TCB"));
    assert!(dst_boundary.contains("NEVER replace"));

    let nssa_text = render_spec_guide_text(SpecGuideSection::Nssa);
    assert!(nssa_text.contains("fn bytes_eq"));
    assert!(nssa_text.contains("ZERO tracing GC"));
}
