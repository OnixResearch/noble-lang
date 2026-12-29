#![forbid(unsafe_code)]

use xtask::hooks::{
    enclosing_crate_rel, is_verus_protected_crate, lattice_hook_block, merge_hook_block,
    parse_dry_run_action_count, parse_fixpoint_json, parse_scorecard_output,
    vein_fixpoint_hook_block, LATTICE_BEGIN_MARKER, LATTICE_END_MARKER,
    VEIN_FIXPOINT_BEGIN_MARKER, VEIN_FIXPOINT_END_MARKER,
};
use xtask::util::repo_root;

#[test]
fn merge_hook_block_is_idempotent_and_preserves_lattice_and_vein() {
    let initial = merge_hook_block(
        None,
        LATTICE_BEGIN_MARKER,
        LATTICE_END_MARKER,
        &lattice_hook_block(),
    );
    assert!(initial.starts_with("#!/bin/sh\nset -eu\n"));
    assert!(initial.contains(LATTICE_BEGIN_MARKER));

    let with_vein = merge_hook_block(
        Some(&initial),
        VEIN_FIXPOINT_BEGIN_MARKER,
        VEIN_FIXPOINT_END_MARKER,
        &vein_fixpoint_hook_block(),
    );
    assert!(with_vein.contains(LATTICE_BEGIN_MARKER));
    assert!(with_vein.contains(VEIN_FIXPOINT_BEGIN_MARKER));
    assert!(!with_vein.contains("/home/"));

    let reapplied = merge_hook_block(
        Some(&with_vein),
        VEIN_FIXPOINT_BEGIN_MARKER,
        VEIN_FIXPOINT_END_MARKER,
        &vein_fixpoint_hook_block(),
    );
    assert_eq!(with_vein, reapplied);
    assert_eq!(reapplied.matches(VEIN_FIXPOINT_BEGIN_MARKER).count(), 1);
    assert_eq!(reapplied.matches(LATTICE_BEGIN_MARKER).count(), 1);
}

#[test]
fn merge_hook_block_inserts_before_trailing_exit_zero() {
    let existing = "#!/bin/sh\nset -eu\necho custom\nexit 0\n";
    let merged = merge_hook_block(
        Some(existing),
        VEIN_FIXPOINT_BEGIN_MARKER,
        VEIN_FIXPOINT_END_MARKER,
        &vein_fixpoint_hook_block(),
    );
    let vein_pos = merged.find(VEIN_FIXPOINT_BEGIN_MARKER);
    let exit_pos = merged.rfind("\nexit 0");
    assert!(vein_pos.is_some());
    assert!(exit_pos.is_some());
    assert!(vein_pos < exit_pos);
}

#[test]
fn enclosing_crate_rel_resolves_workspace_and_tool_crates() {
    let root = repo_root().expect("repo_root");
    assert_eq!(
        enclosing_crate_rel(&root, "xtask/src/hooks.rs").as_deref(),
        Some("xtask")
    );
    assert_eq!(
        enclosing_crate_rel(&root, "crates/noble-store-core/src/lib.rs").as_deref(),
        Some("crates/noble-store-core")
    );
    assert_eq!(
        enclosing_crate_rel(&root, "tools/noble-pack/src/main.rs").as_deref(),
        Some("tools/noble-pack")
    );
    assert!(is_verus_protected_crate("crates/noble-pcc-elf-core"));
    assert!(!is_verus_protected_crate("xtask"));
}

#[test]
fn parse_fixpoint_json_and_scorecard_verdicts() {
    let fp_json = r#"{
        "fixpoint_status": "converged",
        "passes_executed": 2,
        "total_plans_applied": 1,
        "total_plans_rolled_back": 0,
        "initial_non_ws_bytes": 1000,
        "final_non_ws_bytes": 920
    }"#;
    let fp = parse_fixpoint_json(fp_json).expect("valid fixpoint json");
    assert_eq!(fp.status, "converged");
    assert_eq!(fp.passes_executed, 2);
    assert_eq!(fp.total_plans_applied, 1);
    assert_eq!(fp.total_plans_rolled_back, 0);
    assert_eq!(fp.initial_non_ws_bytes, 1000);
    assert_eq!(fp.final_non_ws_bytes, 920);

    let dry_json = r#"{"mode":"dry-run","plan":{"actions":[{"kind":"same-file"}]}}"#;
    assert_eq!(parse_dry_run_action_count(dry_json), Ok(1));

    let sc_text = "=== VEIN SUBTRACTIVE SCORECARD ===\n\
        matches=0 clusters=10 type_clusters=0\n\
        non_ws_bytes=1000 max_code_line_length_observed=120 line_packing_violations=0\n\
        ratchet=PASS resolved_matches=0\n";
    let sc = parse_scorecard_output(sc_text).expect("valid scorecard");
    assert_eq!(sc.line_packing_violations, 0);
    assert_eq!(sc.max_code_line_length_observed, 120);
    assert!(sc.ratchet_passed);
}
