#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::process::Command;

use xtask::hooks::{
    enclosing_crate_rel, is_audited_os_shell_crate, is_offline_check_only_crate,
    is_verus_protected_crate, lattice_hook_block, merge_hook_block, parse_dry_run_action_count,
    parse_fixpoint_json, parse_scorecard_json, render_lattice_only_hook,
    resolve_fixpoint_mode_from_env, select_verified_fixpoint_stage_paths, unstaged_files_in_scope,
    FixpointHookMode, FixpointStatus, LATTICE_BEGIN_MARKER, LATTICE_END_MARKER,
    LEGACY_VEIN_BEGIN_MARKER, LEGACY_VEIN_END_MARKER, LEGACY_VEIN_FIXPOINT_BEGIN_MARKER,
    LEGACY_VEIN_FIXPOINT_END_MARKER, PRE_COMMIT_WORKFLOW_REL,
};
use xtask::hygiene::{is_verus_ghost_unit_proof_file, measure_file_tcb_integrity};
use xtask::util::repo_root;

#[test]
fn render_lattice_only_hook_is_idempotent_and_strips_legacy_vein_blocks() {
    let legacy = format!(
        "#!/bin/sh\nset -eu\n\n{}\n\n{LEGACY_VEIN_FIXPOINT_BEGIN_MARKER}\nvein pre-commit\n{LEGACY_VEIN_FIXPOINT_END_MARKER}\n\n{LEGACY_VEIN_BEGIN_MARKER}\nvein pre-commit\n{LEGACY_VEIN_END_MARKER}\n",
        lattice_hook_block()
    );
    let rendered = render_lattice_only_hook(Some(&legacy));
    assert!(rendered.starts_with("#!/bin/sh\nset -eu\n"));
    assert!(rendered.contains(LATTICE_BEGIN_MARKER));
    assert!(rendered.contains("lattice pre-commit --fix || exit $?"));
    assert!(!rendered.contains(LEGACY_VEIN_FIXPOINT_BEGIN_MARKER));
    assert!(!rendered.contains(LEGACY_VEIN_BEGIN_MARKER));
    assert!(!rendered.contains("/home/"));

    let reapplied = render_lattice_only_hook(Some(&rendered));
    assert_eq!(rendered, reapplied);
    assert_eq!(reapplied.matches(LATTICE_BEGIN_MARKER).count(), 1);

    let root = repo_root().expect("repo_root");
    assert!(
        root.join(PRE_COMMIT_WORKFLOW_REL).is_file(),
        "workflows/pre-commit.ncl must exist"
    );
}

#[test]
fn merge_hook_block_inserts_before_trailing_exit_zero_and_handles_stray_end_marker() {
    let existing = "#!/bin/sh\nset -eu\necho custom\nexit 0\n";
    let merged = merge_hook_block(
        Some(existing),
        LATTICE_BEGIN_MARKER,
        LATTICE_END_MARKER,
        &lattice_hook_block(),
    );
    let lattice_pos = merged.find(LATTICE_BEGIN_MARKER);
    let exit_pos = merged.rfind("\nexit 0");
    assert!(lattice_pos.is_some());
    assert!(exit_pos.is_some());
    assert!(lattice_pos < exit_pos);

    let with_stray_end = format!(
        "#!/bin/sh\nset -eu\n{LATTICE_END_MARKER}\n\n{LATTICE_BEGIN_MARKER}\nold body\n{LATTICE_END_MARKER}\necho tail\n"
    );
    let replaced = merge_hook_block(
        Some(&with_stray_end),
        LATTICE_BEGIN_MARKER,
        LATTICE_END_MARKER,
        &lattice_hook_block(),
    );
    assert_eq!(replaced.matches(LATTICE_BEGIN_MARKER).count(), 1);
    assert!(!replaced.contains("old body"));
    assert!(replaced.contains("lattice pre-commit --fix || exit $?"));
    assert!(replaced.contains("echo tail"));
}

#[test]
fn resolve_fixpoint_mode_honors_lattice_pre_commit_fix_and_override() {
    assert_eq!(
        resolve_fixpoint_mode_from_env(None, Some("1")),
        Ok(FixpointHookMode::Apply)
    );
    assert_eq!(
        resolve_fixpoint_mode_from_env(None, Some("0")),
        Ok(FixpointHookMode::CheckOnly)
    );
    assert_eq!(
        resolve_fixpoint_mode_from_env(None, None),
        Ok(FixpointHookMode::Apply)
    );
    assert_eq!(
        resolve_fixpoint_mode_from_env(Some("check"), Some("1")),
        Ok(FixpointHookMode::CheckOnly)
    );
    assert_eq!(
        resolve_fixpoint_mode_from_env(Some("apply"), Some("0")),
        Ok(FixpointHookMode::Apply)
    );
    assert!(resolve_fixpoint_mode_from_env(None, Some("maybe")).is_err());
    assert!(resolve_fixpoint_mode_from_env(Some("bogus"), None).is_err());
}

#[test]
fn enclosing_crate_rel_skips_virtual_workspace_and_protects_tcb_and_shell_crates() {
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
    // Virtual workspace manifest `tools/Cargo.toml` (no `[package]`) must be skipped.
    assert_eq!(enclosing_crate_rel(&root, "tools/stray_probe.rs"), None);

    assert!(is_verus_protected_crate("crates/noble-pcc-elf-core"));
    assert!(is_verus_protected_crate("tools/noble-pcc-self"));
    assert!(!is_verus_protected_crate("xtask"));
    assert!(is_audited_os_shell_crate("crates/noble-os-port"));
    assert!(is_audited_os_shell_crate("tools/noble-verify-abi"));
    assert!(!is_audited_os_shell_crate("xtask"));
    assert!(is_offline_check_only_crate("tools/noble-chaoscontrol-dst"));
    assert!(!is_offline_check_only_crate("xtask"));
}

#[test]
fn parse_fixpoint_status_enum_and_json_scorecard_and_stage_path_filtering() {
    let fp_json = r#"{
        "fixpoint_status": "converged",
        "passes_executed": 2,
        "total_plans_applied": 1,
        "total_plans_rolled_back": 0,
        "initial_non_ws_bytes": 1000,
        "final_non_ws_bytes": 920,
        "plan": {
            "actions": [
                {
                    "id": "p1-act1",
                    "edits": [
                        { "repo": "xtask", "path": "src/hooks.rs" }
                    ]
                }
            ]
        },
        "outcomes": [
            { "id": "p1-act1", "status": "applied", "verified": true }
        ]
    }"#;
    let fp = parse_fixpoint_json(fp_json).expect("valid fixpoint json");
    assert_eq!(fp.status, FixpointStatus::Converged);
    assert_eq!(fp.passes_executed, 2);
    assert_eq!(fp.total_plans_applied, 1);
    assert_eq!(fp.total_plans_rolled_back, 0);
    assert_eq!(fp.initial_non_ws_bytes, 1000);
    assert_eq!(fp.final_non_ws_bytes, 920);
    assert!(fp.applied_edit_paths.contains("src/hooks.rs"));

    assert_eq!(
        FixpointStatus::parse("all_remaining_blocked"),
        Ok(FixpointStatus::AllRemainingBlocked)
    );
    assert_eq!(
        FixpointStatus::parse("max_passes_reached"),
        Ok(FixpointStatus::MaxPassesReached)
    );
    assert!(FixpointStatus::parse("partial").is_err());

    let selected = select_verified_fixpoint_stage_paths(
        "xtask",
        &["xtask/src/hooks.rs".to_string()],
        &fp.applied_edit_paths,
    )
    .expect("verified path selected");
    assert_eq!(selected, vec!["xtask/src/hooks.rs".to_string()]);

    assert!(select_verified_fixpoint_stage_paths(
        "xtask",
        &["xtask/notes.txt".to_string()],
        &fp.applied_edit_paths,
    )
    .is_err());
    assert!(select_verified_fixpoint_stage_paths(
        "xtask",
        &["xtask/src/other.rs".to_string()],
        &fp.applied_edit_paths,
    )
    .is_err());
    let mut bad_edits = BTreeSet::new();
    bad_edits.insert("../outside.rs".to_string());
    assert!(select_verified_fixpoint_stage_paths("xtask", &[], &bad_edits).is_err());

    let dry_json = r#"{"mode":"dry-run","plan":{"actions":[{"kind":"same-file"}]}}"#;
    assert_eq!(parse_dry_run_action_count(dry_json), Ok(1));

    let sc_json = r#"{
        "total_matches": 0,
        "total_clusters": 10,
        "total_type_clusters": 0,
        "non_ws_bytes": 1000,
        "max_code_line_length_observed": 120,
        "line_packing_violations": 0,
        "ratchet_passed": true
    }"#;
    let sc = parse_scorecard_json(sc_json).expect("valid scorecard json");
    assert_eq!(sc.line_packing_violations, 0);
    assert_eq!(sc.max_code_line_length_observed, 120);
    assert!(sc.ratchet_passed);
    assert!(parse_scorecard_json(
        r#"{"line_packing_violations":0,"max_code_line_length_observed":10,"ratchet_passed":null}"#
    )
    .is_err());

    // R2-P3-2: applied outcome with `verified: false` or missing `verified` must fail closed.
    let unverified_fp_json = r#"{
        "fixpoint_status": "converged",
        "passes_executed": 1,
        "total_plans_applied": 1,
        "total_plans_rolled_back": 0,
        "initial_non_ws_bytes": 1000,
        "final_non_ws_bytes": 950,
        "plan": {
            "actions": [
                { "id": "p1-act1", "edits": [{ "repo": "xtask", "path": "src/hooks.rs" }] }
            ]
        },
        "outcomes": [
            { "id": "p1-act1", "status": "applied", "verified": false }
        ]
    }"#;
    assert!(
        parse_fixpoint_json(unverified_fp_json).is_err(),
        "applied outcome with verified=false must be rejected"
    );

    let missing_verified_fp_json = r#"{
        "fixpoint_status": "converged",
        "passes_executed": 1,
        "total_plans_applied": 1,
        "total_plans_rolled_back": 0,
        "initial_non_ws_bytes": 1000,
        "final_non_ws_bytes": 950,
        "plan": {
            "actions": [
                { "id": "p1-act1", "edits": [{ "repo": "xtask", "path": "src/hooks.rs" }] }
            ]
        },
        "outcomes": [
            { "id": "p1-act1", "status": "applied" }
        ]
    }"#;
    assert!(
        parse_fixpoint_json(missing_verified_fp_json).is_err(),
        "applied outcome without verified=true must be rejected"
    );
}

#[test]
fn unstaged_files_in_scope_detects_both_modified_and_untracked_files() {
    let dir =
        std::env::temp_dir().join(format!("noble-hooks-untracked-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("crate_a/src")).expect("mkdir");

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .arg("-C")
            .arg(&dir)
            .args(args)
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    fs::write(dir.join("crate_a/src/lib.rs"), "pub fn a() -> u32 { 1 }\n").expect("write");
    run_git(&["add", "crate_a/src/lib.rs"]);
    run_git(&["commit", "-q", "-m", "init"]);

    assert!(unstaged_files_in_scope(&dir, "crate_a")
        .expect("clean")
        .is_empty());

    fs::write(dir.join("crate_a/src/untracked.rs"), "pub fn b() {}\n").expect("write untracked");
    let dirty = unstaged_files_in_scope(&dir, "crate_a").expect("dirty");
    assert_eq!(dirty, vec!["crate_a/src/untracked.rs".to_string()]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn gate10_integrity_catches_literal_line_packing_and_multi_statement_lines() {
    let long_lit_ok = format!("let msg = \"{}\";\n", "x".repeat(220));
    let (_, viol_ok, max_ok) = measure_file_tcb_integrity(&long_lit_ok);
    assert_eq!(viol_ok, 0, "pure long string literal must remain allowed");
    assert!(max_ok <= 32, "collapsed code length was {max_ok}");

    let packed_with_lit = format!("let a = \"x\"; let b = {};\n", "1 + ".repeat(50) + "0");
    let (_, viol_packed, max_packed) = measure_file_tcb_integrity(&packed_with_lit);
    assert!(
        viol_packed >= 1,
        "code packed alongside a literal must be caught"
    );
    assert!(max_packed > 160);

    let multi_stmt = "let a = 1; let b = 2;\n";
    let (_, viol_semi, _) = measure_file_tcb_integrity(multi_stmt);
    assert_eq!(
        viol_semi, 1,
        "multiple semicolon-terminated statements on one line must fail"
    );

    let array_ok = "let buf: [u8; 32] = [0u8; 32];\n";
    let (_, viol_arr, _) = measure_file_tcb_integrity(array_ok);
    assert_eq!(
        viol_arr, 0,
        "array repeat/type semicolons inside [...] must not false-positive"
    );

    // R2-P1-1: #[doc = ""] same-line bypass must mask ONLY the doc attribute, not trailing code.
    let doc_bypass = "#[doc = \"\"] pub fn a() { let x = 1; let y = 2; } pub fn b() {}\n";
    let (nw_doc, viol_doc, _) = measure_file_tcb_integrity(doc_bypass);
    assert!(
        viol_doc >= 1,
        "#[doc = \"\"] prefix must not bypass line-packing detection"
    );
    assert!(
        nw_doc > 0,
        "code following #[doc = \"\"] on the same line must count non_ws_bytes"
    );

    let standalone_doc = format!("#[doc = \"{}\"]\n", "d".repeat(220));
    let (nw_sdoc, viol_sdoc, _) = measure_file_tcb_integrity(&standalone_doc);
    assert_eq!(nw_sdoc, 0, "standalone #[doc = \"...\"] has 0 code bytes");
    assert_eq!(viol_sdoc, 0, "standalone #[doc = \"...\"] must not fail");

    let multiline_doc_bypass =
        "#[doc = \"line1\nline2\"] pub fn a() { let x = 1; let y = 2; } pub fn b() {}\n";
    let (nw_mdoc, viol_mdoc, _) = measure_file_tcb_integrity(multiline_doc_bypass);
    assert!(nw_mdoc > 0, "code after multi-line #[doc] close must count");
    assert!(
        viol_mdoc >= 1,
        "packed code after multi-line #[doc] close must fail"
    );

    // R2-P2-2: is_single_line_mod_reexport must reject arbitrary code before `pub mod`.
    let mod_bypass = "const A:u8=1;const B:u8=2;pub mod m; pub use m::*;\n";
    let (_, viol_mod_bypass, _) = measure_file_tcb_integrity(mod_bypass);
    assert!(
        viol_mod_bypass >= 1,
        "prefix statements before `pub mod m; pub use m::*;` must be caught"
    );
    let mod_attr_ok = "#[cfg(verus_keep_ghost)] pub mod m; pub use m::*;\n";
    let (_, viol_mod_ok, _) = measure_file_tcb_integrity(mod_attr_ok);
    assert_eq!(
        viol_mod_ok, 0,
        "attribute-prefixed `pub mod m; pub use m::*;` remains allowed"
    );

    // R2-P3-1: block statements nested inside `[...]` must still count `;`.
    let nested_block_in_array = "let _ = [{ a(); b(); c(); d(); 0 }];\n";
    let (_, viol_nested, _) = measure_file_tcb_integrity(nested_block_in_array);
    assert!(
        viol_nested >= 1,
        "block statements inside `[{{ ... }}]` must be caught by delimiter stack"
    );
}

#[test]
fn gate10_verus_ghost_unit_proof_allowance_is_strictly_scoped_and_fail_closed() {
    let root = repo_root().expect("repo_root");

    // Genuine #[cfg(verus_keep_ghost)] Verus witness modules in VERUS_VERIFIED_TCB_CRATE_SRC_DIRS pass.
    for rel in [
        "crates/noble-pcc-core/src/unit_proofs_elf.rs",
        "crates/noble-pcc-core/src/unit_proofs_pcc.rs",
        "crates/noble-pcc-core/src/unit_proofs_pvh.rs",
    ] {
        let full = root.join(rel);
        let src = fs::read_to_string(&full).expect("read real unit_proofs file");
        assert!(
            is_verus_ghost_unit_proof_file(&root, "crates/noble-pcc-core/src", &full, &src),
            "expected real Verus ghost unit-proof module {rel} to qualify"
        );
    }

    // Non-Verus audited facade dir (`tools/noble-pcc-self/src`) must NEVER qualify.
    let fake_self_path = root.join("tools/noble-pcc-self/src/unit_proofs_fake.rs");
    assert!(
        !is_verus_ghost_unit_proof_file(
            &root,
            "tools/noble-pcc-self/src",
            &fake_self_path,
            "verus! { proof fn p() {} }\n",
        ),
        "LINE_PACKING_AUDITED_NON_VERUS_DIRS must never qualify for max_stmt_semicolons=5"
    );

    // Un-gated `unit_proofs_unlisted.rs` in a Verus crate must NOT qualify.
    let unlisted_path = root.join("crates/noble-pcc-core/src/unit_proofs_unlisted.rs");
    assert!(
        !is_verus_ghost_unit_proof_file(
            &root,
            "crates/noble-pcc-core/src",
            &unlisted_path,
            "verus! { proof fn p() {} }\n",
        ),
        "module not declared #[cfg(verus_keep_ghost)] in lib.rs must be rejected"
    );

    // Even for a real ghost-gated path, any executable `fn` outside `verus! { ... }` must be rejected.
    let real_path = root.join("crates/noble-pcc-core/src/unit_proofs_pcc.rs");
    let mixed_exec_src = "pub fn sneaky_exec() { a(); b(); c(); }\nverus! { proof fn p() {} }\n";
    assert!(
        !is_verus_ghost_unit_proof_file(
            &root,
            "crates/noble-pcc-core/src",
            &real_path,
            mixed_exec_src,
        ),
        "fn declaration outside verus! block must fail closed"
    );
}
