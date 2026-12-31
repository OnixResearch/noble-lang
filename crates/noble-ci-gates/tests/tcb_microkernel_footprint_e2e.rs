#![forbid(unsafe_code)]
//! E2E verification tests for Track C ("Audited Trust Footprint Compression"):
//! - Exact 3-way disjoint Verus admission micro-kernel partition (`MinimalAdmissionMicrokernelProfile`)
//! - Zero overlap, exact partition sum equality, zero unverified TCB prod LOC
//! - Presence of `cic_soundness_core.rs`, `bytearray_reflect_core.rs`, `npkg_v3_parse_core.rs`,
//!   `pcc_self_cic_core.rs`, `blake3_core.rs`, and `pqc_lms_core.rs` in the micro-kernel slice
//! - `CanonicalLeanBaseClosure` (`NobleCanonicalIsaBase`) compact transitive closure vs legacy
//!   13-module `full_transitive_import_closure` in both Rust API, `--json`, and `--markdown` CLI.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_ci_gates::find_repo_root;
use noble_ci_gates::tcb_footprint::{
    build_tcb_footprint_report, classify_microkernel_partition, count_tcb_footprint_gate_failures,
    format_tcb_footprint_markdown, has_rust_fn_definition, has_verus_markers,
    manifest_src_has_normal_dep, parse_lean_imports, MicrokernelPartitionTier,
    STANDALONE_ADMISSION_MICROKERNEL_FILES,
};
use serde_json::Value;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    find_repo_root(&manifest_dir).expect("must locate repo root")
}

fn gates_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble-ci-gates"))
}

#[test]
fn minimal_admission_microkernel_partition_is_exact_disjoint_and_zero_unverified() {
    let report = build_tcb_footprint_report(&repo_root()).expect("live TCB footprint must pass");
    let mk = &report.minimal_admission_microkernel;
    let br = &report.honest_tcb_compression_breakdown;
    let elf_core = &report
        .option_b_receipt_dependencies
        .rust_crates
        .noble_pcc_elf_core;

    assert!(mk.partition_sum_ok, "micro-kernel partition sum must hold");
    assert!(
        br.accounting_invariants_ok,
        "accounting invariants must hold"
    );
    assert_eq!(
        mk.overlap_count, 0,
        "micro-kernel partition must have zero overlap"
    );
    assert_eq!(
        mk.unverified_tcb_prod_loc, 0,
        "unverified_tcb_prod_loc MUST stay 0 across noble-pcc-elf-core"
    );

    // Exact file count partition equality
    assert_eq!(
        mk.standalone_microkernel_file_count,
        mk.microkernel_files.len()
    );
    assert_eq!(
        mk.extended_bedrock_file_count,
        mk.extended_bedrock_files.len()
    );
    assert_eq!(
        mk.orchestration_and_cli_verus_file_count,
        mk.orchestration_and_cli_files.len()
    );
    assert_eq!(
        mk.standalone_microkernel_file_count
            + mk.extended_bedrock_file_count
            + mk.orchestration_and_cli_verus_file_count,
        elf_core.file_count
    );
    assert_eq!(mk.total_userland_verus_file_count, elf_core.file_count);

    // Exact LOC partition equality
    let mk_loc_sum: usize = mk.microkernel_files.iter().map(|f| f.prod_loc).sum();
    let ext_loc_sum: usize = mk.extended_bedrock_files.iter().map(|f| f.prod_loc).sum();
    let orch_loc_sum: usize = mk
        .orchestration_and_cli_files
        .iter()
        .map(|f| f.prod_loc)
        .sum();
    assert_eq!(mk_loc_sum, mk.standalone_microkernel_prod_loc);
    assert_eq!(ext_loc_sum, mk.extended_bedrock_prod_loc);
    assert_eq!(orch_loc_sum, mk.orchestration_and_cli_verus_loc);
    assert_eq!(
        mk.standalone_microkernel_prod_loc + mk.extended_bedrock_prod_loc,
        br.minimal_admission_bedrock_loc
    );
    assert_eq!(
        mk.orchestration_and_cli_verus_loc,
        br.orchestration_and_cli_verus_loc
    );
    assert_eq!(
        mk.standalone_microkernel_prod_loc
            + mk.extended_bedrock_prod_loc
            + mk.orchestration_and_cli_verus_loc,
        elf_core.prod_loc
    );
    assert_eq!(mk.total_userland_verus_prod_loc, elf_core.prod_loc);

    // Zero pairwise set overlap across the three disjoint slices
    let mk_set: BTreeSet<&str> = mk
        .microkernel_files
        .iter()
        .map(|f| f.rel_under_src.as_str())
        .collect();
    let ext_set: BTreeSet<&str> = mk
        .extended_bedrock_files
        .iter()
        .map(|f| f.rel_under_src.as_str())
        .collect();
    let orch_set: BTreeSet<&str> = mk
        .orchestration_and_cli_files
        .iter()
        .map(|f| f.rel_under_src.as_str())
        .collect();
    assert_eq!(mk_set.intersection(&ext_set).count(), 0);
    assert_eq!(mk_set.intersection(&orch_set).count(), 0);
    assert_eq!(ext_set.intersection(&orch_set).count(), 0);

    // Key standalone micro-kernel files (including cic_soundness_core.rs) are explicitly present
    for required in [
        "blake3_core.rs",
        "pqc_lms_core.rs",
        "tcb_parsers/npkg_v3_parse_core.rs",
        "tcb_parsers/bytearray_reflect_core.rs",
        "tcb_parsers/cic_soundness_core.rs",
        "tcb_parsers/pcc_self_cic_core.rs",
    ] {
        assert!(
            mk_set.contains(required),
            "expected `{required}` in standalone admission micro-kernel slice"
        );
        assert_eq!(
            classify_microkernel_partition(required).expect("classified"),
            MicrokernelPartitionTier::StandaloneAdmissionMicrokernel
        );
    }
    assert_eq!(mk_set.len(), STANDALONE_ADMISSION_MICROKERNEL_FILES.len());

    // Fail-closed negative control on unregistered file
    let err = classify_microkernel_partition("tcb_parsers/nonexistent_shadow_core.rs")
        .expect_err("unregistered file must fail closed");
    assert!(err.contains("E_TCB_FOOTPRINT_UNCATEGORIZED_VERUS_FILE"));
}

#[test]
fn canonical_isa_base_closure_is_compact_and_exposed_in_json_and_markdown() {
    let report = build_tcb_footprint_report(&repo_root()).expect("live TCB footprint must pass");
    let can = &report.canonical_lean_base_closure;
    let lc = &report
        .option_b_receipt_dependencies
        .lean_pinned_base_closure;

    assert_eq!(can.seed_module, "NobleCanonicalIsaBase");
    assert_eq!(
        can.canonical_isa_base_closure.total_loc,
        lc.canonical_isa_base_closure.total_loc
    );
    assert_eq!(
        can.canonical_isa_base_closure.file_count,
        lc.canonical_isa_base_closure.file_count
    );
    assert!(
        can.canonical_isa_base_closure.file_count <= 6,
        "canonical multi-ISA base closure must stay compact, got {} modules",
        can.canonical_isa_base_closure.file_count
    );
    assert!(
        can.canonical_isa_base_closure.total_loc < can.legacy_full_transitive_closure_loc,
        "canonical closure ({}) must be strictly smaller than legacy closure ({})",
        can.canonical_isa_base_closure.total_loc,
        can.legacy_full_transitive_closure_loc
    );
    assert!(
        can.reduction_vs_legacy_transitive_x >= 5.0,
        "expected >= 5x Lean closure compression vs legacy 13-module closure, got {}x",
        can.reduction_vs_legacy_transitive_x
    );
    assert_eq!(
        can.loc_saved_vs_legacy_transitive,
        (can.legacy_full_transitive_closure_loc as isize)
            - (can.canonical_isa_base_closure.total_loc as isize)
    );

    let mod_names: BTreeSet<&str> = can
        .canonical_isa_base_closure
        .modules
        .iter()
        .map(|m| m.module.as_str())
        .collect();
    assert!(mod_names.contains("NobleCanonicalIsaBase"));
    assert!(mod_names.contains("NobleCanonicalX86Sem"));
    assert!(mod_names.contains("NobleByteArrayReflectSem"));

    let isa_base_mod = can
        .canonical_isa_base_closure
        .modules
        .iter()
        .find(|m| m.module == "NobleCanonicalIsaBase")
        .expect("NobleCanonicalIsaBase module present");
    assert!(
        isa_base_mod.loc < 1500,
        "NobleCanonicalIsaBase.lean must stay < 1,500 LOC, got {}",
        isa_base_mod.loc
    );

    // CLI --json verification
    let out_json = Command::new(gates_bin())
        .current_dir(repo_root())
        .args(["tcb-footprint-report", "--json"])
        .output()
        .expect("run tcb-footprint-report --json");
    assert!(
        out_json.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out_json.stdout).expect("valid JSON");
    assert_eq!(
        parsed["minimal_admission_microkernel"]["partition_sum_ok"],
        true
    );
    assert_eq!(parsed["minimal_admission_microkernel"]["overlap_count"], 0);
    assert_eq!(
        parsed["minimal_admission_microkernel"]["unverified_tcb_prod_loc"],
        0
    );
    assert_eq!(
        parsed["canonical_lean_base_closure"]["seed_module"],
        "NobleCanonicalIsaBase"
    );
    assert_eq!(
        parsed["canonical_lean_base_closure"]["canonical_isa_base_closure"]["total_loc"]
            .as_u64()
            .expect("u64"),
        can.canonical_isa_base_closure.total_loc as u64
    );

    // CLI --markdown verification
    let md = format_tcb_footprint_markdown(&report);
    assert!(md.contains("Minimal Admission Micro-Kernel Profile"));
    assert!(md.contains("standalone_admission_microkernel"));
    assert!(md.contains("cic_soundness_core"));
    assert!(md.contains("Canonical Multi-ISA Lean Base Closure (`NobleCanonicalIsaBase`)"));
    assert!(md.contains("NobleCanonicalIsaBase"));
    assert_eq!(
        count_tcb_footprint_gate_failures(&report),
        0,
        "live repo must report 0 TCB footprint gate failures"
    );
}

#[test]
fn verus_marker_scanner_rejects_comment_and_string_smuggling_and_detects_lib_fn() {
    // Comment-smuggled and string-smuggled Verus markers MUST NOT count as verified
    let comment_smuggled = r##"
// verus_verify
/* verus_spec(res => ensures true) */
/* nested /* verus! { } */ comment */
pub fn sneaky_unverified(x: u32) -> u32 {
    let _fake = "verus_verify verus_spec verus!";
    let _raw = r#"#[cfg_attr(verus_keep_ghost, verus_verify)]"#;
    x.wrapping_add(1)
}
"##;
    assert!(
        has_rust_fn_definition(comment_smuggled),
        "must detect real fn definition"
    );
    assert!(
        !has_verus_markers(comment_smuggled),
        "comment/string-smuggled verus_verify MUST NOT pass has_verus_markers"
    );

    // Marker smuggled only inside #[cfg(test)] MUST NOT verify prod code
    let cfg_test_smuggled = r#"
pub fn unverified_prod() -> u32 { 42 }
#[cfg(test)]
mod tests {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dummy() {}
}
"#;
    assert!(has_rust_fn_definition(cfg_test_smuggled));
    assert!(
        !has_verus_markers(cfg_test_smuggled),
        "verus_verify inside #[cfg(test)] MUST NOT satisfy prod marker check"
    );

    // Pure module index with zero fn definitions is exempt (no blanket filename exemption)
    let pure_mod_index = r#"
#![no_std]
pub mod alpha;
pub mod beta;
pub use alpha::*;
"#;
    assert!(
        !has_rust_fn_definition(pure_mod_index),
        "pure mod-index file must have zero fn definitions"
    );

    // Genuine Verus attribute in live code passes
    let real_verus = r#"
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn checked_add_one(x: u32) -> u32 { x.wrapping_add(1) }
"#;
    assert!(has_rust_fn_definition(real_verus));
    assert!(has_verus_markers(real_verus));
}

#[test]
fn manifest_dep_scanner_catches_subtables_target_subtables_and_renames() {
    let subtable_dep = r#"
[package]
name = "noble-pcc"

[dependencies.noble-ssa]
path = "../noble-ssa"
"#;
    assert!(
        manifest_src_has_normal_dep(subtable_dep, "noble-ssa"),
        "must detect [dependencies.noble-ssa] sub-table"
    );

    let quoted_subtable = r#"
[dependencies."noble-ssa"]
path = "../noble-ssa"
"#;
    assert!(
        manifest_src_has_normal_dep(quoted_subtable, "noble-ssa"),
        "must detect quoted [dependencies.\"noble-ssa\"] sub-table"
    );

    let target_subtable = r#"
[target.'cfg(target_os = "linux")'.dependencies.noble-ssa]
path = "../noble-ssa"
"#;
    assert!(
        manifest_src_has_normal_dep(target_subtable, "noble-ssa"),
        "must detect [target.<cfg>.dependencies.noble-ssa] sub-table"
    );

    let target_build_subtable = r#"
[target.x86_64-unknown-linux-gnu.build-dependencies.noble-pcc-core]
path = "../noble-pcc-core"
"#;
    assert!(
        manifest_src_has_normal_dep(target_build_subtable, "noble-pcc-core"),
        "must detect [target.<cfg>.build-dependencies.<crate>] sub-table"
    );

    let renamed_inline = r#"
[dependencies]
sneaky_alias = { package = "noble-ssa", path = "../noble-ssa" }
"#;
    assert!(
        manifest_src_has_normal_dep(renamed_inline, "noble-ssa"),
        "must detect renamed inline package = \"noble-ssa\""
    );

    let renamed_subtable = r#"
[dependencies.sneaky_alias]
package = "noble-ssa"
path = "../noble-ssa"
"#;
    assert!(
        manifest_src_has_normal_dep(renamed_subtable, "noble-ssa"),
        "must detect renamed sub-table package = \"noble-ssa\""
    );

    let dev_only_and_comments = r#"
# [dependencies.noble-ssa]
[dev-dependencies.noble-ssa]
path = "../noble-ssa"

[target.'cfg(unix)'.dev-dependencies.noble-ssa]
path = "../noble-ssa"
"#;
    assert!(
        !manifest_src_has_normal_dep(dev_only_and_comments, "noble-ssa"),
        "dev-dependencies and comments must not trigger normal dep failure"
    );

    // E2E fail-closed check via build_tcb_footprint_report on [dependencies.noble-ssa]
    let tmp = std::env::temp_dir().join(format!("noble-fp-subtable-e2e-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("crates/noble-pcc")).expect("mkdir noble-pcc");
    fs::create_dir_all(tmp.join("crates/noble-witness-check")).expect("mkdir witness-check");
    fs::write(tmp.join("crates/noble-pcc/Cargo.toml"), subtable_dep)
        .expect("write noble-pcc Cargo.toml");
    fs::write(
        tmp.join("crates/noble-witness-check/Cargo.toml"),
        "[package]\nname = \"noble-witness-check\"\n",
    )
    .expect("write witness-check Cargo.toml");
    let err = build_tcb_footprint_report(&tmp)
        .expect_err("[dependencies.noble-ssa] sub-table MUST fail closed");
    assert!(
        err.contains("TCB cutover regression"),
        "unexpected error: {err}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean_import_scanner_strips_nested_block_comments_and_supports_public_meta_imports() {
    let lean_src = r#"
/-
import FakeBlock1
/-
nested comment
import FakeNested2
-/
import FakeBlock3
-/
-- import FakeLine4
import RealBase
public import RealPublic
meta import RealMeta
public meta import RealPublicMeta
import all RealAll
/- inline -/ import RealAfterInline
def s : String := "import FakeString"
"#;
    let imports = parse_lean_imports(lean_src);
    assert_eq!(
        imports,
        vec![
            "RealBase".to_string(),
            "RealPublic".to_string(),
            "RealMeta".to_string(),
            "RealPublicMeta".to_string(),
            "RealAll".to_string(),
            "RealAfterInline".to_string(),
        ],
        "must strip nested /- ... -/ block comments and parse public/meta/all imports"
    );
}

#[test]
fn cli_gate_fails_closed_when_any_tcb_crate_contains_unverified_fn() {
    let tmp = std::env::temp_dir().join(format!("noble-fp-unverified-e2e-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);

    // Copy real Cargo manifests + minimal Lean files + all 5 TCB crates' src dirs into temp repo,
    // then inject a comment-smuggled unverified fn into noble-pcc/src/lib.rs and verify both
    // build_tcb_footprint_report (unverified_tcb_prod_loc > 0, gate_failures > 0) AND CLI exit != 0.
    let root = repo_root();
    for rel_manifest in [
        "crates/noble-pcc/Cargo.toml",
        "crates/noble-witness-check/Cargo.toml",
    ] {
        let dst = tmp.join(rel_manifest);
        fs::create_dir_all(dst.parent().expect("parent")).expect("mkdir");
        fs::copy(root.join(rel_manifest), &dst).expect("copy manifest");
    }
    for lean_mod in [
        "NobleMemSem.lean",
        "X86_64MemSem.lean",
        "X86_64CallLinkSem.lean",
        "X86_64StoreWorldSem.lean",
        "X86_64RegAllocSem.lean",
        "X86_64RegAllocLinkedSem.lean",
        "X86_64RegAllocSuperoptSem.lean",
        "NobleBaseDefs.lean",
        "NobleCanonicalX86Sem.lean",
        "NobleByteArrayReflectSem.lean",
        "NobleCanonicalIsaBase.lean",
    ] {
        let dst = tmp.join("verification/gpu-lower/proofs").join(lean_mod);
        fs::create_dir_all(dst.parent().expect("parent")).expect("mkdir");
        fs::write(&dst, "/- import FakeBlocked -/\n-- minimal stub\n").expect("write lean stub");
    }
    // Create verified stubs for all noble-pcc-elf-core files so partition accounting passes
    for entry in fs::read_dir(root.join("crates/noble-pcc-elf-core/src")).expect("read_dir") {
        let entry = entry.expect("entry");
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs") {
            let dst = tmp
                .join("crates/noble-pcc-elf-core/src")
                .join(entry.file_name());
            fs::create_dir_all(dst.parent().expect("parent")).expect("mkdir");
            fs::copy(&path, &dst).expect("copy elf-core file");
        }
    }
    for sub in ["elf64_loader", "npkg_header_core", "tcb_parsers"] {
        let src_sub = root.join("crates/noble-pcc-elf-core/src").join(sub);
        let dst_sub = tmp.join("crates/noble-pcc-elf-core/src").join(sub);
        fs::create_dir_all(&dst_sub).expect("mkdir sub");
        for entry in fs::read_dir(&src_sub).expect("read_dir sub") {
            let entry = entry.expect("entry");
            let path = entry.path();
            if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs") {
                fs::copy(&path, dst_sub.join(entry.file_name())).expect("copy sub file");
            }
        }
    }
    // Inject an unverified function with comment-smuggled `// verus_verify` into noble-pcc/src
    let sneaky_pcc = tmp.join("crates/noble-pcc/src/sneaky.rs");
    fs::create_dir_all(sneaky_pcc.parent().expect("parent")).expect("mkdir noble-pcc/src");
    fs::write(
        &sneaky_pcc,
        "// verus_verify\npub fn unverified_sneak(x: u64) -> u64 {\n    x + 1\n}\n",
    )
    .expect("write sneaky.rs");

    let report = build_tcb_footprint_report(&tmp).expect("build report on tampered repo");
    assert!(
        report.minimal_admission_microkernel.unverified_tcb_prod_loc > 0,
        "unverified fn in noble-pcc/src MUST increment unverified_tcb_prod_loc"
    );
    assert!(
        count_tcb_footprint_gate_failures(&report) > 0,
        "gate failure count MUST be > 0 when unverified_tcb_prod_loc > 0"
    );

    // CLI must fail closed via check_tcb_footprint_and_ledger_ratchet
    let out = Command::new(gates_bin())
        .args([
            "tcb-footprint-report",
            "--json",
            "--repo-root",
            tmp.to_str().expect("utf8"),
        ])
        .output()
        .expect("run CLI on tampered repo");
    assert!(
        !out.status.success(),
        "CLI MUST fail closed when unverified_tcb_prod_loc > 0"
    );

    let _ = fs::remove_dir_all(&tmp);
}
