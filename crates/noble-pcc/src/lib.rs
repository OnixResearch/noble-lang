#![forbid(unsafe_code)]
//! TRUSTED minimal Proof-Carrying Code consumer (`noble-pcc`).
//!
//! Strict one-way dependency boundary: `noble-pcc` depends ONLY on `noble-pcc-elf-core`
//! (Verus + 100% Zero-Z3 Vermilion-verified `#![no_std]` zero-dependency ELF64/interval/extent
//! core), optional `noble-pcc-core` (behind feature `pvh-audit` for static-PVH page-table audit),
//! `noble-ssa-ast` (minimal zero-codegen AST/parser/Merkle/roles crate), `blake3`, `serde`, and
//! `serde_json` — **never** on untrusted `noble-lower` or full `noble-ssa`!
//!
//! Responsibilities:
//! - Zero-trust loader-view ELF64 extraction (`pcc_elf`, `verify_elf`)
//! - Content-addressed BLAKE3 proof/artifact store (`refinement_store`)
//! - Consumer-owned hash-pinned Lean 4.35 theorem binder and independent kernel re-check
//!   runner (`nanoda_bin` + `con-ron` + `leanchecker-paranoid --fresh`) (`release`, `pcc_store_world*`)

pub mod claim_registry;
pub mod cli;
pub mod loader_image;
pub mod pcc_elf;
pub mod pcc_leaf;
pub mod pcc_linked;
pub mod pcc_report;
pub mod pcc_store_world;
pub mod pcc_store_world_regalloc;
pub mod pqc_lms;
pub mod release;
pub mod strict_json;

#[cfg(test)]
mod tcb_boundary_tests {
    fn extract_normal_deps(manifest: &str) -> Vec<String> {
        let mut in_normal_deps = false;
        let mut deps = Vec::new();
        for raw_line in manifest.lines() {
            let trimmed = raw_line.trim();
            if trimmed.starts_with('[') {
                in_normal_deps = trimmed == "[dependencies]"
                    || trimmed == "[build-dependencies]"
                    || (trimmed.starts_with("[target.") && trimmed.ends_with(".dependencies]"));
                continue;
            }
            if !in_normal_deps || trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let dep_name = trimmed.split(['=', '.']).next().unwrap_or("").trim();
            if !dep_name.is_empty() {
                deps.push(dep_name.to_string());
            }
        }
        deps
    }

    #[test]
    fn noble_pcc_has_zero_dependency_on_noble_lower() {
        let manifest_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let manifest = std::fs::read_to_string(&manifest_path)
            .expect("failed reading crates/noble-pcc/Cargo.toml");
        let forbidden = [
            "noble-lower",
            "noble_lower",
            "noble-research",
            "noble_research",
            "noble-pcc-legacy",
            "noble_pcc_legacy",
        ];
        for forb in forbidden {
            assert!(
                !manifest.contains(forb),
                "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST NEVER depend on {forb}!"
            );
        }
        let allowed = [
            "noble-pcc-elf-core",
            "noble-pcc-core",
            "noble-ssa-ast",
            "noble-verify-core",
            "blake3",
            "serde",
            "serde_json",
        ];
        let deps = extract_normal_deps(&manifest);
        assert!(
            deps.iter().any(|d| d == "noble-pcc-elf-core"),
            "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST depend on minimal noble-pcc-elf-core!"
        );
        for dep_name in deps {
            assert_ne!(
                dep_name, "noble-ssa",
                "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST depend on noble-ssa-ast, NEVER noble-ssa!"
            );
            assert!(
                allowed.contains(&dep_name.as_str()),
                "TCB VIOLATION: unexpected dependency `{dep_name}` in crates/noble-pcc/Cargo.toml (allowed: {allowed:?})"
            );
        }
    }

    #[test]
    fn noble_pcc_and_witness_check_never_depend_on_noble_ssa() {
        let crates_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates/ directory");
        for crate_name in ["noble-pcc", "noble-witness-check"] {
            let manifest_path = crates_dir.join(crate_name).join("Cargo.toml");
            let manifest = std::fs::read_to_string(&manifest_path)
                .unwrap_or_else(|e| panic!("failed reading {}: {e}", manifest_path.display()));
            let deps = extract_normal_deps(&manifest);
            assert!(
                deps.iter().any(|d| d == "noble-ssa-ast"),
                "{crate_name} MUST depend on minimal noble-ssa-ast"
            );
            assert!(
                !deps.iter().any(|d| d == "noble-ssa"),
                "TCB VIOLATION: {crate_name}/Cargo.toml MUST NOT have a normal dependency on noble-ssa!"
            );
        }
    }
}
