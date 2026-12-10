#![forbid(unsafe_code)]
//! TRUSTED minimal Proof-Carrying Code consumer (`noble-pcc`).
//!
//! Strict one-way dependency boundary: `noble-pcc` depends ONLY on `noble-pcc-core`
//! (Verus-verified `#![no_std]` zero-dependency TCB core), `noble-ssa`, `blake3`, `serde`,
//! and `serde_json` — **never** on untrusted `noble-lower`!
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

pub(crate) fn serde_default_none<T>() -> Option<T> { None }
pub(crate) fn serde_default_vec<T>() -> Vec<T> { Vec::new() }
pub(crate) fn serde_default_string() -> String { String::new() }

#[cfg(test)]
mod tcb_boundary_tests {
    #[test]
    fn noble_pcc_has_zero_dependency_on_noble_lower() {
        let manifest_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let manifest = std::fs::read_to_string(&manifest_path)
            .expect("failed reading crates/noble-pcc/Cargo.toml");
        assert!(
            !manifest.contains("noble-lower") && !manifest.contains("noble_lower"),
            "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST NEVER depend on noble-lower!"
        );
        assert!(
            !manifest.contains("noble-research") && !manifest.contains("noble_research"),
            "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST NEVER depend on noble-research!"
        );
        assert!(
            !manifest.contains("noble-pcc-legacy") && !manifest.contains("noble_pcc_legacy"),
            "TCB VIOLATION: crates/noble-pcc/Cargo.toml MUST NEVER depend on noble-pcc-legacy!"
        );
        // Also verify only allowed crate dependencies appear under [dependencies]
        let deps_section = manifest
            .split("[dependencies]")
            .nth(1)
            .expect("missing [dependencies] section in crates/noble-pcc/Cargo.toml");
        let deps_section = deps_section.split('[').next().unwrap_or(deps_section);
        let allowed = ["noble-pcc-core", "noble-ssa", "blake3", "serde", "serde_json"];
        for line in deps_section.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let dep_name = trimmed
                .split(['=', '.'])
                .next()
                .unwrap_or("")
                .trim();
            assert!(
                allowed.contains(&dep_name),
                "TCB VIOLATION: unexpected dependency `{dep_name}` in crates/noble-pcc/Cargo.toml (allowed: {allowed:?})"
            );
        }
    }
}
