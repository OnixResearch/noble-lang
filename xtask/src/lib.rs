#![forbid(unsafe_code)]
//! Pure-Rust `cargo xtask` automation replacing repository bash and Python scripts.

pub mod util;

// Gate 17: typed .npkg v3 admission ledger
pub mod admission_gate;

// Worker 1 (xt-hygiene)
pub mod dev_check;
pub mod hooks;
pub mod hygiene;
pub mod mantle_native;
pub mod mneme_vault;
pub mod noble_cli;
pub mod ouroboros_gate;
pub mod proof_sync;
pub mod public_release;
pub mod ratchet;
pub mod readme;
pub mod tools_wiring;
pub mod zero_posix;

// Worker 2 (xt-verus)
pub mod verify_verus;
pub mod vermilion;
pub mod verus_pins;

// Worker 3 (xt-pqc-lean)
pub mod gpu_npkg;
pub mod lean_checks;
pub mod verify_pqc;

// Worker 4 (xt-conformance)
pub mod npkg_diff_fuzz;
pub mod npkg_fixtures;

// Worker 5 (xt-os-release)
pub mod bench_misc;
pub mod os_vmm;
pub mod release_bundle;
