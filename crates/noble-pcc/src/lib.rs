#![forbid(unsafe_code)]
//! TRUSTED minimal Proof-Carrying Code consumer (`noble-pcc`): zero dep on `noble-lower`/`noble-ssa`.

pub mod claim_registry;
pub mod cli;
pub mod loader_image;
pub mod pcc_elf;
pub mod pcc_report;
pub mod pqc_lms;
pub mod release;
pub mod strict_json;
