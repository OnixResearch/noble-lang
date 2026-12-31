#![forbid(unsafe_code)]
//! Canonical Noble SSA (`noble-ssa`) — Untrusted frontend, IR, Unison-style BLAKE3 Merkle
//! hashing, and static affine/bounds checks.
//!
//! Shared as the single canonical SSA representation between trusted `noble-pcc` and
//! untrusted `noble-lower`.

pub mod affine_check;
pub mod block_params;
pub mod effect_handlers;
pub mod flat_eval;
pub mod identity;
pub mod ir;
pub mod lexical_borrow;
pub mod nssa_call_ir;
pub mod nssa_merkle;
pub mod nssa_module;
pub mod nssa_store_world_ir;
pub mod os_roles;
pub mod par_split_mut;
pub mod pcc_ssa;
pub mod ssa_surface;
pub mod structured_frontend;
pub mod sw_merkle_bridge;
#[cfg(feature = "experimental-vcgen-annotations")]
pub mod vcgen_annotations;

pub use pcc_ssa::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, parse_pcc_mem_ssa_function,
    PccElfError, PccMemBinOp, PccMemFunction, PccMemOperand, PccMemParam, PccMemParamKind,
    PccMemStmt, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN,
};

pub(crate) fn serde_default_none<T>() -> Option<T> {
    None
}

pub(crate) fn serde_default_vec<T>() -> Vec<T> {
    Vec::new()
}

pub(crate) fn serde_default_btreemap<K: Ord, V>() -> std::collections::BTreeMap<K, V> {
    std::collections::BTreeMap::new()
}

pub(crate) fn serde_default_isa() -> nssa_call_ir::IsaRequirement {
    nssa_call_ir::IsaRequirement::BaselineX86_64
}
