//! Compatibility re-exports for `noble-ssa`'s memory SSA AST types (`crates/noble-pcc/src/pcc_mem.rs`).
//!
//! Legacy pre-StoreWorld memory/loop/SIMD BTV (`ProofMode`, `VerifyMemPccReceipt`, stack-bound
//! scanner, Lean `NobleMemSem`/`X86_64MemSem`/`X86_64LoopInv`/`X86_64Avx2Sem` statement builders,
//! and `verify-mem-pcc`/`prove-mem-btv`) was extracted to `crates/noble-pcc-legacy/` in Phases 2–3.

pub use noble_ssa::pcc_ssa::{
    parse_pcc_mem_ssa_function, PccMemBinOp, PccMemFunction, PccMemOperand, PccMemParamKind,
    PccMemStmt,
};
