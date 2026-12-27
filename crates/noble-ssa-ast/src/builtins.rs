#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::ast::{AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee};
use alloc::string::ToString;
use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core as smr;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinCalleeResolver;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BuiltinCalleeResolver {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn with_builtin_proved_kernels() -> Self {
        Self
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CalleeLookup for BuiltinCalleeResolver {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn resolve_builtin(
        &self,
        sel: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let w = match smr::verify_ssa_builtin_call(sel.as_bytes(), expected_arity, callee_idx) {
            Ok(w) => w,
            Err(e) => return Err(AstError::new(e.error_code(), sel)),
        };
        let ssa_b3 = w.ssa_blake3_bytes();
        let raw_b3 = w.raw_text_blake3_bytes();
        Ok(ResolvedBuiltinCallee {
            callee_idx: w.callee_idx(),
            builtin_kind: w.builtin_kind(),
            canonical_name: w.canonical_name().to_string(),
            arity: w.arity(),
            static_stack_bytes: w.static_stack_bytes(),
            ssa_blake3: Blake3Hex::from_digest_bytes(&ssa_b3),
            raw_text_blake3: Blake3Hex::from_digest_bytes(&raw_b3),
        })
    }
}
