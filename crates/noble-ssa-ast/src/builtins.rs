#![forbid(unsafe_code)]
use crate::ast::{AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee};
use alloc::string::ToString;
use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core as smr;
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinCalleeResolver;
impl BuiltinCalleeResolver {
    pub const fn with_builtin_proved_kernels() -> Self {
        Self
    }
}
impl CalleeLookup for BuiltinCalleeResolver {
    fn resolve_builtin(
        &self,
        sel: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let w = smr::verify_ssa_builtin_call(sel.as_bytes(), expected_arity, callee_idx)
            .map_err(|e| AstError::new(e.error_code(), sel))?;
        Ok(ResolvedBuiltinCallee {
            callee_idx: w.callee_idx(),
            builtin_kind: w.builtin_kind(),
            canonical_name: w.canonical_name().to_string(),
            arity: w.arity(),
            static_stack_bytes: w.static_stack_bytes(),
            ssa_blake3: Blake3Hex::from_digest_bytes(&w.ssa_blake3_bytes()),
            raw_text_blake3: Blake3Hex::from_digest_bytes(&w.raw_text_blake3_bytes()),
        })
    }
}
