#![no_std]
#![forbid(unsafe_code)]
//! Minimal `#![no_std]` + `alloc` zero-codegen Noble SSA (`StoreWorld`) AST, parser, Merkle hasher, and roles.
extern crate alloc;
#[cfg(test)]
extern crate std;
pub mod ast; pub mod builtins; pub mod merkle; pub mod parser; pub mod pcc_types; pub mod roles;
pub use crate::{ast::*, builtins::BuiltinCalleeResolver, merkle::*, parser::{parse_store_world_ssa, parse_store_world_ssa_with_resolver, seq_sw_stmts}, pcc_types::*, roles::*};
