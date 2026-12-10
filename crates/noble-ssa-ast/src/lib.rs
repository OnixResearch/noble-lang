#![forbid(unsafe_code)]
//! Minimal zero-codegen Noble SSA (`StoreWorld`) AST, deterministic parser, and alpha-normalized
//! BLAKE3 Merkle hasher (`noble-ssa-ast`).
//!
//! Extracted strictly for the Option B PCC TCB (`noble-pcc` / `noble-witness-check`):
//! - `#![forbid(unsafe_code)]`
//! - ZERO `#[allow(...)]`, ZERO raw `bool` parameters, ZERO `..` wildcards in hashing
//! - ZERO LLVM lowering, ZERO x86_64/WASM codegen, ZERO `Command::new` / `std::process`
//! - Bit-for-bit identical `ssa_blake3` (`noble-pcc-store-world-ssa/v1`), portable program digest
//!   (`noble-sw-portable-prog/v2`), and `noble-merkle-ssa/v1` digests as `noble-ssa`.

pub mod ast;
pub mod merkle;
pub mod parser;

pub use ast::{
    AstError, Blake3Hex, BuiltinCalleeKind, ByteOrder, CalleeLookup, EmptyCalleeResolver,
    LoadWidth, MemRegionClass, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport,
    ResolvedSwTarget, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_CALL_DEPTH,
    MAX_SW_FRAME_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS, MAX_SW_STATIC_STACK_BYTES,
};
pub use merkle::{
    blake3_domain, blake3_domain_raw, compute_portable_store_world_prog_blake3,
    compute_store_world_ssa_blake3, decode_hex_bytes, encode_hex_bytes,
    hash_store_world_as_merkle_v2, hash_store_world_as_merkle_v2_with_alias, ExportAliasSideTable,
    StoreWorldMerkleEdge, StoreWorldMerkleNode, EXPORT_ALIAS_SIDE_TABLE_SCHEMA, MERKLE_SCHEMA,
    STORE_WORLD_SSA_DOMAIN, SW_MERKLE_BODY_DOMAIN, SW_MERKLE_ENTRY_PRE_DOMAIN, SW_MERKLE_NODE_KIND,
    SW_MERKLE_V2_DOMAIN, SW_PORTABLE_PROG_DOMAIN,
};
pub use parser::{parse_store_world_ssa, parse_store_world_ssa_with_resolver, seq_sw_stmts};
