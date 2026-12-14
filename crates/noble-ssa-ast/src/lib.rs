#![no_std]
#![forbid(unsafe_code)]
//! Minimal `#![no_std]` + `alloc` zero-codegen Noble SSA (`StoreWorld`) AST, deterministic parser,
//! alpha-normalized BLAKE3 Merkle hasher, and portable `SwImportId` roles (`noble-ssa-ast`).
//!
//! Extracted strictly for the Option B PCC TCB (`noble-pcc` / `noble-witness-check`):
//! - `#![no_std]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO raw `bool` params
//! - ZERO LLVM lowering, ZERO x86_64/WASM codegen, ZERO `Command::new` / POSIX / `libc`
//! - Single external dependency: pure-Rust `blake3` (ZERO `serde`, ZERO `serde_json`)
//! - Bit-for-bit identical `ssa_blake3`, portable program digest, Merkle v2, and `SwImportId`.

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod ast;
pub mod builtins;
pub mod merkle;
pub mod parser;
pub mod pcc_types;
pub mod roles;

pub use ast::{
    AstError, Blake3Hex, BuiltinCalleeKind, ByteOrder, CalleeLookup, EmptyCalleeResolver,
    LoadWidth, LoopInvariant, MemRegionClass, PostAnnotation, ResolvedBuiltinCallee,
    ResolvedSwCallee, ResolvedSwImport, ResolvedSwTarget, ScalarBinOp, SpecArithOp, SpecCmpOp,
    SpecExpr, SpecMemSnapshot, SpecPred, SpecScopeMode, StoreWidth, StoreWorldEntryPre,
    StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent, MAX_SPEC_ANNOTATIONS,
    MAX_SPEC_DEPTH, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_CALL_DEPTH, MAX_SW_FRAME_BYTES,
    MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS, MAX_SW_STATIC_STACK_BYTES,
};
pub use builtins::BuiltinCalleeResolver;
pub use merkle::{
    blake3_domain, blake3_domain_raw, compute_portable_store_world_prog_blake3,
    compute_spec_annotations_blake3, compute_store_world_ssa_blake3, decode_hex_bytes,
    encode_hex_bytes, hash_store_world_as_merkle_v2, hash_store_world_as_merkle_v2_with_alias,
    ExportAliasSideTable, StoreWorldMerkleEdge, StoreWorldMerkleNode,
    EXPORT_ALIAS_SIDE_TABLE_SCHEMA, MERKLE_SCHEMA, SPEC_ANNOTATIONS_DOMAIN,
    STORE_WORLD_SSA_DOMAIN, SW_MERKLE_BODY_DOMAIN, SW_MERKLE_ENTRY_PRE_DOMAIN, SW_MERKLE_NODE_KIND,
    SW_MERKLE_V2_DOMAIN, SW_PORTABLE_PROG_DOMAIN,
};
pub use parser::{
    parse_spec_pred, parse_store_world_ssa, parse_store_world_ssa_with_resolver, seq_sw_stmts,
};
pub use pcc_types::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name,
    validate_carrier_ssa_ident, PccElfError, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN,
};
pub use roles::{
    MailboxWordInvariant, OsTypeError, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
    PermitKind, PermitProductionSpec, PortableSwContract, ProtectedRegionSpec, SuccessPredicate,
    SwImportId, E_OS_INVALID_ROLE_RULE, SW_IMPORT_ID_DOMAIN, SW_OWNED_EFFECTS_DOMAIN,
    SW_PORTABLE_CONTRACT_DOMAIN,
};
