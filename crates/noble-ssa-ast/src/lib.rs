#![no_std]
#![forbid(unsafe_code)]
//! Minimal `#![no_std]` + `alloc` zero-codegen Noble SSA (`StoreWorld`) AST, deterministic parser,
//! alpha-normalized BLAKE3 Merkle hasher, and portable `SwImportId` roles (`noble-ssa-ast`).
//!
//! Strictly for the Option B PCC TCB (`noble-pcc` / `noble-witness-check`): `#![no_std]`,
//! `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero raw `bool` params, zero codegen/POSIX,
//! single external dependency (`blake3`), bit-for-bit identical `ssa_blake3` and Merkle v2.

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod ast;
pub mod builtins;
pub mod merkle;
pub mod parser;
pub mod pcc_types;
pub mod refinement_types;
pub mod roles;
#[cfg(feature = "experimental-vcgen-annotations")]
pub mod vcgen_annotations;

pub use ast::{AstError, Blake3Hex, BuiltinCalleeKind, ByteOrder, CalleeLookup, EmptyCalleeResolver, LoadWidth, MemRegionClass, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport, ResolvedSwTarget, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_CALL_DEPTH, MAX_SW_FRAME_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS, MAX_SW_STATIC_STACK_BYTES};
pub use builtins::BuiltinCalleeResolver;
pub use merkle::{blake3_domain, blake3_domain_raw, compute_portable_store_world_prog_blake3, compute_store_world_ssa_blake3, decode_hex_bytes, encode_hex_bytes, hash_store_world_as_merkle_v2, hash_store_world_as_merkle_v2_with_alias, ExportAliasSideTable, StoreWorldMerkleEdge, StoreWorldMerkleNode, EXPORT_ALIAS_SIDE_TABLE_SCHEMA, MERKLE_SCHEMA, STORE_WORLD_SSA_DOMAIN, SW_MERKLE_BODY_DOMAIN, SW_MERKLE_ENTRY_PRE_DOMAIN, SW_MERKLE_NODE_KIND, SW_MERKLE_V2_DOMAIN, SW_PORTABLE_PROG_DOMAIN};
pub use parser::{parse_store_world_ssa, parse_store_world_ssa_with_resolver, seq_sw_stmts};
pub use pcc_types::{bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name, validate_carrier_ssa_ident, PccElfError, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN};
pub use refinement_types::{alpha_rename_pred_var, canonicalize_pred_with_binder, compute_refine_type_id, format_canon_expr, format_canon_pred, instantiate_canon_pred, instantiate_with_fresh_binder, parse_refine_pred, parse_refined_fn_signature, parse_refined_type_ref, parse_type_alias_decl, CanonCmpOp, CanonFieldBase, CanonRefineExpr, CanonRefinePred, CanonicalPodStruct, CanonicalRefinedType, CapturePolicy, FreshBinderGenerator, PodFieldDecl, PodStructDecl, RefineArithOp, RefineBaseType, RefineCmpOp, RefineExpr, RefinePred, RefinePrimType, RefineTypeId, RefinedFnSignature, RefinedParamDecl, RefinedTypeRef, RefinementTypeEnv, TypeAliasDecl, E_REFINE_ALIAS_CYCLE, E_REFINE_BINDER_CAPTURE, E_REFINE_CAPACITY_EXCEEDED, E_REFINE_DEPTH_EXCEEDED, E_REFINE_DUPLICATE_DECL, E_REFINE_PARSE, E_REFINE_UNKNOWN_ALIAS, E_REFINE_UNSUPPORTED_PRED, REFINE_CONTRACT_ID_DOMAIN, REFINE_STRUCT_ID_DOMAIN, REFINE_TYPE_ID_DOMAIN};
pub use roles::{MailboxWordInvariant, OsTypeError, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitKind, PermitProductionSpec, PortableSwContract, ProtectedRegionSpec, SuccessPredicate, SwImportId, E_OS_INVALID_ROLE_RULE, SW_IMPORT_ID_DOMAIN, SW_OWNED_EFFECTS_DOMAIN, SW_PORTABLE_CONTRACT_DOMAIN};
#[cfg(feature = "experimental-vcgen-annotations")]
pub use vcgen_annotations::*;
