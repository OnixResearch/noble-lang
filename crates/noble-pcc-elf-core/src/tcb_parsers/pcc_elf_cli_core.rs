//! Verus-verified Pure `#![no_std]` Zero-Dependency PCC ELF64 Symbol/Relocation Audit,
//! PCC CLI Policy, Pinned Toolchain Custody, and Option B Sandbox Output Core
//! (`noble-pcc-elf-core::tcb_parsers::pcc_elf_cli_core`).
//!
//! Shifts Noble's `noble-pcc` TCB invariants across `pcc_elf::{elf_view, toolchain}`,
//! `cli`, and `release::option_b_sandbox` left into Verus SMT proofs (`--no-cheating`):
//! - ELF64 O(1) UTF-8 NUL-terminated strtab indexing, checked extent/budget math,
//!   symbol-table lookup with IFUNC/duplicate/weak/SHN_XINDEX enforcement, loaded
//!   section/dynamic-binding/exec-span/relocation auditing, and text extraction checks.
//! - PCC CLI subcommand classification, strict flag allowlist & duplicate-flag auditing,
//!   checked decimal & `0x`-hex `u64` parsing, LMS envelope kind/pin ownership validation,
//!   and boundary-audit/static-PVH/claim-registry policy verification
//!   -> [`VerifiedPccCliPolicyWitness`].
//! - Pinned Lean 4.35 & triple-kernel tool path resolution, SHA-256 constant-time shortcut
//!   soundness, sibling `.so` candidate verification policy, and multi-tool bundle custody
//!   -> [`VerifiedToolchainPinWitness`].
//! - Option B sandbox preflight digest & UTF-8 line/column localization, dual-stage `bwrap`
//!   mount/quota/LEAN_PATH planning, crossing-file/sealed-export auditing, compressed pin
//!   table decoding, NDJSON/binding/companion/behavioral-spec validation, `nanoda_bin`
//!   stdout count parsing, `con-ron` backstop verification, and triple-kernel output
//!   quorum verification -> [`VerifiedSandboxOutputWitness`].
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::Blake3CoreHasher;
use crate::elf64_loader::{
    find_containing_pt_load, read_u32_le, validate_pt_load_geometry, PtLoadEntry, ELF64_EHDR_SIZE,
    ELF64_PHENTSIZE, PF_W, PF_X, PT_DYNAMIC, PT_LOAD, SHT_REL, SHT_RELA, SHT_RELR,
};
use crate::interval_math::HalfOpenInterval;
use crate::optb_stmt_core::{
    validate_permitted_axiom_and_pin, validate_pinned_base_decl_digest,
    validate_protected_namespace_membership, OptBStmtCoreError,
};
use crate::option_b_base_stage_core::{
    verify_base_stage_permissions, BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE,
};
use crate::option_b_sandbox_policy_core::{
    verify_sandbox_policy_witness, SANDBOX_MOUNT_BASE, SANDBOX_MOUNT_IN, SANDBOX_MOUNT_NIX_STORE,
    SANDBOX_MOUNT_OUT, SANDBOX_MOUNT_TMP, SANDBOX_MOUNT_WORK,
};
use crate::tcb_parsers::base_olean_stage_core::{
    validate_sandbox_lean_path_order, LeanPathEntryKind,
};
use crate::tcb_parsers::elf_view_core::{
    audit_loaded_section_policy, audit_phdr_table_policy, map_pt_load_geometry_err,
    parse_elf64_phdr_entry, parse_elf64_sym, resolve_mapped_slice, resolve_sym_section_index,
    scan_reloc_table, validate_extracted_text_section, validate_symtab_count,
    verify_pt_dynamic_perms, Elf64SymFields, ElfViewCoreError, ParsedDynamicTags, ELF64_SYM_SIZE,
    SHF_EXECINSTR, SHN_XINDEX, SHT_DYNSYM, SHT_NOBITS, SHT_STRTAB, SHT_SYMTAB, STB_WEAK,
    STT_GNU_IFUNC,
};
use crate::tcb_parsers::sandbox_preflight_core::{
    classify_sandbox_exit_is_rlim, decode_base85_digest32, verify_option_b_identifier,
    verify_option_b_lean_source_preflight, verify_paranoid_stdout_stderr,
    verify_protected_namespace_isolation, verify_sandbox_con_ron_jobs,
    verify_sandbox_crossing_output, verify_sandbox_sealed_file_metadata,
    verify_triple_kernel_replay_witness, SandboxCrossingCoreError, VerifiedLeanPreflightWitness,
    OPTB_REQUIRED_NANODA_STACK_BYTES,
};
use crate::tcb_parsers::toolchain_loader_core::{
    bytes_eq_slice, ct_slice_eq_64, encode_hex32_lower, verify_toolchain_pin_policy,
    ToolchainLoaderError, ToolchainToolKind,
};

// ============================================================================
// 1. Canonical Top-Level Constants & Single-Line Result Type Aliases
// ============================================================================

/// Maximum PCC note section bytes (`64 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_NOTE_BYTES: usize = 65_536usize;

/// Maximum single-function PCC text bytes (`4 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_TEXT_BYTES: usize = 4_096usize;

/// Maximum linked PCC text bytes (`256 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_LINKED_TEXT_BYTES: usize = 262_144usize;

/// ELF `SHT_NOTE` section type (`7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SHT_NOTE: u32 = 7u32;

/// ELF `SHT_SYMTAB_SHNDX` section type (`18`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SHT_SYMTAB_SHNDX: u32 = 18u32;

/// ELF `SHF_ALLOC` section flag (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SHF_ALLOC: u64 = 2u64;

/// Maximum retries for private sandbox directory creation (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SANDBOX_DIR_MAX_ATTEMPTS: u64 = 16u64;

/// Maximum symlink hops when preserving multicall binary names (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MULTICALL_MAX_HOPS: usize = 16usize;

/// Maximum Option B NDJSON line length (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MAX_NDJSON_LINE_BYTES: usize = 16_777_216usize;

/// Maximum Option B AST application spine traversal depth (`2048`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MAX_SPINE_DEPTH: usize = 2_048usize;

/// Default Option B sandbox CPU cap (`60` seconds).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DEFAULT_CPU_SECONDS_CAP: u64 = 60u64;

/// Default Option B sandbox wall-clock timeout (`60_000` ms).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DEFAULT_WALL_TIMEOUT_MS: u64 = 60_000u64;

/// Default Option B sandbox maximum export size (`128 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DEFAULT_MAX_EXPORT_BYTES: usize = 134_217_728usize;

/// Default Option B sandbox resource caps `[as_bytes, nproc, work_tmpfs, out_tmpfs]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DEFAULT_CAPS: [u64; 4] = [8_589_934_592u64, 64u64, 268_435_456u64, 201_326_592u64];

/// Default Option B sandbox diagnostic capture cap (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DEFAULT_DIAG_BYTES: usize = 1_048_576usize;

/// Minimum tmpfs size clamp for `/tmp` inside Option B sandbox (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_TMPFS_MIN_BYTES: u64 = 1_048_576u64;

/// Maximum tmpfs size clamp for `/tmp` inside Option B sandbox (`64 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_TMPFS_MAX_BYTES: u64 = 67_108_864u64;

/// Minimum Stage-2 `fsize` cap (`64 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_STAGE2_MIN_FSIZE_BYTES: u64 = 67_108_864u64;

/// Maximum expanded pin key byte length (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PIN_KEY_BUF_LEN: usize = 128usize;

/// Number of entries in the pin compression dictionary (`30`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PIN_DICT_LEN: usize = 30usize;

/// Canonical BLAKE3 domain separator for Option B preflight digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PREFLIGHT_DOMAIN: &'static str = "noble-optb-preflight/v1";

/// Exact ASCII bytes of [`OPTB_PREFLIGHT_DOMAIN`] (`"noble-optb-preflight/v1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PREFLIGHT_DOMAIN_BYTES: [u8; 23] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6fu8, 0x70u8, 0x74u8, 0x62u8, 0x2du8, 0x70u8,
    0x72u8, 0x65u8, 0x66u8, 0x6cu8, 0x69u8, 0x67u8, 0x68u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical Option B target-binding Lean definition names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_SPEC_ID_STR: &'static str = "noble_optb_spec_id";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_CONTRACT_ID_STR: &'static str = "noble_optb_contract_id";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_ABI_ID_STR: &'static str = "noble_optb_abi_id";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_CANDIDATE_SSA_STR: &'static str = "noble_optb_candidate_ssa_blake3";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_ARTIFACT_STR: &'static str = "noble_optb_artifact_blake3";

/// Canonical Option B error code constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_UNBOUND_NONBASE_CONST_STR: &'static str = "E_OPTB_UNBOUND_NONBASE_CONST";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_EXPECTED_DEF_VALUE_MISMATCH_STR: &'static str =
    "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_TARGET_THEOREM_AST_MISMATCH_STR: &'static str =
    "E_OPTB_TARGET_THEOREM_AST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SPEC_BINDING_DISCONNECTED_STR: &'static str = "E_OPTB_SPEC_BINDING_DISCONNECTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SPEC_VERIFICATION_REQUIRED_STR: &'static str = "E_OPTB_SPEC_VERIFICATION_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SANDBOX_SETUP_FAILED: &'static str = "E_OPTB_SANDBOX_SETUP_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SANDBOX_ESCAPE_OR_FAILED: &'static str = "E_OPTB_SANDBOX_ESCAPE_OR_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SANDBOX_RESOURCE_LIMIT: &'static str = "E_OPTB_SANDBOX_RESOURCE_LIMIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_EXPORT_INVALID: &'static str = "E_OPTB_EXPORT_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BINDING_MISMATCH: &'static str = "E_OPTB_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_UNPINNED_BASE_DECL: &'static str = "E_OPTB_UNPINNED_BASE_DECL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SEALED_EXPORT_TAMPERED: &'static str = "E_OPTB_SEALED_EXPORT_TAMPERED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_FORBIDDEN_CROSSING_ARTIFACT: &'static str = "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_INVALID_POLICY: &'static str = "E_OPTB_INVALID_POLICY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_EXPORT_QUOTA_EXCEEDED: &'static str = "E_OPTB_EXPORT_QUOTA_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_PROPOSITION_MISMATCH: &'static str = "E_OPTB_PROPOSITION_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_INVALID_IDENTIFIER: &'static str = "E_OPTB_INVALID_IDENTIFIER";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_THEOREM_MISSING: &'static str = "E_OPTB_THEOREM_MISSING";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_POLYMORPHIC_THEOREM: &'static str = "E_OPTB_POLYMORPHIC_THEOREM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_FORBIDDEN_AXIOM: &'static str = "E_OPTB_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_MISSING_ARTIFACT_BYTE_DEF: &'static str = "E_OPTB_MISSING_ARTIFACT_BYTE_DEF";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_NANODA_FAILED: &'static str = "E_OPTB_NANODA_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_CON_RON_FAILED: &'static str = "E_OPTB_CON_RON_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_PARANOID_FAILED: &'static str = "E_OPTB_PARANOID_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_REPLAY_IO: &'static str = "E_OPTB_REPLAY_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_SECCOMP_UNSUPPORTED: &'static str = "E_OPTB_SECCOMP_UNSUPPORTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CON_RON_BACKSTOP_REJECTED: &'static str = "E_CON_RON_BACKSTOP_REJECTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WITNESS_UNPINNED_KERNEL: &'static str = "E_WITNESS_UNPINNED_KERNEL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_REPLAY_INCOMPLETE: &'static str = "E_RELEASE_OPTB_REPLAY_INCOMPLETE";

/// Canonical PCC CLI error & flag constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_CLI_UNKNOWN_FLAG: &'static str = "E_CLI_UNKNOWN_FLAG";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_CLI_USAGE: &'static str = "E_USAGE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_CLI_LMS_JSON_PARSE: &'static str = "E_LMS_JSON_PARSE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_CLI_LMS_IO: &'static str = "E_LMS_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_CLI_LMS_BAD_HEX: &'static str = "E_LMS_BAD_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const F_PCC_EXPECTED_ARTIFACT_BLAKE3: &'static str = "--expected-artifact-blake3";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const F_PCC_EXPECTED_CLAIM_ID: &'static str = "--expected-claim-id";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_STATUS_VERIFIED: &'static str = "verified";

/// Canonical PCC CLI archived legacy subcommand names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_LEGACY_SUBCOMMANDS: [&'static str; 9] = [
    "certify-sw-base",
    "verify-release-profile",
    "check-linkset",
    "admit-linkset",
    "list-contracts",
    "verify-linked-pcc",
    "verify-store-world-pcc",
    "verify-store-world-regalloc-pcc",
    "verify-leaf-pcc",
];

/// Canonical PCC CLI value-flag allowlists for each active subcommand.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_STATIC_PVH_FLAGS: [&'static str; 5] = [
    "--elf",
    "--vaddr",
    "--len",
    "--expected-blake3",
    "--generation",
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_CLAIM_REG_FLAGS: [&'static str; 3] =
    ["--registry", "--require-kernel", "--out-adoc"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_BOUNDARY_AUDIT_FLAGS: [&'static str; 5] = [
    "--receipt",
    "--vermilion-report",
    "--out",
    "--expected-artifact-blake3",
    "--expected-claim-id",
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_LMS_ALL_FLAGS: [&'static str; 9] = [
    "--kind",
    "--input",
    "--pubkey-hex",
    "--expected-dossier-blake3",
    "--expected-spec-id",
    "--expected-contract-id",
    "--expected-abi-id",
    "--expected-artifact-blake3",
    "--expected-claim-id",
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLI_LMS_PIN_OWNER_KINDS: [u8; 6] = [0u8, 0u8, 0u8, 0u8, 1u8, 1u8];

/// Canonical Option B sandbox system binary directory & required binaries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_BIN_DIR: &'static str = "/run/current-system/sw/bin";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PARANOID_CLI_ARGS: [&'static str; 3] = ["--fresh", "--from-export", "--verbose"];

/// Canonical StoreWorld companion theorem Lean constant names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_INCLUSIVE_STEP_BOUND: &'static str = "X86_64StoreWorldSem.swInclusiveStepBound";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_LINKED_CALLEE: &'static str = "X86_64CallLinkSem.LinkedCallee";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_LINK_ENTRY: &'static str = "X86_64CallLinkSem.LinkEntry";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_EVAL_PROG: &'static str = "X86_64StoreWorldSem.evalStoreWorldProg";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_STEP_BOUND: &'static str = "X86_64StoreWorldSem.swStepBound";

/// Exact 30-byte pin compression key array (matches `OPTB_PIN_KEYS`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PIN_KEY_BYTES: [u8; 30] = [
    0x21u8, 0x23u8, 0x24u8, 0x25u8, 0x26u8, 0x27u8, 0x28u8, 0x29u8, 0x2au8, 0x2bu8, 0x2cu8, 0x2du8,
    0x2fu8, 0x3au8, 0x3bu8, 0x3cu8, 0x3du8, 0x3eu8, 0x3fu8, 0x5bu8, 0x5du8, 0x5eu8, 0x60u8, 0x7bu8,
    0x7cu8, 0x7du8, 0x7eu8, 0x4au8, 0x59u8, 0x5au8,
];

/// Expanded 30-entry pin compression dictionary values (parallel to `OPTB_PIN_KEY_BYTES`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PIN_DICT_VALS: [&'static str; 30] = [
    "StoreWorld",
    "X86_64",
    "inst",
    "_sound",
    "Sem",
    "EntryPreSat",
    "Noble",
    "Nat",
    "_frame_preserving",
    "Obligation",
    "Decidable",
    "Link",
    "_resource%",
    "ppend",
    "arch64Blake3",
    "Mem",
    "Int",
    "allee",
    "check!Safe",
    "te",
    "Stmt",
    "Shift",
    "valida[!-ed",
    "resp_index_lf_avx512",
    "$Of)",
    "ec",
    "Call-",
    "#RegAlloc",
    "Pro",
    "Sta",
];

/// Expanded 20 canonical protected Noble namespace prefixes for Option B base closures.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PROTECTED_NS_PREFIXES: [&'static str; 20] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64ContractSwapSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem",
    "X86_64HardeningSem",
    "NobleRfc8439Sem",
    "NobleAuthorityInterfaceSem",
    "NobleComposedNvmeAuthE2E",
    "NobleNvmeQueueReflectiveSem",
    "NobleOptionBTactics",
];

/// Expanded 78 canonical Lean prelude root namespaces permitted for Option B base closure checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PRELUDE_ROOT_NAMESPACES: [&'static str; 78] = [
    "Add",
    "And",
    "AndOp",
    "Append",
    "Array",
    "BEq",
    "BitVec",
    "Bool",
    "ByteArray",
    "Char",
    "Classical",
    "Decidable",
    "DecidableEq",
    "Div",
    "Empty",
    "Eq",
    "Exists",
    "False",
    "Fin",
    "GE",
    "GT",
    "GetElem",
    "HAdd",
    "HAnd",
    "HAppend",
    "HDiv",
    "HEq",
    "HMod",
    "HMul",
    "HOr",
    "HPow",
    "HShiftLeft",
    "HShiftRight",
    "HSub",
    "HXor",
    "ISize",
    "Iff",
    "Inhabited",
    "Init",
    "Int",
    "Int16",
    "Int32",
    "Int64",
    "Int8",
    "LE",
    "LT",
    "Lean",
    "Neg",
    "OrOp",
    "PEmpty",
    "PLift",
    "PProd",
    "PSigma",
    "PSum",
    "Pow",
    "Quotient",
    "ShiftLeft",
    "ShiftRight",
    "Sigma",
    "Std",
    "Sum",
    "ULift",
    "USize",
    "XorOp",
    "instAddNat",
    "instDecidableEqBitVec",
    "instHAnd",
    "instHOr",
    "instHPow",
    "instHShiftLeft",
    "instHShiftRight",
    "instHXor",
    "instLEInt",
    "instLTInt",
    "instNegInt",
    "instOfNat",
    "instOfNatBitVec",
    "propext",
];

// Single-line type aliases so every `pub fn ... -> Result<..., ...>` stays on one line under rustfmt.
pub type UsizePair = (usize, usize);
pub type U64Pair = (u64, u64);
pub type SymResolveOut = (usize, usize, Elf64SymFields);
pub type SymSearchOut = (Option<SymResolveOut>, usize);
pub type PhdrAuditOut = (usize, usize);
pub type PreflightDigestOut = (VerifiedLeanPreflightWitness, [u8; 32]);
pub type LmsCliVerifyOut = (PccLmsParsedIndices, VerifiedPccCliPolicyWitness);
pub type BoundaryCliVerifyOut = (PccBoundaryAuditIndices, VerifiedPccCliPolicyWitness);
pub type StaticPvhCliVerifyOut = (PccStaticPvhParsed, VerifiedPccCliPolicyWitness);
pub type ClaimRegCliVerifyOut = (PccClaimRegistryIndices, VerifiedPccCliPolicyWitness);

// ============================================================================
// 2. Closed Error Enums & Pure Data Records
// ============================================================================

/// Closed fail-closed error enum for ELF64 strtab/symtab/section/relocation auditing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccElfCoreCliError {
    LoaderViewMismatch,
    NotElf64,
    SymtabInvalid,
    StrtabMissing,
    DynsymMissing,
    SymbolOob,
    DynstrExtentMismatch,
    SymtabBudgetExceeded,
    StrtabBudgetExceeded,
    MultiplePtDynamic,
    IfuncForbidden,
    DuplicateSymbol,
    WeakSymbolForbidden,
    InvalidFnName,
    SymtabMissing,
    SymbolMissing,
    SymbolInvalidSection,
    InvalidDynstrName,
    ViewCore(ElfViewCoreError),
}

impl PccElfCoreCliError {
    /// Stable canonical machine-readable error code for `elf_view`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            PccElfCoreCliError::LoaderViewMismatch => "E_PCC_LOADER_VIEW_MISMATCH",
            PccElfCoreCliError::NotElf64 => "E_PCC_NOT_ELF64",
            PccElfCoreCliError::SymtabInvalid => "E_PCC_SYMTAB_INVALID",
            PccElfCoreCliError::StrtabMissing => "E_PCC_STRTAB_MISSING",
            PccElfCoreCliError::DynsymMissing => "E_PCC_DYNSYM_MISSING",
            PccElfCoreCliError::SymbolOob => "E_PCC_SYMBOL_OOB",
            PccElfCoreCliError::DynstrExtentMismatch => "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
            PccElfCoreCliError::SymtabBudgetExceeded => "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
            PccElfCoreCliError::StrtabBudgetExceeded => "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED",
            PccElfCoreCliError::MultiplePtDynamic => "E_PCC_ELF_MULTIPLE_PT_DYNAMIC",
            PccElfCoreCliError::IfuncForbidden => "E_PCC_IFUNC_FORBIDDEN",
            PccElfCoreCliError::DuplicateSymbol => "E_PCC_DUPLICATE_SYMBOL",
            PccElfCoreCliError::WeakSymbolForbidden => "E_PCC_WEAK_SYMBOL_FORBIDDEN",
            PccElfCoreCliError::InvalidFnName => "E_PCC_INVALID_FN",
            PccElfCoreCliError::SymtabMissing => "E_PCC_SYMTAB_MISSING",
            PccElfCoreCliError::SymbolMissing => "E_PCC_SYMBOL_MISSING",
            PccElfCoreCliError::SymbolInvalidSection => "E_PCC_SYMBOL_INVALID_SECTION",
            PccElfCoreCliError::InvalidDynstrName => "E_PCC_ELF_INVALID_DYNSTR_NAME",
            PccElfCoreCliError::ViewCore(e) => e.error_code(),
        }
    }
}

/// Closed fail-closed error enum for PCC CLI flag/argument/pin validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccCliCoreError {
    UnknownFlag(usize),
    MissingFlagValue(usize),
    DuplicateBoolFlag(usize),
    DuplicateValueFlag,
    InvalidFlagValue,
    MissingRequiredFlag(usize),
    InvalidU64Value,
    InvalidLmsKind,
    MismatchedLmsPinFlag(usize),
    OutputBufferFull,
}

impl PccCliCoreError {
    /// Canonical PCC CLI error code (`E_CLI_UNKNOWN_FLAG` or `E_USAGE`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            PccCliCoreError::UnknownFlag(_) | PccCliCoreError::MismatchedLmsPinFlag(_) => {
                E_PCC_CLI_UNKNOWN_FLAG
            }
            _ => E_PCC_CLI_USAGE,
        }
    }
}

/// Closed fail-closed error enum for toolchain pin/path/sandbox-dir validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolchainCliCoreError {
    MissingPinnedSharedLib(ToolchainToolKind),
    PinPolicyViolation(ToolchainToolKind, ToolchainLoaderError),
    UnanchoredBundle,
    SandboxDirExhausted,
    BundleToolMismatch,
}

impl ToolchainCliCoreError {
    /// Canonical error code for toolchain failures.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            ToolchainCliCoreError::MissingPinnedSharedLib(k) => k.code(),
            ToolchainCliCoreError::PinPolicyViolation(k, _) => k.code(),
            ToolchainCliCoreError::UnanchoredBundle => "E_PCC_LEAN_UNANCHORED_PATH",
            ToolchainCliCoreError::SandboxDirExhausted => "E_PCC_TEMP_IO",
            ToolchainCliCoreError::BundleToolMismatch => "E_PCC_LEAN_UNAVAILABLE",
        }
    }
}

/// Closed fail-closed error enum for Option B sandbox stage, crossing, pin-table, and replay validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SandboxOutputCoreError {
    InvalidIdentifier,
    SandboxSetupFailed,
    InvalidPolicy,
    SandboxResourceLimit,
    SandboxEscapeOrFailed,
    ExportQuotaExceeded,
    ExportInvalid,
    ForbiddenCrossingArtifact,
    SealedExportTampered,
    BindingMismatch,
    ExpectedDefValueMismatch,
    SpecBindingDisconnected,
    UnboundNonbaseConst,
    NanodaFailed,
    ConRonFailed,
    ParanoidFailed,
    ReplayIncomplete,
    UnpinnedKernel,
    ConRonBackstopRejected,
    PinTableMalformed,
    PinBufferOverflow,
    ForbiddenAxiom,
    UnpinnedBaseDecl,
}

impl SandboxOutputCoreError {
    /// Canonical Option B sandbox/replay error code string.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            SandboxOutputCoreError::InvalidIdentifier => E_OPTB_INVALID_IDENTIFIER,
            SandboxOutputCoreError::SandboxSetupFailed => E_OPTB_SANDBOX_SETUP_FAILED,
            SandboxOutputCoreError::InvalidPolicy => E_OPTB_INVALID_POLICY,
            SandboxOutputCoreError::SandboxResourceLimit => E_OPTB_SANDBOX_RESOURCE_LIMIT,
            SandboxOutputCoreError::SandboxEscapeOrFailed => E_OPTB_SANDBOX_ESCAPE_OR_FAILED,
            SandboxOutputCoreError::ExportQuotaExceeded => E_OPTB_EXPORT_QUOTA_EXCEEDED,
            SandboxOutputCoreError::ExportInvalid => E_OPTB_EXPORT_INVALID,
            SandboxOutputCoreError::ForbiddenCrossingArtifact => E_OPTB_FORBIDDEN_CROSSING_ARTIFACT,
            SandboxOutputCoreError::SealedExportTampered => E_OPTB_SEALED_EXPORT_TAMPERED,
            SandboxOutputCoreError::BindingMismatch => E_OPTB_BINDING_MISMATCH,
            SandboxOutputCoreError::ExpectedDefValueMismatch => {
                E_OPTB_EXPECTED_DEF_VALUE_MISMATCH_STR
            }
            SandboxOutputCoreError::SpecBindingDisconnected => E_OPTB_SPEC_BINDING_DISCONNECTED_STR,
            SandboxOutputCoreError::UnboundNonbaseConst => E_OPTB_UNBOUND_NONBASE_CONST_STR,
            SandboxOutputCoreError::NanodaFailed => E_OPTB_NANODA_FAILED,
            SandboxOutputCoreError::ConRonFailed => E_OPTB_CON_RON_FAILED,
            SandboxOutputCoreError::ParanoidFailed => E_OPTB_PARANOID_FAILED,
            SandboxOutputCoreError::ReplayIncomplete => E_RELEASE_OPTB_REPLAY_INCOMPLETE,
            SandboxOutputCoreError::UnpinnedKernel => E_WITNESS_UNPINNED_KERNEL,
            SandboxOutputCoreError::ConRonBackstopRejected => E_CON_RON_BACKSTOP_REJECTED,
            SandboxOutputCoreError::PinTableMalformed => E_OPTB_UNPINNED_BASE_DECL,
            SandboxOutputCoreError::PinBufferOverflow => E_OPTB_UNPINNED_BASE_DECL,
            SandboxOutputCoreError::ForbiddenAxiom => E_OPTB_FORBIDDEN_AXIOM,
            SandboxOutputCoreError::UnpinnedBaseDecl => E_OPTB_UNPINNED_BASE_DECL,
        }
    }
}

/// Compact `#![no_std]` ELF64 section metadata descriptor for verified auditing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElfSectionMeta {
    pub index: usize,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_entsize: u64,
    pub is_dynstr_name: bool,
}

/// Verified dynamic symtab/strtab binding extracted from `PT_DYNAMIC` + section headers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElfDynamicTableView {
    pub dt_symtab: u64,
    pub dt_strtab: u64,
    pub dt_strsz: u64,
    pub dynsym_idx: usize,
    pub dynstr_idx: usize,
    pub dynsym_count: u64,
}

/// Closed classification of PCC CLI subcommands.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccCliSubcommand {
    PropagateHash,
    VerifyStaticPvhEntry,
    CheckClaimRegistry,
    VerifyLmsEnvelope,
    BoundaryAudit,
    LegacyArchived(u8),
    Unknown,
}

/// Closed enum of `verify-lms-envelope --kind` variants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccLmsEnvelopeKind {
    Approval,
    Receipt,
    Raw,
}

impl PccLmsEnvelopeKind {
    /// Canonical lowercase string label.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            PccLmsEnvelopeKind::Approval => "approval",
            PccLmsEnvelopeKind::Receipt => "receipt",
            PccLmsEnvelopeKind::Raw => "raw",
        }
    }

    /// Canonical tag (`0` = Approval, `1` = Receipt, `2` = Raw).
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_lms_kind_tag(self)))]
    pub const fn tag(self) -> u8 {
        match self {
            PccLmsEnvelopeKind::Approval => 0u8,
            PccLmsEnvelopeKind::Receipt => 1u8,
            PccLmsEnvelopeKind::Raw => 2u8,
        }
    }
}

/// Parsed CLI argument indices for `verify-lms-envelope`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccLmsParsedIndices {
    pub kind: PccLmsEnvelopeKind,
    pub input_idx: usize,
    pub pubkey_idx: usize,
    pub pin_indices: [Option<usize>; 6],
}

/// Parsed CLI argument indices for `boundary-audit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccBoundaryAuditIndices {
    pub receipt_idx: usize,
    pub vermilion_idx: Option<usize>,
    pub out_idx: Option<usize>,
    pub artifact_idx: Option<usize>,
    pub claim_idx: Option<usize>,
}

/// Parsed CLI arguments for `verify-static-pvh-entry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccStaticPvhParsed {
    pub elf_idx: usize,
    pub vaddr: u64,
    pub len: u64,
    pub expected_b3_idx: Option<usize>,
    pub generation: u64,
}

/// Parsed CLI argument indices for `check-claim-registry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccClaimRegistryIndices {
    pub registry_idx: usize,
    pub out_adoc_idx: Option<usize>,
    pub require_kernel_count: usize,
}

/// Verified dual-stage `bwrap` sandbox execution plan for Option B elaboration + export.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SandboxStagePlan {
    pub has_base: bool,
    pub lp: &'static str,
    pub tmp_b: u64,
    pub s1_fsz: u64,
    pub s2_fsz: u64,
    pub s1_ms: u64,
    pub s2_ms: u64,
    pub cpu: u64,
    pub as_b: u64,
    pub nproc: u64,
    pub out_b: u64,
    pub max_e: usize,
}

/// Verified preflight rejection detail with precomputed label index, format mode, and UTF-8 line/col.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreflightRejectDetail {
    pub label_idx: usize,
    pub fmt_tag: u8,
    pub tok_start: usize,
    pub tok_end: usize,
    pub line: usize,
    pub col: usize,
}

/// Decoded single entry from a compressed Option B pinned base-closure table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PinTableEntry {
    pub key_len: usize,
    pub digest: [u8; 32],
    pub next_cursor: usize,
}

// ============================================================================
// 3. Three Private-Field Sealed Witnesses (+6 compile_fail,E0451 Doctests)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified PCC CLI policy
/// validators ([`verify_pcc_cli_flag_allowlist`], [`verify_lms_envelope_cli_args`],
/// [`verify_boundary_audit_cli_args`], [`verify_static_pvh_entry_cli_args`],
/// [`verify_check_claim_registry_cli_args`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness;
/// let _forged = VerifiedPccCliPolicyWitness {
///     subcommand_tag: 1,
///     arg_count: 4,
///     flag_pairs_checked: 2,
///     bool_flags_checked: 0,
///     lms_kind_tag: 0,
///     supplied_pin_mask: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness;
/// let _forged_lms = VerifiedPccCliPolicyWitness {
///     subcommand_tag: 3,
///     arg_count: 6,
///     flag_pairs_checked: 3,
///     bool_flags_checked: 0,
///     lms_kind_tag: 1,
///     supplied_pin_mask: 0x30,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPccCliPolicyWitness {
    subcommand_tag: u8,
    arg_count: usize,
    flag_pairs_checked: usize,
    bool_flags_checked: usize,
    lms_kind_tag: u8,
    supplied_pin_mask: u8,
}

impl VerifiedPccCliPolicyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_subcommand(*self)))]
    pub const fn subcommand_tag(&self) -> u8 {
        self.subcommand_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_arg_count(*self)))]
    pub const fn arg_count(&self) -> usize {
        self.arg_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_flag_pairs(*self)))]
    pub const fn flag_pairs_checked(&self) -> usize {
        self.flag_pairs_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_bool_flags(*self)))]
    pub const fn bool_flags_checked(&self) -> usize {
        self.bool_flags_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_lms_kind(*self)))]
    pub const fn lms_kind_tag(&self) -> u8 {
        self.lms_kind_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_cli_w_pin_mask(*self)))]
    pub const fn supplied_pin_mask(&self) -> u8 {
        self.supplied_pin_mask
    }
}

/// Non-forgeable private-field witness minted ONLY by verified toolchain pin
/// validators ([`verify_toolchain_binary_pin`], [`verify_lean_toolchain_pin_bundle`],
/// [`verify_independent_kernel_tools_pin_bundle`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness;
/// let _forged = VerifiedToolchainPinWitness {
///     tool_kind_index: 0,
///     actual_blake3_hex: [b'0'; 64],
///     actual_sha256_hex: [b'0'; 64],
///     matches_release_pin: true,
///     anchored_required: true,
///     pin_enforced: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness;
/// let _forged_bundle = VerifiedToolchainPinWitness {
///     tool_kind_index: 5,
///     actual_blake3_hex: [b'a'; 64],
///     actual_sha256_hex: [b'b'; 64],
///     matches_release_pin: true,
///     anchored_required: false,
///     pin_enforced: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedToolchainPinWitness {
    tool_kind_index: usize,
    actual_blake3_hex: [u8; 64],
    actual_sha256_hex: [u8; 64],
    matches_release_pin: bool,
    anchored_required: bool,
    pin_enforced: bool,
}

impl VerifiedToolchainPinWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tc_w_tool_index(*self)))]
    pub const fn tool_kind_index(&self) -> usize {
        self.tool_kind_index
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures *res == spec_tc_w_b3(*self)))]
    pub const fn actual_blake3_hex(&self) -> &[u8; 64] {
        &self.actual_blake3_hex
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures *res == spec_tc_w_sha(*self)))]
    pub const fn actual_sha256_hex(&self) -> &[u8; 64] {
        &self.actual_sha256_hex
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tc_w_matches_pin(*self)))]
    pub const fn matches_release_pin(&self) -> bool {
        self.matches_release_pin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tc_w_anchored(*self)))]
    pub const fn anchored_required(&self) -> bool {
        self.anchored_required
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tc_w_enforced(*self)))]
    pub const fn pin_enforced(&self) -> bool {
        self.pin_enforced
    }
}

/// Non-forgeable private-field witness minted ONLY by verified Option B sandbox,
/// crossing-file, ELF extraction, and triple-kernel output validators
/// ([`verify_sandbox_stage_exit_and_output`], [`verify_sandbox_crossing_file_output`],
/// [`verify_sealed_export_stream_and_meta`], [`verify_con_ron_backstop_output`],
/// [`verify_option_b_triple_kernel_outputs`], [`verify_elf_extracted_text_and_mint`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness;
/// let _forged = VerifiedSandboxOutputWitness {
///     export_blake3: [0u8; 32],
///     byte_len: 1024,
///     nanoda_decls: 10,
///     con_ron_decls: 10,
///     nanoda_stack_bytes: 8_388_608,
///     leanchecker_paranoid_passed: true,
///     crossing_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness;
/// let _forged_replay = VerifiedSandboxOutputWitness {
///     export_blake3: [0xffu8; 32],
///     byte_len: 0,
///     nanoda_decls: 1,
///     con_ron_decls: 1,
///     nanoda_stack_bytes: 0,
///     leanchecker_paranoid_passed: false,
///     crossing_verified: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSandboxOutputWitness {
    export_blake3: [u8; 32],
    byte_len: u64,
    nanoda_decls: usize,
    con_ron_decls: usize,
    nanoda_stack_bytes: u64,
    leanchecker_paranoid_passed: bool,
    crossing_verified: bool,
}

impl VerifiedSandboxOutputWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_blake3(*self)))]
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_byte_len(*self)))]
    pub const fn byte_len(&self) -> u64 {
        self.byte_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_nanoda_decls(*self)))]
    pub const fn nanoda_decls(&self) -> usize {
        self.nanoda_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_con_ron_decls(*self)))]
    pub const fn con_ron_decls(&self) -> usize {
        self.con_ron_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_stack(*self)))]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_paranoid(*self)))]
    pub const fn leanchecker_paranoid_passed(&self) -> bool {
        self.leanchecker_paranoid_passed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbx_w_crossing(*self)))]
    pub const fn crossing_verified(&self) -> bool {
        self.crossing_verified
    }
}

// ============================================================================
// 4. Verus Pure Specifications & Universal Refutation / Soundness Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_cli_w_subcommand(w: VerifiedPccCliPolicyWitness) -> u8 {
    w.subcommand_tag
}
pub closed spec fn spec_cli_w_arg_count(w: VerifiedPccCliPolicyWitness) -> usize {
    w.arg_count
}
pub closed spec fn spec_cli_w_flag_pairs(w: VerifiedPccCliPolicyWitness) -> usize {
    w.flag_pairs_checked
}
pub closed spec fn spec_cli_w_bool_flags(w: VerifiedPccCliPolicyWitness) -> usize {
    w.bool_flags_checked
}
pub closed spec fn spec_cli_w_lms_kind(w: VerifiedPccCliPolicyWitness) -> u8 {
    w.lms_kind_tag
}
pub closed spec fn spec_cli_w_pin_mask(w: VerifiedPccCliPolicyWitness) -> u8 {
    w.supplied_pin_mask
}

pub closed spec fn spec_tc_w_tool_index(w: VerifiedToolchainPinWitness) -> usize {
    w.tool_kind_index
}
pub closed spec fn spec_tc_w_b3(w: VerifiedToolchainPinWitness) -> [u8; 64] {
    w.actual_blake3_hex
}
pub closed spec fn spec_tc_w_sha(w: VerifiedToolchainPinWitness) -> [u8; 64] {
    w.actual_sha256_hex
}
pub closed spec fn spec_tc_w_matches_pin(w: VerifiedToolchainPinWitness) -> bool {
    w.matches_release_pin
}
pub closed spec fn spec_tc_w_anchored(w: VerifiedToolchainPinWitness) -> bool {
    w.anchored_required
}
pub closed spec fn spec_tc_w_enforced(w: VerifiedToolchainPinWitness) -> bool {
    w.pin_enforced
}

pub closed spec fn spec_sbx_w_blake3(w: VerifiedSandboxOutputWitness) -> [u8; 32] {
    w.export_blake3
}
pub closed spec fn spec_sbx_w_byte_len(w: VerifiedSandboxOutputWitness) -> u64 {
    w.byte_len
}
pub closed spec fn spec_sbx_w_nanoda_decls(w: VerifiedSandboxOutputWitness) -> usize {
    w.nanoda_decls
}
pub closed spec fn spec_sbx_w_con_ron_decls(w: VerifiedSandboxOutputWitness) -> usize {
    w.con_ron_decls
}
pub closed spec fn spec_sbx_w_stack(w: VerifiedSandboxOutputWitness) -> u64 {
    w.nanoda_stack_bytes
}
pub closed spec fn spec_sbx_w_paranoid(w: VerifiedSandboxOutputWitness) -> bool {
    w.leanchecker_paranoid_passed
}
pub closed spec fn spec_sbx_w_crossing(w: VerifiedSandboxOutputWitness) -> bool {
    w.crossing_verified
}

pub open spec fn spec_is_ascii_ws_byte(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0bu8 || b == 0x0cu8
}

pub open spec fn spec_is_utf8_cont(b: u8) -> bool {
    (b & 0xc0u8) == 0x80u8
}

pub open spec fn spec_is_ascii_digit(b: u8) -> bool {
    0x30u8 <= b && b <= 0x39u8
}

pub open spec fn spec_is_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x61u8 <= b && b <= 0x66u8)
        || (0x41u8 <= b && b <= 0x46u8)
}

pub open spec fn spec_elf_slice_in_bounds(buf_len: usize, off: u64, len: u64) -> bool {
    off <= buf_len as u64
        && len <= buf_len as u64
        && (off as int) + (len as int) <= (buf_len as int)
}

pub open spec fn spec_budget_charge_ok(used: usize, delta: usize, max: usize) -> bool {
    (used as int) + (delta as int) <= (max as int)
}

pub open spec fn spec_lms_kind_tag(k: PccLmsEnvelopeKind) -> u8 {
    match k {
        PccLmsEnvelopeKind::Approval => 0u8,
        PccLmsEnvelopeKind::Receipt => 1u8,
        PccLmsEnvelopeKind::Raw => 2u8,
    }
}

pub open spec fn spec_tool_kind_index(k: ToolchainToolKind) -> usize {
    match k {
        ToolchainToolKind::LeanBin => 0,
        ToolchainToolKind::LibLeanShared => 1,
        ToolchainToolKind::LibInitShared => 2,
        ToolchainToolKind::LeanExport => 3,
        ToolchainToolKind::NanodaBin => 4,
        ToolchainToolKind::ConRon => 5,
        ToolchainToolKind::LeanCheckerParanoid => 6,
    }
}

pub open spec fn spec_lms_pin_allowed(pin_idx: int, kind_tag: u8) -> bool {
    (0 <= pin_idx < 4 && kind_tag == 0u8) || (4 <= pin_idx < 6 && kind_tag == 1u8)
}

pub open spec fn spec_triple_kernel_output_sound(
    w: VerifiedSandboxOutputWitness,
    expected_dag: usize,
    expected_top: usize,
) -> bool {
    spec_sbx_w_stack(w) == OPTB_REQUIRED_NANODA_STACK_BYTES
        && spec_sbx_w_nanoda_decls(w) == expected_dag
        && spec_sbx_w_nanoda_decls(w) > 0
        && spec_sbx_w_con_ron_decls(w) == expected_top
        && spec_sbx_w_con_ron_decls(w) > 0
        && spec_sbx_w_paranoid(w)
}

pub open spec fn spec_cli_witness_partition(w: VerifiedPccCliPolicyWitness) -> bool {
    2 * (spec_cli_w_flag_pairs(w) as int) + (spec_cli_w_bool_flags(w) as int)
        == (spec_cli_w_arg_count(w) as int)
}

pub open spec fn spec_pin_bundle_strict(w: VerifiedToolchainPinWitness) -> bool {
    spec_tc_w_enforced(w) && spec_tc_w_matches_pin(w) && spec_tc_w_anchored(w)
}

pub open spec fn spec_sandbox_stage_plan_valid(p: SandboxStagePlan) -> bool {
    p.tmp_b >= OPTB_TMPFS_MIN_BYTES
        && p.tmp_b <= OPTB_TMPFS_MAX_BYTES
        && p.s2_fsz >= OPTB_STAGE2_MIN_FSIZE_BYTES
        && p.cpu > 0
        && p.s1_ms > 0
        && p.s2_ms > 0
        && p.max_e > 0
}

pub open spec fn spec_half_open_disjoint(a: HalfOpenInterval, b: HalfOpenInterval) -> bool {
    !(a.lo < b.hi && a.hi > b.lo)
}

/// Proves UTF-8 ASCII bytes (`< 0x80`) are never continuation bytes.
pub proof fn lemma_ascii_never_utf8_continuation(b: u8)
    requires
        b < 0x80u8,
    ensures
        !spec_is_utf8_cont(b),
{
    assert((b & 0xc0u8) == 0u8 || (b & 0xc0u8) == 0x40u8) by (bit_vector)
        requires b < 0x80u8;
}

/// Proves UTF-8 continuation bytes always lie in `[0x80, 0xBF]`.
pub proof fn lemma_utf8_continuation_range(b: u8)
    ensures
        spec_is_utf8_cont(b) <==> (0x80u8 <= b && b <= 0xbfu8),
{
    assert(((b & 0xc0u8) == 0x80u8) <==> (0x80u8 <= b && b <= 0xbfu8)) by (bit_vector);
}

/// Proves any ELF slice whose offset exceeds buffer length is rejected.
pub proof fn lemma_elf_slice_oob_offset_rejected(buf_len: usize, off: u64, len: u64)
    requires
        off > buf_len as u64,
    ensures
        !spec_elf_slice_in_bounds(buf_len, off, len),
{
}

/// Proves any ELF slice whose sum overflows buffer length is rejected.
pub proof fn lemma_elf_slice_oob_sum_rejected(buf_len: usize, off: u64, len: u64)
    requires
        (off as int) + (len as int) > buf_len as int,
    ensures
        !spec_elf_slice_in_bounds(buf_len, off, len),
{
}

/// Proves budget charge strictly enforces upper bound without wraparound.
pub proof fn lemma_budget_overflow_rejected(used: usize, delta: usize, max: usize)
    requires
        (used as int) + (delta as int) > max as int,
    ensures
        !spec_budget_charge_ok(used, delta, max),
{
}

/// Proves `Raw` LMS envelope kind (`tag == 2`) forbids all 6 pin flags.
pub proof fn lemma_raw_lms_kind_forbids_all_pins(pin_idx: int)
    requires
        0 <= pin_idx < 6,
    ensures
        !spec_lms_pin_allowed(pin_idx, 2u8),
{
}

/// Proves `Approval` LMS envelope kind (`tag == 0`) forbids receipt pin flags (`4..6`).
pub proof fn lemma_approval_lms_kind_forbids_receipt_pins(pin_idx: int)
    requires
        4 <= pin_idx < 6,
    ensures
        !spec_lms_pin_allowed(pin_idx, 0u8),
{
}

/// Proves `Receipt` LMS envelope kind (`tag == 1`) forbids approval pin flags (`0..4`).
pub proof fn lemma_receipt_lms_kind_forbids_approval_pins(pin_idx: int)
    requires
        0 <= pin_idx < 4,
    ensures
        !spec_lms_pin_allowed(pin_idx, 1u8),
{
}

/// Proves half-open interval disjointness is symmetric.
pub proof fn lemma_half_open_disjoint_symmetric(a: HalfOpenInterval, b: HalfOpenInterval)
    ensures
        spec_half_open_disjoint(a, b) <==> spec_half_open_disjoint(b, a),
{
}

/// Proves adjacent half-open intervals `[a, b)` and `[b, c)` are disjoint.
pub proof fn lemma_adjacent_half_open_disjoint(a: u64, b: u64, c: u64)
    requires
        a <= b,
        b <= c,
    ensures
        spec_half_open_disjoint(HalfOpenInterval { lo: a, hi: b }, HalfOpenInterval { lo: b, hi: c }),
{
}

/// Proves overlapping non-empty half-open intervals fail disjointness.
pub proof fn lemma_overlapping_half_open_rejected(a: HalfOpenInterval, b: HalfOpenInterval, x: u64)
    requires
        a.lo <= x && x < a.hi,
        b.lo <= x && x < b.hi,
    ensures
        !spec_half_open_disjoint(a, b),
{
}

/// Proves any non-8 MiB `nanoda_bin` stack violates triple-kernel output soundness.
pub proof fn lemma_non_8mib_stack_unsound(
    w: VerifiedSandboxOutputWitness,
    expected_dag: usize,
    expected_top: usize,
)
    requires
        spec_sbx_w_stack(w) != 8_388_608u64,
    ensures
        !spec_triple_kernel_output_sound(w, expected_dag, expected_top),
{
}

/// Proves failed `leanchecker-paranoid` violates triple-kernel output soundness.
pub proof fn lemma_failed_paranoid_unsound(
    w: VerifiedSandboxOutputWitness,
    expected_dag: usize,
    expected_top: usize,
)
    requires
        !spec_sbx_w_paranoid(w),
    ensures
        !spec_triple_kernel_output_sound(w, expected_dag, expected_top),
{
}

/// Proves zero `nanoda_bin` declarations violates triple-kernel output soundness.
pub proof fn lemma_zero_nanoda_decls_unsound(
    w: VerifiedSandboxOutputWitness,
    expected_dag: usize,
    expected_top: usize,
)
    requires
        spec_sbx_w_nanoda_decls(w) == 0,
    ensures
        !spec_triple_kernel_output_sound(w, expected_dag, expected_top),
{
}

/// Proves zero `con-ron` declarations violates triple-kernel output soundness.
pub proof fn lemma_zero_con_ron_decls_unsound(
    w: VerifiedSandboxOutputWitness,
    expected_dag: usize,
    expected_top: usize,
)
    requires
        spec_sbx_w_con_ron_decls(w) == 0,
    ensures
        !spec_triple_kernel_output_sound(w, expected_dag, expected_top),
{
}

/// Proves every decimal digit is also a valid hexadecimal digit.
pub proof fn lemma_ascii_digit_is_hex(b: u8)
    requires
        spec_is_ascii_digit(b),
    ensures
        spec_is_hex_digit(b),
{
}

/// Proves CLI witness flag-pair + bool-flag count never exceeds total arg count.
pub proof fn lemma_cli_witness_counts_bounded(w: VerifiedPccCliPolicyWitness)
    requires
        spec_cli_witness_partition(w),
    ensures
        spec_cli_w_flag_pairs(w) <= spec_cli_w_arg_count(w),
        spec_cli_w_bool_flags(w) <= spec_cli_w_arg_count(w),
{
}

/// Proves strict toolchain bundle implies anchored release pin match.
pub proof fn lemma_strict_pin_bundle_requires_anchor_and_match(w: VerifiedToolchainPinWitness)
    requires
        spec_pin_bundle_strict(w),
    ensures
        spec_tc_w_anchored(w),
        spec_tc_w_matches_pin(w),
        spec_tc_w_enforced(w),
{
}

/// Proves sandbox stage plan tmpfs clamp always stays within `[1 MiB, 64 MiB]`.
pub proof fn lemma_stage_plan_tmpfs_bounded(p: SandboxStagePlan)
    requires
        spec_sandbox_stage_plan_valid(p),
    ensures
        1_048_576u64 <= p.tmp_b && p.tmp_b <= 67_108_864u64,
{
}

} // verus!

// ============================================================================
// 5. Verified `#![no_std]` ELF64 Strtab, Symtab, Dynamic & Relocation Core
// ============================================================================

/// Check whether a single byte is ASCII whitespace (` `, `\t`, `\n`, `\r`, `\x0b`, `\x0c`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ascii_ws_byte(b),
))]
pub const fn is_ascii_ws_byte(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0bu8 || b == 0x0cu8
}

/// Check whether a byte is a UTF-8 continuation byte (`0x80..=0xBF`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_utf8_cont(b),
))]
pub const fn is_utf8_continuation_byte(b: u8) -> bool {
    (b & 0xc0u8) == 0x80u8
}

/// Trim leading and trailing ASCII whitespace, returning `(start, end)` bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 <= res.1,
        res.1 <= raw@.len(),
))]
pub fn trim_ascii_ws_bounds(raw: &[u8]) -> UsizePair {
    let mut start: usize = 0;
    let mut end: usize = raw.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end,
            end <= raw@.len(),
        decreases end - start,
    ))]
    while start < end && is_ascii_ws_byte(raw[start]) {
        start = start + 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end,
            end <= raw@.len(),
        decreases end - start,
    ))]
    while end > start && is_ascii_ws_byte(raw[end - 1]) {
        end = end - 1;
    }
    (start, end)
}

/// Verify a target symbol function name is non-empty after trimming ASCII whitespace.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => true,
            Err(PccElfCoreCliError::InvalidFnName) => true,
            Err(_) => false,
        }
))]
pub fn verify_fn_name_nonempty_trimmed(fn_name: &[u8]) -> Result<(), PccElfCoreCliError> {
    let (s, e) = trim_ascii_ws_bounds(fn_name);
    if s >= e {
        Err(PccElfCoreCliError::InvalidFnName)
    } else {
        Ok(())
    }
}

/// Checked `u64` addition returning a typed ELF error on overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => v as int == (a as int) + (b as int),
            Err(e) => e == err && (a as int) + (b as int) > u64::MAX as int,
        }
))]
pub const fn checked_add_u64_elf(
    a: u64,
    b: u64,
    err: PccElfCoreCliError,
) -> Result<u64, PccElfCoreCliError> {
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err(err),
    }
}

/// Checked `u64` subtraction returning a typed ELF error on underflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => a >= b && v as int == (a as int) - (b as int),
            Err(e) => e == err && a < b,
        }
))]
pub const fn checked_sub_u64_elf(
    a: u64,
    b: u64,
    err: PccElfCoreCliError,
) -> Result<u64, PccElfCoreCliError> {
    match a.checked_sub(b) {
        Some(v) => Ok(v),
        None => Err(err),
    }
}

/// Checked slice bounds `(start, end)` from `(u64 offset, u64 len)` within `buf_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e)) => {
                s <= e && e <= buf_len
                    && s as u64 == off
                    && (e - s) as u64 == len
                    && spec_elf_slice_in_bounds(buf_len, off, len)
            }
            Err(e) => e == err,
        }
))]
pub fn checked_slice_bounds_u64(
    buf_len: usize,
    off: u64,
    len: u64,
    err: PccElfCoreCliError,
) -> Result<UsizePair, PccElfCoreCliError> {
    if off > buf_len as u64 || len > buf_len as u64 {
        return Err(err);
    }
    let s = off as usize;
    let n = len as usize;
    if n > buf_len - s {
        return Err(err);
    }
    Ok((s, s + n))
}

/// Build an optional non-empty half-open interval `[lo, lo + len)` with overflow check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(None) => len == 0,
            Ok(Some(iv)) => len > 0 && iv.lo == lo && iv.hi as int == (lo as int) + (len as int),
            Err(PccElfCoreCliError::LoaderViewMismatch) => {
                len > 0 && (lo as int) + (len as int) > u64::MAX as int
            }
            Err(_) => false,
        }
))]
pub const fn checked_half_open_interval(
    lo: u64,
    len: u64,
) -> Result<Option<HalfOpenInterval>, PccElfCoreCliError> {
    if len == 0 {
        return Ok(None);
    }
    match lo.checked_add(len) {
        Some(hi) => Ok(Some(HalfOpenInterval { lo, hi })),
        None => Err(PccElfCoreCliError::LoaderViewMismatch),
    }
}

/// Charge a monotone parser budget (`symtab` / `strtab` / `reloc`) without wraparound.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => spec_budget_charge_ok(used, delta, max)
                && next as int == (used as int) + (delta as int)
                && next <= max,
            Err(e) => e == err && !spec_budget_charge_ok(used, delta, max),
        }
))]
pub const fn charge_elf_budget(
    used: usize,
    delta: usize,
    max: usize,
    err: PccElfCoreCliError,
) -> Result<usize, PccElfCoreCliError> {
    match used.checked_add(delta) {
        Some(next) if next <= max => Ok(next),
        _ => Err(err),
    }
}

/// Compute maximum symbol-scan budget for an ELF file of length `file_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == file_len / ELF64_SYM_SIZE,
))]
pub const fn elf_sym_budget_max(file_len: usize) -> usize {
    file_len / ELF64_SYM_SIZE
}

/// Compute maximum relocation-scan budget for an ELF file of length `file_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= file_len,
))]
pub const fn elf_reloc_budget_max(file_len: usize) -> usize {
    if file_len > usize::MAX / 2 {
        usize::MAX
    } else {
        file_len * 2
    }
}

/// Validate a section header's file-backed data span (`SHT_NOBITS` or zero size -> `(0, 0)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e)) => s <= e && e <= file_len,
            Err(PccElfCoreCliError::NotElf64) => true,
            Err(_) => false,
        }
))]
pub fn validate_shdr_data_span(
    file_len: usize,
    sh_type: u32,
    sh_offset: u64,
    sh_size: u64,
) -> Result<UsizePair, PccElfCoreCliError> {
    if sh_type == SHT_NOBITS || sh_size == 0 {
        Ok((0, 0))
    } else {
        checked_slice_bounds_u64(file_len, sh_offset, sh_size, PccElfCoreCliError::NotElf64)
    }
}

/// Validate `SHT_SYMTAB_SHNDX` (`18`) uniqueness per linked symbol table.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(is_shndx) => is_shndx <==> (sh_type == PCC_SHT_SYMTAB_SHNDX && !already_present),
            Err(PccElfCoreCliError::SymtabInvalid) => {
                sh_type == PCC_SHT_SYMTAB_SHNDX && already_present
            }
            Err(_) => false,
        }
))]
pub const fn check_symtab_shndx_insert(
    sh_type: u32,
    already_present: bool,
) -> Result<bool, PccElfCoreCliError> {
    if sh_type == PCC_SHT_SYMTAB_SHNDX {
        if already_present {
            Err(PccElfCoreCliError::SymtabInvalid)
        } else {
            Ok(true)
        }
    } else {
        Ok(false)
    }
}

/// Validate one RFC 3629 UTF-8 codepoint or maximal ill-formed subpart at `raw[pos..z]`.
/// Returns `(is_valid, step_len)` with `1 <= step_len <= 4` and `pos + step_len <= z`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        z <= raw@.len(),
        pos < z,
    ensures
        1 <= res.1 && res.1 <= 4,
        pos + res.1 <= z,
))]
pub fn utf8_step_in_slice(raw: &[u8], pos: usize, z: usize) -> (bool, usize) {
    let b0 = raw[pos];
    if b0 < 0x80u8 {
        return (true, 1);
    }
    if b0 >= 0xc2u8 && b0 <= 0xdfu8 {
        if pos + 1 < z && is_utf8_continuation_byte(raw[pos + 1]) {
            return (true, 2);
        }
        return (false, 1);
    }
    if b0 == 0xe0u8 {
        if pos + 1 < z && raw[pos + 1] >= 0xa0u8 && raw[pos + 1] <= 0xbfu8 {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                return (true, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    if (b0 >= 0xe1u8 && b0 <= 0xecu8) || (b0 >= 0xeeu8 && b0 <= 0xefu8) {
        if pos + 1 < z && is_utf8_continuation_byte(raw[pos + 1]) {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                return (true, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    if b0 == 0xedu8 {
        if pos + 1 < z && raw[pos + 1] >= 0x80u8 && raw[pos + 1] <= 0x9fu8 {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                return (true, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    if b0 == 0xf0u8 {
        if pos + 1 < z && raw[pos + 1] >= 0x90u8 && raw[pos + 1] <= 0xbfu8 {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                if pos + 3 < z && is_utf8_continuation_byte(raw[pos + 3]) {
                    return (true, 4);
                }
                return (false, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    if b0 >= 0xf1u8 && b0 <= 0xf3u8 {
        if pos + 1 < z && is_utf8_continuation_byte(raw[pos + 1]) {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                if pos + 3 < z && is_utf8_continuation_byte(raw[pos + 3]) {
                    return (true, 4);
                }
                return (false, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    if b0 == 0xf4u8 {
        if pos + 1 < z && raw[pos + 1] >= 0x80u8 && raw[pos + 1] <= 0x8fu8 {
            if pos + 2 < z && is_utf8_continuation_byte(raw[pos + 2]) {
                if pos + 3 < z && is_utf8_continuation_byte(raw[pos + 3]) {
                    return (true, 4);
                }
                return (false, 3);
            }
            return (false, 2);
        }
        return (false, 1);
    }
    (false, 1)
}

/// Build an O(1) NUL-terminated UTF-8 suffix index for an ELF string table in O(N) time.
///
/// For each offset `o < raw.len()`, `out_nul_end[o]` is `0` if `raw[o..]` is not a valid
/// NUL-terminated UTF-8 string starting on a char boundary, or `z + 1` where `raw[o..z]`
/// is valid UTF-8 and `raw[z] == 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out_nul_end)@.len() == raw@.len(),
        raw@.len() < usize::MAX,
    ensures
        final(out_nul_end)@.len() == raw@.len(),
        forall|k: int| 0 <= k < final(out_nul_end)@.len() ==> {
            let v = #[trigger] final(out_nul_end)@[k];
            v == 0 || (k < v && v <= raw@.len() && raw@[v - 1] == 0u8)
        },
))]
pub fn index_elf_strtab_utf8(raw: &[u8], out_nul_end: &mut [usize]) {
    let n = raw.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            out_nul_end@.len() == n,
            i <= n,
            forall|k: int| 0 <= k < i as int ==> out_nul_end@[k] == 0,
        decreases n - i,
    ))]
    while i < n {
        out_nul_end[i] = 0;
        i = i + 1;
    }
    let mut s: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            n < usize::MAX,
            out_nul_end@.len() == n,
            s <= n,
            forall|k: int| 0 <= k < n as int ==> {
                let v = #[trigger] out_nul_end@[k];
                v == 0 || (k < v && v <= n && raw@[v - 1] == 0u8)
            },
        decreases n - s,
    ))]
    while s < n {
        let mut z: usize = s;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s <= z && z <= n,
                n == raw@.len(),
            decreases n - z,
        ))]
        while z < n && raw[z] != 0u8 {
            z = z + 1;
        }
        if z >= n {
            break;
        }
        let mut c: usize = s;
        let mut pos: usize = s;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s <= c && c <= pos && pos <= z && z < n,
                n == raw@.len(),
            decreases z - pos,
        ))]
        while pos < z {
            let (ok_ch, step) = utf8_step_in_slice(raw, pos, z);
            pos = pos + step;
            if !ok_ch {
                c = pos;
            }
        }
        let mut o: usize = c;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= o && o <= z + 1 && z < n,
                n == raw@.len(),
                n < usize::MAX,
                out_nul_end@.len() == n,
                raw@[z as int] == 0u8,
                forall|k: int| 0 <= k < n as int ==> {
                    let v = #[trigger] out_nul_end@[k];
                    v == 0 || (k < v && v <= n && raw@[v - 1] == 0u8)
                },
            decreases (z + 1) - o,
        ))]
        while o <= z {
            if o == z || !is_utf8_continuation_byte(raw[o]) {
                out_nul_end[o] = z + 1;
            }
            o = o + 1;
        }
        s = z + 1;
    }
}

/// Look up an optional `(start, end)` UTF-8 byte span from a pre-indexed strtab table.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((s, e)) => s == offset && s <= e && e < nul_end@.len(),
            None => true,
        }
))]
pub fn strtab_lookup_span(nul_end: &[usize], offset: usize) -> Option<UsizePair> {
    if offset >= nul_end.len() {
        return None;
    }
    let v = nul_end[offset];
    if v == 0 || v <= offset || v > nul_end.len() {
        None
    } else {
        Some((offset, v - 1))
    }
}

/// Require a valid `(start, end)` UTF-8 byte span from a pre-indexed strtab table.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e)) => s == offset && s <= e && e < nul_end@.len(),
            Err(PccElfCoreCliError::InvalidDynstrName) => true,
            Err(_) => false,
        }
))]
pub fn strtab_require_span(
    nul_end: &[usize],
    offset: usize,
) -> Result<UsizePair, PccElfCoreCliError> {
    match strtab_lookup_span(nul_end, offset) {
        Some(sp) => Ok(sp),
        None => Err(PccElfCoreCliError::InvalidDynstrName),
    }
}

/// Search an ELF64 symbol table for `target_name` with strict IFUNC, duplicate, weak,
/// budget, and `SHN_XINDEX` enforcement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        strtab_raw@.len() == strtab_nul_end@.len(),
    ensures
        match res {
            Ok((_, next_budget)) => next_budget <= budget_max,
            Err(_) => true,
        }
))]
pub fn find_elf64_symbol_in_symtab(
    st_data: &[u8],
    sh_entsize: u64,
    strtab_raw: &[u8],
    strtab_nul_end: &[usize],
    shndx_data: Option<&[u8]>,
    target_name: &[u8],
    strict: bool,
    budget_used: usize,
    budget_max: usize,
) -> Result<SymSearchOut, PccElfCoreCliError> {
    let n = match validate_symtab_count(sh_entsize, st_data.len()) {
        Ok(c) => c,
        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
    };
    let next_budget = match charge_elf_budget(
        budget_used,
        n,
        budget_max,
        PccElfCoreCliError::SymtabBudgetExceeded,
    ) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let mut hits: usize = 0;
    let mut out: Option<SymResolveOut> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n as nat == st_data@.len() / (ELF64_SYM_SIZE as nat),
            strtab_raw@.len() == strtab_nul_end@.len(),
            next_budget <= budget_max,
        decreases n - i,
    ))]
    while i < n {
        let sym_off = match i.checked_mul(ELF64_SYM_SIZE) {
            Some(v) => v,
            None => return Err(PccElfCoreCliError::SymtabInvalid),
        };
        let r = match parse_elf64_sym(st_data, sym_off) {
            Ok(sym) => sym,
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        };
        let nm_span = if strict {
            match strtab_require_span(strtab_nul_end, r.st_name as usize) {
                Ok(sp) => Some(sp),
                Err(e) => return Err(e),
            }
        } else {
            strtab_lookup_span(strtab_nul_end, r.st_name as usize)
        };
        let is_match = match nm_span {
            Some((s, e)) => bytes_eq_slice(&strtab_raw[s..e], target_name),
            None => false,
        };
        if (r.st_info & 0x0fu8) == STT_GNU_IFUNC {
            if is_match {
                return Err(PccElfCoreCliError::IfuncForbidden);
            } else {
                return Err(PccElfCoreCliError::ViewCore(
                    ElfViewCoreError::IfuncForbidden,
                ));
            }
        }
        if is_match {
            hits = hits.saturating_add(1);
            if hits > 1 {
                return Err(PccElfCoreCliError::DuplicateSymbol);
            }
            if (r.st_info >> 4) == STB_WEAK {
                return Err(PccElfCoreCliError::WeakSymbolForbidden);
            }
            if r.st_shndx != 0u16 {
                let sec = if r.st_shndx == SHN_XINDEX {
                    let xoff = match i.checked_mul(4) {
                        Some(v) => v,
                        None => return Err(PccElfCoreCliError::SymtabInvalid),
                    };
                    let xval = match shndx_data {
                        Some(tbl) => match read_u32_le(tbl, xoff) {
                            Some(v) => v,
                            None => return Err(PccElfCoreCliError::SymtabInvalid),
                        },
                        None => return Err(PccElfCoreCliError::SymtabInvalid),
                    };
                    xval as usize
                } else {
                    match resolve_sym_section_index(r.st_shndx, i, shndx_data) {
                        Ok(idx) => idx,
                        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
                    }
                };
                out = Some((i, sec, r));
            }
        }
        i = i + 1;
    }
    Ok((out, next_budget))
}

/// Audit PHDR policy, extract all `PT_LOAD` entries into `out_loads`, and verify PT_LOAD geometry.
/// Returns `(pt_load_count, pt_dynamic_count)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(out_loads)@.len() >= phnum,
    ensures
        match res {
            Ok((lc, _)) => lc <= phnum && lc <= final(out_loads)@.len(),
            Err(_) => true,
        }
))]
pub fn audit_phdrs_and_extract_loads(
    elf_bytes: &[u8],
    e_type: u16,
    e_machine: u16,
    e_phoff: usize,
    phnum: usize,
    loader_view_only: bool,
    out_loads: &mut [PtLoadEntry],
) -> Result<PhdrAuditOut, PccElfCoreCliError> {
    let phent = ELF64_PHENTSIZE as usize;
    if phnum > 0 {
        let tbl_bytes = match phnum.checked_mul(phent) {
            Some(v) => v,
            None => return Err(PccElfCoreCliError::LoaderViewMismatch),
        };
        if e_phoff > elf_bytes.len() || tbl_bytes > elf_bytes.len() - e_phoff {
            return Err(PccElfCoreCliError::LoaderViewMismatch);
        }
    }
    if let Err(e) = audit_phdr_table_policy(
        elf_bytes,
        e_type,
        e_machine,
        e_phoff,
        phnum,
        loader_view_only,
    ) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    let mut lc: usize = 0;
    let mut dc: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= phnum,
            lc <= i,
            dc <= i,
            out_loads@.len() >= phnum,
        decreases phnum - i,
    ))]
    while i < phnum {
        let off = match i.checked_mul(phent) {
            Some(delta) => match e_phoff.checked_add(delta) {
                Some(v) => v,
                None => return Err(PccElfCoreCliError::LoaderViewMismatch),
            },
            None => return Err(PccElfCoreCliError::LoaderViewMismatch),
        };
        let p = match parse_elf64_phdr_entry(elf_bytes, off) {
            Ok(v) => v,
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        };
        if p.p_type == PT_LOAD {
            out_loads[lc] = PtLoadEntry {
                p_flags: p.p_flags,
                p_offset: p.p_offset,
                p_vaddr: p.p_vaddr,
                p_paddr: p.p_paddr,
                p_filesz: p.p_filesz,
                p_memsz: p.p_memsz,
            };
            lc = lc + 1;
        } else if p.p_type == PT_DYNAMIC {
            dc = dc + 1;
        }
        i = i + 1;
    }
    if let Err(e) = validate_pt_load_geometry(&out_loads[0..lc], elf_bytes.len() as u64) {
        return Err(PccElfCoreCliError::ViewCore(map_pt_load_geometry_err(
            e,
            &out_loads[0..lc],
        )));
    }
    Ok((lc, dc))
}

/// Audit all loaded sections and return the first `SHT_DYNSYM` index.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(idx) => idx < metas@.len(),
            Err(_) => true,
        }
))]
pub fn audit_loaded_sections_and_find_dynsym(
    metas: &[ElfSectionMeta],
    section_names: &[&[u8]],
) -> Result<usize, PccElfCoreCliError> {
    if metas.len() != section_names.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= metas@.len(),
            metas@.len() == section_names@.len(),
            match found {
                Some(idx) => idx < i,
                None => true,
            },
        decreases metas@.len() - i,
    ))]
    while i < metas.len() {
        let m = metas[i];
        if let Err(e) = audit_loaded_section_policy(m.sh_type, m.sh_size, section_names[i]) {
            return Err(PccElfCoreCliError::ViewCore(e));
        }
        if m.sh_type == SHT_DYNSYM && found.is_none() {
            found = Some(i);
        }
        i = i + 1;
    }
    match found {
        Some(idx) => Ok(idx),
        None => Err(PccElfCoreCliError::DynsymMissing),
    }
}

/// Verify `PT_DYNAMIC` symtab/strtab tag consistency against section headers & `.dynstr` extent.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        dynsym_idx < metas@.len(),
    ensures
        match res {
            Ok(v) => v.dynsym_idx == dynsym_idx && v.dynstr_idx < metas@.len() && v.dt_strsz > 0,
            Err(_) => true,
        }
))]
pub fn verify_dynamic_symtab_strtab_binding(
    tags: &ParsedDynamicTags,
    metas: &[ElfSectionMeta],
    dynsym_idx: usize,
    dynsym_data_len: usize,
) -> Result<ElfDynamicTableView, PccElfCoreCliError> {
    let dt_symtab = match tags.dt_symtab {
        Some(v) => v,
        None => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    let dt_strtab = match tags.dt_strtab {
        Some(v) => v,
        None => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    let dt_strsz = match tags.dt_strsz {
        Some(v) if v > 0 => v,
        _ => return Err(PccElfCoreCliError::DynstrExtentMismatch),
    };
    let ds = metas[dynsym_idx];
    let dynstr_idx = ds.sh_link as usize;
    if dynstr_idx >= metas.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let dr = metas[dynstr_idx];
    if dr.sh_type != SHT_STRTAB {
        return Err(PccElfCoreCliError::StrtabMissing);
    }
    if ds.sh_addr != dt_symtab || dr.sh_addr != dt_strtab {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    if dr.sh_size != dt_strsz {
        return Err(PccElfCoreCliError::DynstrExtentMismatch);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= metas@.len(),
        decreases metas@.len() - i,
    ))]
    while i < metas.len() {
        let s = metas[i];
        if s.is_dynstr_name && (s.sh_addr != dt_strtab || s.sh_size != dt_strsz) {
            return Err(PccElfCoreCliError::DynstrExtentMismatch);
        }
        i = i + 1;
    }
    let ns = match validate_symtab_count(ds.sh_entsize, dynsym_data_len) {
        Ok(c) => c as u64,
        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
    };
    Ok(ElfDynamicTableView {
        dt_symtab,
        dt_strtab,
        dt_strsz,
        dynsym_idx,
        dynstr_idx,
        dynsym_count: ns,
    })
}

/// Verify symtab vs dynsym consistency for a loaded symbol (`st_value`, `st_size`, section index).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (a_val == b_val && a_sz == b_sz && a_sec == b_sec),
))]
pub const fn verify_loaded_symtab_match(
    a_val: u64,
    a_sz: u64,
    a_sec: usize,
    b_val: u64,
    b_sz: u64,
    b_sec: usize,
) -> Result<(), PccElfCoreCliError> {
    if a_val == b_val && a_sz == b_sz && a_sec == b_sec {
        Ok(())
    } else {
        Err(PccElfCoreCliError::LoaderViewMismatch)
    }
}

/// Verify loaded executable symbol span parity against section offset/bytes and disjointness
/// from all other executable non-NOBITS sections.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        sec_idx < metas@.len(),
    ensures
        match res {
            Ok(()) => true,
            Err(PccElfCoreCliError::LoaderViewMismatch) => true,
            Err(_) => false,
        }
))]
pub fn verify_loaded_exec_section_parity(
    metas: &[ElfSectionMeta],
    sec_idx: usize,
    fs: u64,
    fe: u64,
    fsz: u64,
    fo: u64,
    sec_data: &[u8],
    lb: &[u8],
) -> Result<(), PccElfCoreCliError> {
    let sec = metas[sec_idx];
    let sr = match checked_sub_u64_elf(fs, sec.sh_addr, PccElfCoreCliError::LoaderViewMismatch) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let expected_fo = match sec.sh_offset.checked_add(sr) {
        Some(v) => v,
        None => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    if expected_fo != fo {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let (s, e) = match checked_slice_bounds_u64(
        sec_data.len(),
        sr,
        fsz,
        PccElfCoreCliError::LoaderViewMismatch,
    ) {
        Ok(sp) => sp,
        Err(er) => return Err(er),
    };
    if !bytes_eq_slice(&sec_data[s..e], lb) {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= metas@.len(),
        decreases metas@.len() - i,
    ))]
    while i < metas.len() {
        let o = metas[i];
        if o.index != sec.index
            && o.sh_type != SHT_NOBITS
            && o.sh_size > 0
            && (o.sh_flags & SHF_EXECINSTR) != 0
        {
            let o_hi = o.sh_addr.saturating_add(o.sh_size);
            if fs < o_hi && fe > o.sh_addr {
                return Err(PccElfCoreCliError::LoaderViewMismatch);
            }
        }
        i = i + 1;
    }
    Ok(())
}

/// Verify `PT_DYNAMIC` half-open span containment inside a `PT_LOAD` and permission parity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(iv) => iv.lo == dyn_vaddr && iv.hi as int == (dyn_vaddr as int) + (dyn_memsz as int),
            Err(_) => true,
        }
))]
pub fn verify_pt_dynamic_span_and_perms(
    dyn_vaddr: u64,
    dyn_memsz: u64,
    dp_flags: u32,
    loads: &[PtLoadEntry],
    elf_len: u64,
) -> Result<HalfOpenInterval, PccElfCoreCliError> {
    if validate_pt_load_geometry(loads, elf_len).is_err() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let dsp = match checked_half_open_interval(dyn_vaddr, dyn_memsz) {
        Ok(Some(iv)) => iv,
        _ => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    let idx = match find_containing_pt_load(loads, dyn_vaddr, dyn_memsz, 0, 0) {
        Ok(i) => i,
        Err(_) => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    if idx >= loads.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    if let Err(e) = verify_pt_dynamic_perms(dp_flags, loads[idx].p_flags) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    Ok(dsp)
}

/// Collect all writable non-executable `PT_LOAD` half-open intervals into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(out)@.len() >= loads@.len(),
    ensures
        match res {
            Ok(cnt) => cnt <= loads@.len() && cnt <= final(out)@.len(),
            Err(_) => true,
        }
))]
pub fn collect_writable_pt_load_intervals(
    loads: &[PtLoadEntry],
    out: &mut [HalfOpenInterval],
) -> Result<usize, PccElfCoreCliError> {
    let mut cnt: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= loads@.len(),
            cnt <= i,
            out@.len() >= loads@.len(),
        decreases loads@.len() - i,
    ))]
    while i < loads.len() {
        let p = loads[i];
        if (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0 {
            if let Some(iv) = match checked_half_open_interval(p.p_vaddr, p.p_memsz) {
                Ok(v) => v,
                Err(e) => return Err(e),
            } {
                out[cnt] = iv;
                cnt = cnt + 1;
            }
        }
        i = i + 1;
    }
    Ok(cnt)
}

/// Scan both `DT_RELA` and `DT_REL` dynamic relocation tables under strict metadata/W^X policy.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(u) => u <= rb_lim,
            Err(_) => true,
        }
))]
pub fn scan_dynamic_reloc_pair(
    elf_bytes: &[u8],
    loads: &[PtLoadEntry],
    tags: &ParsedDynamicTags,
    dynsym_data: &[u8],
    dynsym_entsize: u64,
    fn_iv: HalfOpenInterval,
    wr: &[HalfOpenInterval],
    mt: &[HalfOpenInterval],
    rb_used: usize,
    rb_lim: usize,
) -> Result<usize, PccElfCoreCliError> {
    if validate_pt_load_geometry(loads, elf_bytes.len() as u64).is_err() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut used = rb_used;
    if let Some(a) = tags.dt_rela {
        if let Some(s) = tags.dt_relasz {
            if s > 0 {
                let (off, len) = match resolve_mapped_slice(
                    elf_bytes,
                    loads,
                    a,
                    s,
                    ElfViewCoreError::LoaderViewMismatch,
                ) {
                    Ok(sp) => sp,
                    Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
                };
                if off > elf_bytes.len() || len > elf_bytes.len() - off {
                    return Err(PccElfCoreCliError::LoaderViewMismatch);
                }
                let ent = match tags.dt_relaent {
                    Some(v) => v,
                    None => {
                        return Err(PccElfCoreCliError::ViewCore(
                            ElfViewCoreError::BadRelocStride,
                        ));
                    }
                };
                used = match scan_reloc_table(
                    &elf_bytes[off..off + len],
                    ent,
                    true,
                    Some(dynsym_data),
                    dynsym_entsize,
                    Some(fn_iv),
                    true,
                    wr,
                    mt,
                    tags.dt_relacount,
                    used,
                    rb_lim,
                ) {
                    Ok(u) => u,
                    Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
                };
            }
        }
    }
    if let Some(a) = tags.dt_rel {
        if let Some(s) = tags.dt_relsz {
            if s > 0 {
                let (off, len) = match resolve_mapped_slice(
                    elf_bytes,
                    loads,
                    a,
                    s,
                    ElfViewCoreError::LoaderViewMismatch,
                ) {
                    Ok(sp) => sp,
                    Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
                };
                if off > elf_bytes.len() || len > elf_bytes.len() - off {
                    return Err(PccElfCoreCliError::LoaderViewMismatch);
                }
                let ent = match tags.dt_relent {
                    Some(v) => v,
                    None => {
                        return Err(PccElfCoreCliError::ViewCore(
                            ElfViewCoreError::BadRelocStride,
                        ));
                    }
                };
                used = match scan_reloc_table(
                    &elf_bytes[off..off + len],
                    ent,
                    false,
                    Some(dynsym_data),
                    dynsym_entsize,
                    Some(fn_iv),
                    true,
                    wr,
                    mt,
                    tags.dt_relcount,
                    used,
                    rb_lim,
                ) {
                    Ok(u) => u,
                    Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
                };
            }
        }
    }
    if used > rb_lim {
        Err(PccElfCoreCliError::ViewCore(
            ElfViewCoreError::RelocBudgetExceeded,
        ))
    } else {
        Ok(used)
    }
}

/// Scan a single `SHT_RELA` or `SHT_REL` section (or reject `SHT_RELR` when requested).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(u) => u <= lim,
            Err(_) => true,
        }
))]
pub fn verify_section_reloc_entry(
    r_type: u32,
    r_data: &[u8],
    r_entsize: u64,
    sym_data: Option<&[u8]>,
    sym_entsize: u64,
    fov: Option<HalfOpenInterval>,
    enforce_dyn: bool,
    forbid_relr: bool,
    wr: &[HalfOpenInterval],
    mt: &[HalfOpenInterval],
    used: usize,
    lim: usize,
) -> Result<usize, PccElfCoreCliError> {
    if forbid_relr && r_type == SHT_RELR {
        return Err(PccElfCoreCliError::ViewCore(
            ElfViewCoreError::RelrForbidden,
        ));
    }
    let is_rela = if r_type == SHT_RELA {
        true
    } else if r_type == SHT_REL {
        false
    } else {
        if used > lim {
            return Err(PccElfCoreCliError::ViewCore(
                ElfViewCoreError::RelocBudgetExceeded,
            ));
        }
        return Ok(used);
    };
    match scan_reloc_table(
        r_data,
        r_entsize,
        is_rela,
        sym_data,
        sym_entsize,
        fov,
        enforce_dyn,
        wr,
        mt,
        None,
        used,
        lim,
    ) {
        Ok(u) if u <= lim => Ok(u),
        Ok(_) => Err(PccElfCoreCliError::ViewCore(
            ElfViewCoreError::RelocBudgetExceeded,
        )),
        Err(e) => Err(PccElfCoreCliError::ViewCore(e)),
    }
}

/// Verify extracted ELF symbol text section policy and mint a sealed [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_sbx_w_byte_len(w) == sz && spec_sbx_w_crossing(w),
            Err(_) => true,
        }
))]
pub fn verify_elf_extracted_text_and_mint(
    sh_type: u32,
    sh_flags: u64,
    sec_name: &[u8],
    sz: u64,
    max_bytes: usize,
    text_bytes: &[u8],
) -> Result<VerifiedSandboxOutputWitness, PccElfCoreCliError> {
    if let Err(e) = validate_extracted_text_section(sh_type, sh_flags, sec_name, sz, max_bytes) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    if text_bytes.len() as u64 != sz {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut h = Blake3CoreHasher::new();
    h.update("noble-pcc-text/v1\0".as_bytes());
    h.update(text_bytes);
    let digest = h.finalize();
    Ok(VerifiedSandboxOutputWitness {
        export_blake3: digest,
        byte_len: sz,
        nanoda_decls: 0,
        con_ron_decls: 0,
        nanoda_stack_bytes: 0,
        leanchecker_paranoid_passed: false,
        crossing_verified: true,
    })
}

/// Compute `EHDR` + `PHDR` file ranges for ELF metadata overlap checks (`(0, 64)` and `(e_phoff, e_phoff + phdr_bytes)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((ehdr_hi, phdr_hi)) => {
                ehdr_hi == ELF64_EHDR_SIZE as u64
                    && phdr_hi as int == (e_phoff as int) + (phdr_table_bytes as int)
            }
            Err(PccElfCoreCliError::LoaderViewMismatch) => true,
            Err(_) => false,
        }
))]
pub const fn verify_elf_hdr_file_ranges(
    e_phoff: u64,
    phdr_table_bytes: u64,
) -> Result<U64Pair, PccElfCoreCliError> {
    match checked_add_u64_elf(
        e_phoff,
        phdr_table_bytes,
        PccElfCoreCliError::LoaderViewMismatch,
    ) {
        Ok(pe) => Ok((ELF64_EHDR_SIZE as u64, pe)),
        Err(e) => Err(e),
    }
}

// ============================================================================
// 6. Verified `#![no_std]` PCC CLI Subcommand, Flag Allowlist & Pin Policy Core
// ============================================================================

/// Classify a PCC CLI subcommand byte slice into the closed [`PccCliSubcommand`] enum.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_pcc_cli_subcommand(sub: &[u8]) -> PccCliSubcommand {
    if bytes_eq_slice(sub, "propagate-hash".as_bytes()) {
        return PccCliSubcommand::PropagateHash;
    }
    if bytes_eq_slice(sub, "verify-static-pvh-entry".as_bytes()) {
        return PccCliSubcommand::VerifyStaticPvhEntry;
    }
    if bytes_eq_slice(sub, "check-claim-registry".as_bytes()) {
        return PccCliSubcommand::CheckClaimRegistry;
    }
    if bytes_eq_slice(sub, "verify-lms-envelope".as_bytes()) {
        return PccCliSubcommand::VerifyLmsEnvelope;
    }
    if bytes_eq_slice(sub, "boundary-audit".as_bytes()) {
        return PccCliSubcommand::BoundaryAudit;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 9,
        decreases 9 - i,
    ))]
    while i < 9 {
        if bytes_eq_slice(sub, PCC_CLI_LEGACY_SUBCOMMANDS[i].as_bytes()) {
            return PccCliSubcommand::LegacyArchived(i as u8);
        }
        i = i + 1;
    }
    PccCliSubcommand::Unknown
}

/// Return the JSON boolean error-field group tag for an archived legacy subcommand (`0..9`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 2u8,
))]
pub const fn cli_legacy_bool_keys_tag(legacy_idx: u8) -> u8 {
    if legacy_idx == 0u8 {
        0u8
    } else if legacy_idx == 1u8 {
        1u8
    } else {
        2u8
    }
}

/// Check whether `flag` appears verbatim in `args`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cli_has_flag_bytes(args: &[&[u8]], flag: &[u8]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if bytes_eq_slice(args[i], flag) {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Check whether `tok` appears in a slice of flag byte slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cli_flag_slice_contains(flags: &[&[u8]], tok: &[u8]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= flags@.len(),
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        if bytes_eq_slice(flags[i], tok) {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Check whether `tok` appears in a slice of `&str` flag names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cli_str_slice_contains(flags: &[&str], tok: &[u8]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= flags@.len(),
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        if bytes_eq_slice(flags[i].as_bytes(), tok) {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Validate a CLI flag value token (non-empty after ASCII trim, and must not start with `"--"`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => !(val@.len() >= 2 && val@[0] == 0x2du8 && val@[1] == 0x2du8),
            Err(PccCliCoreError::InvalidFlagValue) => true,
            Err(_) => false,
        }
))]
pub fn validate_cli_flag_value_token(val: &[u8]) -> Result<(), PccCliCoreError> {
    let (s, e) = trim_ascii_ws_bounds(val);
    if s >= e {
        return Err(PccCliCoreError::InvalidFlagValue);
    }
    if val.len() >= 2 && val[0] == 0x2du8 && val[1] == 0x2du8 {
        return Err(PccCliCoreError::InvalidFlagValue);
    }
    Ok(())
}

/// Parse an unsigned decimal `u64` from an ASCII-trimmed byte slice with strict overflow checking.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => true,
            Err(PccCliCoreError::InvalidU64Value) => true,
            Err(_) => false,
        }
))]
pub fn parse_cli_u64_decimal(raw: &[u8]) -> Result<u64, PccCliCoreError> {
    let (s, e) = trim_ascii_ws_bounds(raw);
    if s >= e {
        return Err(PccCliCoreError::InvalidU64Value);
    }
    let mut acc: u64 = 0;
    let mut i: usize = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= i && i <= e && e <= raw@.len(),
        decreases e - i,
    ))]
    while i < e {
        let b = raw[i];
        if b < 0x30u8 || b > 0x39u8 {
            return Err(PccCliCoreError::InvalidU64Value);
        }
        let d = (b - 0x30u8) as u64;
        acc = match acc.checked_mul(10u64) {
            Some(v) => match v.checked_add(d) {
                Some(w) => w,
                None => return Err(PccCliCoreError::InvalidU64Value),
            },
            None => return Err(PccCliCoreError::InvalidU64Value),
        };
        i = i + 1;
    }
    Ok(acc)
}

/// Parse an unsigned hexadecimal `u64` (without `0x` prefix) with strict overflow checking.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => true,
            Err(PccCliCoreError::InvalidU64Value) => true,
            Err(_) => false,
        }
))]
pub fn parse_cli_u64_hex_digits(raw: &[u8]) -> Result<u64, PccCliCoreError> {
    if raw.len() == 0 {
        return Err(PccCliCoreError::InvalidU64Value);
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= raw@.len(),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        let b = raw[i];
        let d: u64 = if b >= 0x30u8 && b <= 0x39u8 {
            (b - 0x30u8) as u64
        } else if b >= 0x61u8 && b <= 0x66u8 {
            (b - 0x61u8 + 10u8) as u64
        } else if b >= 0x41u8 && b <= 0x46u8 {
            (b - 0x41u8 + 10u8) as u64
        } else {
            return Err(PccCliCoreError::InvalidU64Value);
        };
        acc = match acc.checked_mul(16u64) {
            Some(v) => match v.checked_add(d) {
                Some(w) => w,
                None => return Err(PccCliCoreError::InvalidU64Value),
            },
            None => return Err(PccCliCoreError::InvalidU64Value),
        };
        i = i + 1;
    }
    Ok(acc)
}

/// Parse an unsigned `u64` accepting either decimal or `0x`/`0X`-prefixed hexadecimal.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => true,
            Err(PccCliCoreError::InvalidU64Value) => true,
            Err(_) => false,
        }
))]
pub fn parse_cli_u64_dec_or_hex(raw: &[u8]) -> Result<u64, PccCliCoreError> {
    let (s, e) = trim_ascii_ws_bounds(raw);
    if s >= e {
        return Err(PccCliCoreError::InvalidU64Value);
    }
    let trimmed = &raw[s..e];
    if trimmed.len() >= 2 && trimmed[0] == 0x30u8 && (trimmed[1] == 0x78u8 || trimmed[1] == 0x58u8)
    {
        parse_cli_u64_hex_digits(&trimmed[2..trimmed.len()])
    } else {
        parse_cli_u64_decimal(trimmed)
    }
}

/// Find at most one validated value index for `flag` in `args` (rejecting missing/empty/`--`/duplicate).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(idx)) => idx < args@.len(),
            Ok(None) => true,
            Err(_) => true,
        }
))]
pub fn find_single_cli_flag_value_idx(
    args: &[&[u8]],
    flag: &[u8],
) -> Result<Option<usize>, PccCliCoreError> {
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            match found {
                Some(idx) => idx < args@.len(),
                None => true,
            },
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !bytes_eq_slice(args[i], flag) {
            i = i + 1;
        } else {
            if i + 1 >= args.len() {
                return Err(PccCliCoreError::MissingFlagValue(i));
            }
            if let Err(e) = validate_cli_flag_value_token(args[i + 1]) {
                return Err(e);
            }
            if found.is_some() {
                return Err(PccCliCoreError::DuplicateValueFlag);
            }
            found = Some(i + 1);
            i = i + 2;
        }
    }
    Ok(found)
}

/// Collect all validated value indices for a repeatable `flag` into `out`, returning count.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(cnt) => cnt <= final(out)@.len()
                && forall|k: int| 0 <= k < cnt as int ==> (#[trigger] final(out)@[k]) < args@.len(),
            Err(_) => true,
        }
))]
pub fn collect_multi_cli_flag_value_indices(
    args: &[&[u8]],
    flag: &[u8],
    out: &mut [usize],
) -> Result<usize, PccCliCoreError> {
    let mut cnt: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            cnt <= out@.len(),
            forall|k: int| 0 <= k < cnt as int ==> (#[trigger] out@[k]) < args@.len(),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !bytes_eq_slice(args[i], flag) {
            i = i + 1;
        } else {
            if i + 1 >= args.len() {
                return Err(PccCliCoreError::MissingFlagValue(i));
            }
            if let Err(e) = validate_cli_flag_value_token(args[i + 1]) {
                return Err(e);
            }
            if cnt >= out.len() {
                return Err(PccCliCoreError::OutputBufferFull);
            }
            out[cnt] = i + 1;
            cnt = cnt + 1;
            i = i + 2;
        }
    }
    Ok(cnt)
}

/// Verify strict CLI flag allowlist (value flags take 1 arg; boolean flags appear at most once)
/// and mint a sealed [`VerifiedPccCliPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_cli_w_arg_count(w) == args@.len() && spec_cli_witness_partition(w),
            Err(_) => true,
        }
))]
pub fn verify_pcc_cli_flag_allowlist(
    args: &[&[u8]],
    value_flags: &[&str],
    bool_flags: &[&str],
) -> Result<VerifiedPccCliPolicyWitness, PccCliCoreError> {
    let mut pairs: usize = 0;
    let mut bools: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            2 * (pairs as int) + (bools as int) == (i as int),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        let tok = args[i];
        if cli_str_slice_contains(value_flags, tok) {
            if i + 1 >= args.len() {
                return Err(PccCliCoreError::MissingFlagValue(i));
            }
            pairs = pairs + 1;
            i = i + 2;
        } else if cli_str_slice_contains(bool_flags, tok) {
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= i,
                    i < args@.len(),
                decreases i - j,
            ))]
            while j < i {
                let prev = args[j];
                if cli_str_slice_contains(value_flags, prev) {
                    if j + 2 <= i {
                        j = j + 2;
                    } else {
                        j = i;
                    }
                } else {
                    if bytes_eq_slice(prev, tok) {
                        return Err(PccCliCoreError::DuplicateBoolFlag(i));
                    }
                    j = j + 1;
                }
            }
            bools = bools + 1;
            i = i + 1;
        } else {
            return Err(PccCliCoreError::UnknownFlag(i));
        }
    }
    Ok(VerifiedPccCliPolicyWitness {
        subcommand_tag: 0u8,
        arg_count: args.len(),
        flag_pairs_checked: pairs,
        bool_flags_checked: bools,
        lms_kind_tag: 0u8,
        supplied_pin_mask: 0u8,
    })
}

/// Parse `--kind` for `verify-lms-envelope` (`approval` | `receipt` | `raw`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(k) => spec_lms_kind_tag(k) <= 2u8,
            Err(PccCliCoreError::InvalidLmsKind) => true,
            Err(_) => false,
        }
))]
pub fn parse_lms_envelope_kind_bytes(raw: &[u8]) -> Result<PccLmsEnvelopeKind, PccCliCoreError> {
    let (s, e) = trim_ascii_ws_bounds(raw);
    let t = &raw[s..e];
    if bytes_eq_slice(t, "approval".as_bytes()) {
        Ok(PccLmsEnvelopeKind::Approval)
    } else if bytes_eq_slice(t, "receipt".as_bytes()) {
        Ok(PccLmsEnvelopeKind::Receipt)
    } else if bytes_eq_slice(t, "raw".as_bytes()) {
        Ok(PccLmsEnvelopeKind::Raw)
    } else {
        Err(PccCliCoreError::InvalidLmsKind)
    }
}

/// Validate all flags, kind, required options, and pin ownership for `verify-lms-envelope`,
/// minting a sealed [`VerifiedPccCliPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((parsed, w)) => {
                parsed.input_idx < args@.len()
                    && parsed.pubkey_idx < args@.len()
                    && spec_cli_w_subcommand(w) == 3u8
                    && spec_cli_w_lms_kind(w) == spec_lms_kind_tag(parsed.kind)
                    && spec_cli_witness_partition(w)
                    && forall|k: int| 0 <= k < 6 ==> match (#[trigger] parsed.pin_indices@[k]) {
                        Some(idx) => idx < args@.len()
                            && spec_lms_pin_allowed(k, spec_lms_kind_tag(parsed.kind)),
                        None => true,
                    }
            }
            Err(_) => true,
        }
))]
pub fn verify_lms_envelope_cli_args(args: &[&[u8]]) -> Result<LmsCliVerifyOut, PccCliCoreError> {
    let base_w = match verify_pcc_cli_flag_allowlist(args, &PCC_CLI_LMS_ALL_FLAGS, &[]) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let kind_idx = match find_single_cli_flag_value_idx(args, "--kind".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(0)),
        Err(e) => return Err(e),
    };
    let kind = match parse_lms_envelope_kind_bytes(args[kind_idx]) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    let input_idx = match find_single_cli_flag_value_idx(args, "--input".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(1)),
        Err(e) => return Err(e),
    };
    let pubkey_idx = match find_single_cli_flag_value_idx(args, "--pubkey-hex".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(2)),
        Err(e) => return Err(e),
    };
    let mut pins: [Option<usize>; 6] = [None, None, None, None, None, None];
    let mut mask: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 6,
            forall|k: int| 0 <= k < i as int ==> match (#[trigger] pins@[k]) {
                Some(idx) => idx < args@.len() && spec_lms_pin_allowed(k, spec_lms_kind_tag(kind)),
                None => true,
            },
        decreases 6 - i,
    ))]
    while i < 6 {
        let fl = PCC_CLI_LMS_ALL_FLAGS[i + 3].as_bytes();
        let val_opt = match find_single_cli_flag_value_idx(args, fl) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if let Some(idx) = val_opt {
            let ktag = kind.tag();
            let allowed = if i < 4 { ktag == 0u8 } else { ktag == 1u8 };
            if !allowed {
                return Err(PccCliCoreError::MismatchedLmsPinFlag(i + 3));
            }
            pins[i] = Some(idx);
            mask = mask | (1u8 << (i as u8));
        } else {
            pins[i] = None;
        }
        i = i + 1;
    }
    Ok((
        PccLmsParsedIndices {
            kind,
            input_idx,
            pubkey_idx,
            pin_indices: pins,
        },
        VerifiedPccCliPolicyWitness {
            subcommand_tag: 3u8,
            arg_count: base_w.arg_count,
            flag_pairs_checked: base_w.flag_pairs_checked,
            bool_flags_checked: base_w.bool_flags_checked,
            lms_kind_tag: kind.tag(),
            supplied_pin_mask: mask,
        },
    ))
}

/// Validate all flags & required options for `boundary-audit`, minting [`VerifiedPccCliPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((p, w)) => {
                p.receipt_idx < args@.len()
                    && match p.vermilion_idx { Some(i) => i < args@.len(), None => true }
                    && match p.out_idx { Some(i) => i < args@.len(), None => true }
                    && match p.artifact_idx { Some(i) => i < args@.len(), None => true }
                    && match p.claim_idx { Some(i) => i < args@.len(), None => true }
                    && spec_cli_w_subcommand(w) == 4u8
                    && spec_cli_witness_partition(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_boundary_audit_cli_args(
    args: &[&[u8]],
) -> Result<BoundaryCliVerifyOut, PccCliCoreError> {
    let base_w = match verify_pcc_cli_flag_allowlist(args, &PCC_CLI_BOUNDARY_AUDIT_FLAGS, &[]) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let receipt_idx = match find_single_cli_flag_value_idx(args, "--receipt".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(0)),
        Err(e) => return Err(e),
    };
    let vermilion_idx = match find_single_cli_flag_value_idx(args, "--vermilion-report".as_bytes())
    {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let out_idx = match find_single_cli_flag_value_idx(args, "--out".as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let artifact_idx =
        match find_single_cli_flag_value_idx(args, "--expected-artifact-blake3".as_bytes()) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let claim_idx = match find_single_cli_flag_value_idx(args, "--expected-claim-id".as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut mask: u8 = 0u8;
    if artifact_idx.is_some() {
        mask = mask | 1u8;
    }
    if claim_idx.is_some() {
        mask = mask | 2u8;
    }
    Ok((
        PccBoundaryAuditIndices {
            receipt_idx,
            vermilion_idx,
            out_idx,
            artifact_idx,
            claim_idx,
        },
        VerifiedPccCliPolicyWitness {
            subcommand_tag: 4u8,
            arg_count: base_w.arg_count,
            flag_pairs_checked: base_w.flag_pairs_checked,
            bool_flags_checked: base_w.bool_flags_checked,
            lms_kind_tag: 0u8,
            supplied_pin_mask: mask,
        },
    ))
}

/// Validate all flags & numeric bounds for `verify-static-pvh-entry`, minting [`VerifiedPccCliPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((p, w)) => {
                p.elf_idx < args@.len()
                    && match p.expected_b3_idx { Some(i) => i < args@.len(), None => true }
                    && spec_cli_w_subcommand(w) == 1u8
                    && spec_cli_witness_partition(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_static_pvh_entry_cli_args(
    args: &[&[u8]],
) -> Result<StaticPvhCliVerifyOut, PccCliCoreError> {
    let base_w = match verify_pcc_cli_flag_allowlist(args, &PCC_CLI_STATIC_PVH_FLAGS, &[]) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let elf_idx = match find_single_cli_flag_value_idx(args, "--elf".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(0)),
        Err(e) => return Err(e),
    };
    let vaddr_idx = match find_single_cli_flag_value_idx(args, "--vaddr".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(1)),
        Err(e) => return Err(e),
    };
    let vaddr = match parse_cli_u64_dec_or_hex(args[vaddr_idx]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let len_idx = match find_single_cli_flag_value_idx(args, "--len".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(2)),
        Err(e) => return Err(e),
    };
    let len = match parse_cli_u64_dec_or_hex(args[len_idx]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let expected_b3_idx = match find_single_cli_flag_value_idx(args, "--expected-blake3".as_bytes())
    {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let generation = match find_single_cli_flag_value_idx(args, "--generation".as_bytes()) {
        Ok(Some(idx)) => match parse_cli_u64_decimal(args[idx]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        },
        Ok(None) => 0u64,
        Err(e) => return Err(e),
    };
    Ok((
        PccStaticPvhParsed {
            elf_idx,
            vaddr,
            len,
            expected_b3_idx,
            generation,
        },
        VerifiedPccCliPolicyWitness {
            subcommand_tag: 1u8,
            arg_count: base_w.arg_count,
            flag_pairs_checked: base_w.flag_pairs_checked,
            bool_flags_checked: base_w.bool_flags_checked,
            lms_kind_tag: 0u8,
            supplied_pin_mask: if expected_b3_idx.is_some() { 1u8 } else { 0u8 },
        },
    ))
}

/// Validate all flags & collect repeatable `--require-kernel` indices for `check-claim-registry`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((p, w)) => {
                p.registry_idx < args@.len()
                    && match p.out_adoc_idx { Some(i) => i < args@.len(), None => true }
                    && p.require_kernel_count <= final(out_req_kernel_indices)@.len()
                    && forall|k: int| 0 <= k < p.require_kernel_count as int ==> {
                        (#[trigger] final(out_req_kernel_indices)@[k]) < args@.len()
                    }
                    && spec_cli_w_subcommand(w) == 2u8
                    && spec_cli_witness_partition(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_check_claim_registry_cli_args(
    args: &[&[u8]],
    out_req_kernel_indices: &mut [usize],
) -> Result<ClaimRegCliVerifyOut, PccCliCoreError> {
    let base_w = match verify_pcc_cli_flag_allowlist(args, &PCC_CLI_CLAIM_REG_FLAGS, &[]) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let registry_idx = match find_single_cli_flag_value_idx(args, "--registry".as_bytes()) {
        Ok(Some(idx)) => idx,
        Ok(None) => return Err(PccCliCoreError::MissingRequiredFlag(0)),
        Err(e) => return Err(e),
    };
    let out_adoc_idx = match find_single_cli_flag_value_idx(args, "--out-adoc".as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let req_cnt = match collect_multi_cli_flag_value_indices(
        args,
        "--require-kernel".as_bytes(),
        out_req_kernel_indices,
    ) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    Ok((
        PccClaimRegistryIndices {
            registry_idx,
            out_adoc_idx,
            require_kernel_count: req_cnt,
        },
        VerifiedPccCliPolicyWitness {
            subcommand_tag: 2u8,
            arg_count: base_w.arg_count,
            flag_pairs_checked: base_w.flag_pairs_checked,
            bool_flags_checked: base_w.bool_flags_checked,
            lms_kind_tag: 0u8,
            supplied_pin_mask: 0u8,
        },
    ))
}

// ============================================================================
// 7. Verified `#![no_std]` Toolchain Pin & Path Custody Core
// ============================================================================

/// Decide whether an explicit caller-supplied tool path overrides `NOBLE_TOOLCHAIN_DIR` / `PATH`.
/// For `"lean"`, the compiled-in default pinned store path is treated as non-overriding so
/// `NOBLE_TOOLCHAIN_DIR` can redirect portable bundles cleanly.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        explicit_path@.len() == 0 ==> !res,
))]
pub fn should_use_explicit_tool_path(
    tool_name: &[u8],
    explicit_path: &[u8],
    pinned_lean_path: &[u8],
) -> bool {
    if explicit_path.len() == 0 {
        return false;
    }
    if bytes_eq_slice(tool_name, "lean".as_bytes())
        && bytes_eq_slice(explicit_path, pinned_lean_path)
    {
        return false;
    }
    true
}

/// Decide whether constant-time BLAKE3-64 match permits reusing the pinned SHA-256 hex digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn use_pinned_sha256_shortcut(actual_b3_hex: &[u8], pinned_b3_hex: &[u8]) -> bool {
    ct_slice_eq_64(actual_b3_hex, pinned_b3_hex)
}

/// Validate sibling shared library candidate count under pinned vs unpinned policy.
/// Returns the number of candidates to hash-verify (`0` if absent and unpinned, `count` if pinned, `1` if unpinned).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n <= candidate_count && (candidate_count == 0 ==> !is_pinned && n == 0),
            Err(ToolchainCliCoreError::MissingPinnedSharedLib(k)) => {
                k == tool_kind && candidate_count == 0 && is_pinned
            }
            Err(_) => false,
        }
))]
pub const fn verify_sib_so_candidate_policy(
    candidate_count: usize,
    is_pinned: bool,
    tool_kind: ToolchainToolKind,
) -> Result<usize, ToolchainCliCoreError> {
    if candidate_count == 0 {
        if is_pinned {
            Err(ToolchainCliCoreError::MissingPinnedSharedLib(tool_kind))
        } else {
            Ok(0)
        }
    } else if is_pinned {
        Ok(candidate_count)
    } else {
        Ok(1)
    }
}

/// Return the canonical verified index (`0..7`) of a [`ToolchainToolKind`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_tool_kind_index(kind),
        res < 7,
))]
pub const fn tool_kind_index_checked(kind: ToolchainToolKind) -> usize {
    match kind {
        ToolchainToolKind::LeanBin => 0,
        ToolchainToolKind::LibLeanShared => 1,
        ToolchainToolKind::LibInitShared => 2,
        ToolchainToolKind::LeanExport => 3,
        ToolchainToolKind::NanodaBin => 4,
        ToolchainToolKind::ConRon => 5,
        ToolchainToolKind::LeanCheckerParanoid => 6,
    }
}

/// Verify a single toolchain binary/shared-object digest pair against expected & compiled-in pins,
/// minting a sealed [`VerifiedToolchainPinWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_tc_w_tool_index(w) == spec_tool_kind_index(kind)
                && spec_tc_w_anchored(w) == flags[1],
            Err(_) => true,
        }
))]
pub fn verify_toolchain_binary_pin(
    kind: ToolchainToolKind,
    act: [&[u8]; 2],
    expected: Option<[Option<[u8; 64]>; 2]>,
    pin: [&[u8]; 2],
    flags: [bool; 2],
) -> Result<VerifiedToolchainPinWitness, ToolchainCliCoreError> {
    let allow_unpinned = flags[0];
    let anchored_required = flags[1];
    let inner = match verify_toolchain_pin_policy(kind, act, expected, pin, allow_unpinned) {
        Ok(w) => w,
        Err(e) => return Err(ToolchainCliCoreError::PinPolicyViolation(kind, e)),
    };
    Ok(VerifiedToolchainPinWitness {
        tool_kind_index: tool_kind_index_checked(kind),
        actual_blake3_hex: *inner.actual_blake3_hex(),
        actual_sha256_hex: *inner.actual_sha256_hex(),
        matches_release_pin: inner.matches_release_pin(),
        anchored_required,
        pin_enforced: inner.enforced_pin(),
    })
}

/// Compose and verify a Lean toolchain bundle (`lean` + optional `libleanshared` + optional `libInit_shared`),
/// minting a sealed bundle [`VerifiedToolchainPinWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_tc_w_tool_index(w) == 0
                && spec_tc_w_anchored(w) == anchored
                && (!allow_unpinned && anchored ==> spec_tc_w_enforced(w)),
            Err(_) => true,
        }
))]
pub fn verify_lean_toolchain_pin_bundle(
    lean_w: &VerifiedToolchainPinWitness,
    liblean_w: Option<&VerifiedToolchainPinWitness>,
    libinit_w: Option<&VerifiedToolchainPinWitness>,
    allow_unpinned: bool,
    anchored: bool,
) -> Result<VerifiedToolchainPinWitness, ToolchainCliCoreError> {
    if lean_w.tool_kind_index != ToolchainToolKind::LeanBin.index() {
        return Err(ToolchainCliCoreError::BundleToolMismatch);
    }
    if !allow_unpinned && !lean_w.pin_enforced {
        return Err(ToolchainCliCoreError::BundleToolMismatch);
    }
    let mut all_match = lean_w.matches_release_pin;
    if let Some(lw) = liblean_w {
        if lw.tool_kind_index != ToolchainToolKind::LibLeanShared.index() {
            return Err(ToolchainCliCoreError::BundleToolMismatch);
        }
        all_match = all_match && lw.matches_release_pin;
    }
    if let Some(iw) = libinit_w {
        if iw.tool_kind_index != ToolchainToolKind::LibInitShared.index() {
            return Err(ToolchainCliCoreError::BundleToolMismatch);
        }
        all_match = all_match && iw.matches_release_pin;
    }
    if !allow_unpinned && anchored && !lean_w.pin_enforced {
        return Err(ToolchainCliCoreError::UnanchoredBundle);
    }
    Ok(VerifiedToolchainPinWitness {
        tool_kind_index: 0,
        actual_blake3_hex: lean_w.actual_blake3_hex,
        actual_sha256_hex: lean_w.actual_sha256_hex,
        matches_release_pin: all_match,
        anchored_required: anchored,
        pin_enforced: lean_w.pin_enforced,
    })
}

/// Compose and verify all 4 independent triple-kernel verifier tool witnesses
/// (`leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => !allow_unpinned ==> spec_pin_bundle_strict(w),
            Err(_) => true,
        }
))]
pub fn verify_independent_kernel_tools_pin_bundle(
    w_export: &VerifiedToolchainPinWitness,
    w_nanoda: &VerifiedToolchainPinWitness,
    w_con_ron: &VerifiedToolchainPinWitness,
    w_paranoid: &VerifiedToolchainPinWitness,
    allow_unpinned: bool,
) -> Result<VerifiedToolchainPinWitness, ToolchainCliCoreError> {
    if w_export.tool_kind_index != ToolchainToolKind::LeanExport.index()
        || w_nanoda.tool_kind_index != ToolchainToolKind::NanodaBin.index()
        || w_con_ron.tool_kind_index != ToolchainToolKind::ConRon.index()
        || w_paranoid.tool_kind_index != ToolchainToolKind::LeanCheckerParanoid.index()
    {
        return Err(ToolchainCliCoreError::BundleToolMismatch);
    }
    let all_enforced = w_export.pin_enforced
        && w_nanoda.pin_enforced
        && w_con_ron.pin_enforced
        && w_paranoid.pin_enforced;
    let all_match = w_export.matches_release_pin
        && w_nanoda.matches_release_pin
        && w_con_ron.matches_release_pin
        && w_paranoid.matches_release_pin;
    let all_anchored = w_export.anchored_required
        && w_nanoda.anchored_required
        && w_con_ron.anchored_required
        && w_paranoid.anchored_required;
    if !allow_unpinned && (!all_enforced || !all_match || !all_anchored) {
        return Err(ToolchainCliCoreError::UnanchoredBundle);
    }
    Ok(VerifiedToolchainPinWitness {
        tool_kind_index: ToolchainToolKind::LeanCheckerParanoid.index(),
        actual_blake3_hex: w_paranoid.actual_blake3_hex,
        actual_sha256_hex: w_paranoid.actual_sha256_hex,
        matches_release_pin: all_match,
        anchored_required: all_anchored,
        pin_enforced: all_enforced,
    })
}

/// Validate a private sandbox directory creation retry slot (`0..16`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(a) => a == attempt && a < PCC_SANDBOX_DIR_MAX_ATTEMPTS,
            Err(ToolchainCliCoreError::SandboxDirExhausted) => {
                attempt >= PCC_SANDBOX_DIR_MAX_ATTEMPTS
            }
            Err(_) => false,
        }
))]
pub const fn verify_sandbox_dir_attempt_slot(attempt: u64) -> Result<u64, ToolchainCliCoreError> {
    if attempt < PCC_SANDBOX_DIR_MAX_ATTEMPTS {
        Ok(attempt)
    } else {
        Err(ToolchainCliCoreError::SandboxDirExhausted)
    }
}

// ============================================================================
// 8. Verified `#![no_std]` Option B Sandbox, Pin Table & Triple-Kernel Core
// ============================================================================

/// Check whether a symlink target filename is a multicall binary (`coreutils` or `busybox`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_multicall_binary_name(name: &[u8]) -> bool {
    bytes_eq_slice(name, "coreutils".as_bytes()) || bytes_eq_slice(name, "busybox".as_bytes())
}

/// Compute 1-based `(line, col)` (UTF-8 character count on final line) at `byte_offset` in `src`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 >= 1,
        res.1 >= 1,
))]
pub fn compute_utf8_line_and_col(src: &[u8], byte_offset: usize) -> UsizePair {
    let lim = if byte_offset <= src.len() {
        byte_offset
    } else {
        src.len()
    };
    let mut line: usize = 1;
    let mut col: usize = 1;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= lim,
            lim <= src@.len(),
            line >= 1,
            col >= 1,
        decreases lim - i,
    ))]
    while i < lim {
        let b = src[i];
        if b == 0x0au8 {
            line = line.saturating_add(1);
            col = 1;
        } else if !is_utf8_continuation_byte(b) {
            col = col.saturating_add(1);
        }
        i = i + 1;
    }
    (line, col)
}

/// Encode a `u64` into little-endian bytes (`#![no_std]` pure Verus helper).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn u64_to_le_bytes_nostd(v: u64) -> [u8; 8] {
    [
        (v & 0xffu64) as u8,
        ((v >> 8) & 0xffu64) as u8,
        ((v >> 16) & 0xffu64) as u8,
        ((v >> 24) & 0xffu64) as u8,
        ((v >> 32) & 0xffu64) as u8,
        ((v >> 40) & 0xffu64) as u8,
        ((v >> 48) & 0xffu64) as u8,
        ((v >> 56) & 0xffu64) as u8,
    ]
}

/// Compute canonical domain-framed BLAKE3 digest for Option B Lean source preflight.
/// Matches `HashBuf::new("noble-optb-preflight/v1"); h.lstr(src); h.bytes()`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_optb_preflight_digest(src: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_PREFLIGHT_DOMAIN_BYTES);
    h.update(&[0u8]);
    let len_le = u64_to_le_bytes_nostd(src.len() as u64);
    h.update(&len_le);
    h.update(src);
    h.finalize()
}

/// Run the Verus-verified Option B Lean 4 syntactic preflight scanner and compute its
/// canonical domain-framed BLAKE3 custody digest in one atomic call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_preflight_source_and_digest(
    src: &[u8],
) -> Result<PreflightDigestOut, PreflightRejectDetail> {
    let w = match verify_option_b_lean_source_preflight(src) {
        Ok(ok_w) => ok_w,
        Err(r) => {
            let idx =
                crate::tcb_parsers::sandbox_preflight_core::preflight_reject_label_idx(r.kind);
            let (line, col) = compute_utf8_line_and_col(src, r.byte_offset);
            let ts = if r.tok_start <= src.len() {
                r.tok_start
            } else {
                src.len()
            };
            let te = if r.tok_end <= src.len() && r.tok_end >= ts {
                r.tok_end
            } else {
                ts
            };
            return Err(PreflightRejectDetail {
                label_idx: idx,
                fmt_tag: classify_preflight_label_format(idx),
                tok_start: ts,
                tok_end: te,
                line,
                col,
            });
        }
    };
    let digest = compute_optb_preflight_digest(src);
    Ok((w, digest))
}

/// Validate module name, root count, permissions, `LEAN_PATH` order, and BOTH Stage-1 & Stage-2
/// sandbox policy witnesses, producing a complete verified [`SandboxStagePlan`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(p) => spec_sandbox_stage_plan_valid(p) && p.has_base == fl[1],
            Err(_) => true,
        }
))]
pub fn verify_sandbox_stage_plan(
    mn: &[u8],
    fl: [bool; 2],
    seccomp_len: usize,
    q: [u64; 3],
    caps: [u64; 4],
    preflight_b3: [u8; 32],
) -> Result<SandboxStagePlan, SandboxOutputCoreError> {
    let roots_nonempty = fl[0];
    let has_base = fl[1];
    let cpu_seconds_cap = q[0];
    let wall_timeout_ms = q[1];
    if q[2] > usize::MAX as u64 {
        return Err(SandboxOutputCoreError::InvalidPolicy);
    }
    let max_export_bytes = q[2] as usize;
    if verify_option_b_identifier(mn, false).is_err() || !roots_nonempty {
        return Err(SandboxOutputCoreError::InvalidIdentifier);
    }
    if verify_base_stage_permissions(BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE).is_err() {
        return Err(SandboxOutputCoreError::SandboxSetupFailed);
    }
    let lp_order_ok = if has_base {
        validate_sandbox_lean_path_order(
            true,
            &[
                LeanPathEntryKind::StagedBaseDir,
                LeanPathEntryKind::OutOleanDir,
            ],
        )
        .is_ok()
    } else {
        validate_sandbox_lean_path_order(false, &[LeanPathEntryKind::OutOleanDir]).is_ok()
    };
    if !lp_order_ok {
        return Err(SandboxOutputCoreError::SandboxSetupFailed);
    }
    let bb: u32 = if has_base { SANDBOX_MOUNT_BASE } else { 0u32 };
    let rm1 = SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_IN | bb;
    let wm1 = SANDBOX_MOUNT_WORK | SANDBOX_MOUNT_TMP;
    let w1 = match verify_sandbox_policy_witness(
        true,
        true,
        true,
        true,
        0,
        true,
        seccomp_len,
        rm1,
        wm1,
        has_base,
        cpu_seconds_cap,
        caps[0],
        caps[1],
        caps[2],
        caps[3],
        wall_timeout_ms,
        max_export_bytes,
        preflight_b3,
    ) {
        Ok(w) => w,
        Err(_) => return Err(SandboxOutputCoreError::InvalidPolicy),
    };
    let rm2 = SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_WORK | bb;
    let wm2 = SANDBOX_MOUNT_OUT | SANDBOX_MOUNT_TMP;
    let w2 = match verify_sandbox_policy_witness(
        true,
        true,
        true,
        true,
        0,
        true,
        seccomp_len,
        rm2,
        wm2,
        has_base,
        cpu_seconds_cap,
        caps[0],
        caps[1],
        caps[2],
        caps[3],
        wall_timeout_ms,
        max_export_bytes,
        preflight_b3,
    ) {
        Ok(w) => w,
        Err(_) => return Err(SandboxOutputCoreError::InvalidPolicy),
    };
    let wc = w1.work_tmpfs_bytes_cap();
    let tmpfs_sz = if wc < OPTB_TMPFS_MIN_BYTES {
        OPTB_TMPFS_MIN_BYTES
    } else if wc > OPTB_TMPFS_MAX_BYTES {
        OPTB_TMPFS_MAX_BYTES
    } else {
        wc
    };
    let w2m = w2.max_export_bytes();
    let raw_fsz2 = (w2m as u64).saturating_add(1u64);
    let fsz2 = if raw_fsz2 < OPTB_STAGE2_MIN_FSIZE_BYTES {
        OPTB_STAGE2_MIN_FSIZE_BYTES
    } else {
        raw_fsz2
    };
    if w1.cpu_seconds_cap() == 0
        || w1.wall_timeout_ms() == 0
        || w2.wall_timeout_ms() == 0
        || w2m == 0
    {
        return Err(SandboxOutputCoreError::InvalidPolicy);
    }
    let lp = if has_base { "/base:/work" } else { "/work" };
    Ok(SandboxStagePlan {
        has_base,
        lp,
        tmp_b: tmpfs_sz,
        s1_fsz: wc,
        s2_fsz: fsz2,
        s1_ms: w1.wall_timeout_ms(),
        s2_ms: w2.wall_timeout_ms(),
        cpu: w1.cpu_seconds_cap(),
        as_b: w1.address_space_bytes_cap(),
        nproc: w1.nproc_cap(),
        out_b: w2.out_tmpfs_bytes_cap(),
        max_e: w2m,
    })
}

/// Validate a `bwrap` sandbox stage exit status, diagnostic classification (RLIM vs ESC),
/// and optional export quota error, minting a sealed [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => fl[1] && !fl[2] && !fl[3]
                && spec_sbx_w_byte_len(w) == export_len
                && spec_sbx_w_blake3(w) == export_blake3
                && spec_sbx_w_crossing(w),
            Err(_) => !fl[1] || fl[2] || fl[3],
        }
))]
pub fn verify_sandbox_stage_exit_and_output(
    fl: [bool; 4],
    code: Option<i32>,
    diag_bytes: &[u8],
    export_blake3: [u8; 32],
    export_len: u64,
) -> Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError> {
    let is_export_stage = fl[0];
    let exited_ok = fl[1];
    let has_quota_err = fl[2];
    let has_other_err = fl[3];
    let (has_exit_code, exit_code) = match code {
        Some(c) => (true, c),
        None => (false, 0i32),
    };
    if is_export_stage && has_quota_err {
        return Err(SandboxOutputCoreError::ExportQuotaExceeded);
    }
    if !exited_ok {
        if classify_sandbox_exit_is_rlim(has_exit_code, exit_code, diag_bytes) {
            return Err(SandboxOutputCoreError::SandboxResourceLimit);
        } else {
            return Err(SandboxOutputCoreError::SandboxEscapeOrFailed);
        }
    }
    if has_quota_err {
        return Err(SandboxOutputCoreError::ExportQuotaExceeded);
    }
    if has_other_err {
        return Err(SandboxOutputCoreError::SandboxEscapeOrFailed);
    }
    Ok(VerifiedSandboxOutputWitness {
        export_blake3,
        byte_len: export_len,
        nanoda_decls: 0,
        con_ron_decls: 0,
        nanoda_stack_bytes: 0,
        leanchecker_paranoid_passed: false,
        crossing_verified: true,
    })
}

/// Validate a sandbox crossing directory / file output and mint [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => entry_count == 1
                && fl[0]
                && fl[1]
                && byte_len <= max_bytes
                && (!fl[2] || byte_len > 0)
                && spec_sbx_w_byte_len(w) == byte_len
                && spec_sbx_w_crossing(w),
            Err(_) => true,
        }
))]
pub fn verify_sandbox_crossing_file_output(
    entry_count: usize,
    fl: [bool; 4],
    byte_len: u64,
    max_bytes: u64,
    export_blake3: [u8; 32],
) -> Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError> {
    let is_reg = fl[0];
    let name_matches = fl[1];
    let require_nonempty = fl[2];
    let size_err_is_rlim = fl[3];
    if let Err(e) = verify_sandbox_crossing_output(
        entry_count,
        is_reg,
        name_matches,
        byte_len,
        max_bytes,
        require_nonempty,
    ) {
        return match e {
            SandboxCrossingCoreError::MissingCrossingFile => {
                Err(SandboxOutputCoreError::SandboxEscapeOrFailed)
            }
            SandboxCrossingCoreError::SizeQuotaExceeded => {
                if size_err_is_rlim {
                    Err(SandboxOutputCoreError::SandboxResourceLimit)
                } else {
                    Err(SandboxOutputCoreError::ExportQuotaExceeded)
                }
            }
            SandboxCrossingCoreError::EmptyOutputForbidden => {
                Err(SandboxOutputCoreError::ExportInvalid)
            }
            _ => Err(SandboxOutputCoreError::ForbiddenCrossingArtifact),
        };
    }
    if entry_count != 1 || !is_reg || !name_matches || byte_len > max_bytes {
        return Err(SandboxOutputCoreError::ForbiddenCrossingArtifact);
    }
    if require_nonempty && byte_len == 0 {
        return Err(SandboxOutputCoreError::ExportInvalid);
    }
    Ok(VerifiedSandboxOutputWitness {
        export_blake3,
        byte_len,
        nanoda_decls: 0,
        con_ron_decls: 0,
        nanoda_stack_bytes: 0,
        leanchecker_paranoid_passed: false,
        crossing_verified: true,
    })
}

/// Validate sealed export stream length + file metadata (`0o400`, regular non-symlink, under root,
/// same dev/ino) and mint a sealed [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => lens[0] > 0
                && lens[0] <= lens[1]
                && lens[2] == lens[0]
                && fl[0]
                && fl[1]
                && fl[2]
                && spec_sbx_w_byte_len(w) == lens[0]
                && spec_sbx_w_blake3(w) == export_blake3
                && spec_sbx_w_crossing(w),
            Err(_) => true,
        }
))]
pub fn verify_sealed_export_stream_and_meta(
    lens: [u64; 3],
    fl: [bool; 3],
    mode: u32,
    export_blake3: [u8; 32],
) -> Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError> {
    let byte_len = lens[0];
    let max_bytes = lens[1];
    let actual_len = lens[2];
    let is_reg = fl[0];
    let under_root = fl[1];
    let same_dev_ino = fl[2];
    if verify_sandbox_crossing_output(1, true, true, byte_len, max_bytes, true).is_err() {
        return Err(SandboxOutputCoreError::ExportInvalid);
    }
    if verify_sandbox_sealed_file_metadata(
        is_reg,
        under_root,
        actual_len,
        byte_len,
        same_dev_ino,
        mode,
        0o400u32,
    )
    .is_err()
    {
        return Err(SandboxOutputCoreError::SealedExportTampered);
    }
    if byte_len == 0
        || byte_len > max_bytes
        || actual_len != byte_len
        || !is_reg
        || !under_root
        || !same_dev_ino
    {
        return Err(SandboxOutputCoreError::SealedExportTampered);
    }
    Ok(VerifiedSandboxOutputWitness {
        export_blake3,
        byte_len,
        nanoda_decls: 0,
        con_ron_decls: 0,
        nanoda_stack_bytes: 0,
        leanchecker_paranoid_passed: false,
        crossing_verified: true,
    })
}

/// Expand a single compressed Option B pin-table token into `out` (`<= 128` bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(out)@.len() == OPTB_PIN_KEY_BUF_LEN,
    ensures
        final(out)@.len() == OPTB_PIN_KEY_BUF_LEN,
        match res {
            Ok(n) => n <= OPTB_PIN_KEY_BUF_LEN,
            Err(_) => true,
        }
))]
pub fn xpin_expand_token(src: &[u8], out: &mut [u8]) -> Result<usize, SandboxOutputCoreError> {
    if src.len() > OPTB_PIN_KEY_BUF_LEN {
        return Err(SandboxOutputCoreError::PinBufferOverflow);
    }
    let mut a = [0u8; OPTB_PIN_KEY_BUF_LEN];
    let mut b = [0u8; OPTB_PIN_KEY_BUF_LEN];
    let mut cur_len: usize = src.len();
    let mut ci: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= cur_len,
            cur_len == src@.len(),
            cur_len <= OPTB_PIN_KEY_BUF_LEN,
        decreases cur_len - ci,
    ))]
    while ci < cur_len {
        a[ci] = src[ci];
        ci = ci + 1;
    }
    let mut use_a = true;
    let mut d: usize = OPTB_PIN_DICT_LEN;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= OPTB_PIN_DICT_LEN,
            cur_len <= OPTB_PIN_KEY_BUF_LEN,
            out@.len() == OPTB_PIN_KEY_BUF_LEN,
        decreases d,
    ))]
    while d > 0 {
        d = d - 1;
        let key = OPTB_PIN_KEY_BYTES[d];
        let val = OPTB_PIN_DICT_VALS[d].as_bytes();
        let mut next_len: usize = 0;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= cur_len,
                cur_len <= OPTB_PIN_KEY_BUF_LEN,
                next_len <= OPTB_PIN_KEY_BUF_LEN,
                out@.len() == OPTB_PIN_KEY_BUF_LEN,
            decreases cur_len - i,
        ))]
        while i < cur_len {
            let ch = if use_a { a[i] } else { b[i] };
            if ch == key {
                if val.len() > OPTB_PIN_KEY_BUF_LEN - next_len {
                    return Err(SandboxOutputCoreError::PinBufferOverflow);
                }
                let mut k: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= val@.len(),
                        next_len <= OPTB_PIN_KEY_BUF_LEN,
                        val@.len() - k <= OPTB_PIN_KEY_BUF_LEN - next_len,
                    decreases val@.len() - k,
                ))]
                while k < val.len() {
                    if use_a {
                        b[next_len] = val[k];
                    } else {
                        a[next_len] = val[k];
                    }
                    next_len = next_len + 1;
                    k = k + 1;
                }
            } else {
                if next_len >= OPTB_PIN_KEY_BUF_LEN {
                    return Err(SandboxOutputCoreError::PinBufferOverflow);
                }
                if use_a {
                    b[next_len] = ch;
                } else {
                    a[next_len] = ch;
                }
                next_len = next_len + 1;
            }
            i = i + 1;
        }
        cur_len = next_len;
        use_a = !use_a;
    }
    let mut oi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            oi <= cur_len,
            cur_len <= OPTB_PIN_KEY_BUF_LEN,
            out@.len() == OPTB_PIN_KEY_BUF_LEN,
        decreases cur_len - oi,
    ))]
    while oi < cur_len {
        out[oi] = if use_a { a[oi] } else { b[oi] };
        oi = oi + 1;
    }
    Ok(cur_len)
}

/// Scan the next whitespace-delimited token span `(start, end)` in `tbl` starting at `cursor`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        cursor <= tbl@.len(),
    ensures
        match res {
            Some((s, e)) => cursor <= s && s < e && e <= tbl@.len(),
            None => true,
        }
))]
pub fn next_ws_token_span(tbl: &[u8], cursor: usize) -> Option<UsizePair> {
    let n = tbl.len();
    let mut s = cursor;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor <= s && s <= n,
            n == tbl@.len(),
        decreases n - s,
    ))]
    while s < n && is_ascii_ws_byte(tbl[s]) {
        s = s + 1;
    }
    if s >= n {
        return None;
    }
    let mut e = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= e && e <= n,
            n == tbl@.len(),
        decreases n - e,
    ))]
    while e < n && !is_ascii_ws_byte(tbl[e]) {
        e = e + 1;
    }
    Some((s, e))
}

/// Parse the next `(expanded_full_key, decoded_base85_digest32)` entry from a compressed Option B
/// pinned base-closure table, updating the active `@namespace` prefix in `pfx_buf[..*pfx_len]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        cursor <= tbl@.len(),
        old(pfx_buf)@.len() == OPTB_PIN_KEY_BUF_LEN,
        *old(pfx_len) <= OPTB_PIN_KEY_BUF_LEN,
        old(key_buf)@.len() == OPTB_PIN_KEY_BUF_LEN,
    ensures
        *final(pfx_len) <= OPTB_PIN_KEY_BUF_LEN,
        match res {
            Ok(Some(ent)) => ent.key_len <= OPTB_PIN_KEY_BUF_LEN
                && cursor < ent.next_cursor
                && ent.next_cursor <= tbl@.len(),
            Ok(None) => true,
            Err(_) => true,
        }
))]
pub fn parse_next_pin_table_entry(
    tbl: &[u8],
    cursor: usize,
    pfx_buf: &mut [u8],
    pfx_len: &mut usize,
    key_buf: &mut [u8],
) -> Result<Option<PinTableEntry>, SandboxOutputCoreError> {
    let mut pos = cursor;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor <= pos && pos <= tbl@.len(),
            pfx_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
            *pfx_len <= OPTB_PIN_KEY_BUF_LEN,
            key_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
        decreases tbl@.len() - pos,
    ))]
    while pos < tbl.len() {
        let (ts, te) = match next_ws_token_span(tbl, pos) {
            Some(sp) => sp,
            None => return Ok(None),
        };
        if tbl[ts] == 0x40u8 {
            let new_len = match xpin_expand_token(&tbl[ts + 1..te], pfx_buf) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
            *pfx_len = new_len;
            pos = te;
        } else {
            let (ds, de) = match next_ws_token_span(tbl, te) {
                Some(sp) => sp,
                None => return Err(SandboxOutputCoreError::PinTableMalformed),
            };
            let digest = match decode_base85_digest32(&tbl[ds..de]) {
                Ok(d) => d,
                Err(_) => return Err(SandboxOutputCoreError::PinTableMalformed),
            };
            let mut tok_buf = [0u8; OPTB_PIN_KEY_BUF_LEN];
            let tok_len = match xpin_expand_token(&tbl[ts..te], &mut tok_buf) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
            let pl = *pfx_len;
            let full_len = if pl == 0 {
                let mut i: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= tok_len,
                        tok_len <= OPTB_PIN_KEY_BUF_LEN,
                        key_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
                    decreases tok_len - i,
                ))]
                while i < tok_len {
                    key_buf[i] = tok_buf[i];
                    i = i + 1;
                }
                tok_len
            } else {
                if pl >= OPTB_PIN_KEY_BUF_LEN || tok_len > OPTB_PIN_KEY_BUF_LEN - pl - 1 {
                    return Err(SandboxOutputCoreError::PinBufferOverflow);
                }
                let mut i: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= pl,
                        pl < OPTB_PIN_KEY_BUF_LEN,
                        pfx_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
                        key_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
                    decreases pl - i,
                ))]
                while i < pl {
                    key_buf[i] = pfx_buf[i];
                    i = i + 1;
                }
                key_buf[pl] = 0x2eu8;
                let mut j: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= tok_len,
                        pl + 1 + tok_len <= OPTB_PIN_KEY_BUF_LEN,
                        key_buf@.len() == OPTB_PIN_KEY_BUF_LEN,
                    decreases tok_len - j,
                ))]
                while j < tok_len {
                    key_buf[pl + 1 + j] = tok_buf[j];
                    j = j + 1;
                }
                pl + 1 + tok_len
            };
            return Ok(Some(PinTableEntry {
                key_len: full_len,
                digest,
                next_cursor: de,
            }));
        }
    }
    Ok(None)
}

/// Map `noble_verify_core::option_b_dag` error codes to canonical `E_OPTB_*` sandbox codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn map_optb_nostd_error_code(code: &'static str) -> &'static str {
    let b = code.as_bytes();
    if bytes_eq_slice(b, "E_NOSTD_OPTB_PARSE_INVALID".as_bytes())
        || bytes_eq_slice(b, "E_NOSTD_OPTB_INVALID_NAT_LIT".as_bytes())
    {
        E_OPTB_EXPORT_INVALID
    } else if bytes_eq_slice(b, "E_NOSTD_OPTB_BASE_DIGEST_MISMATCH".as_bytes()) {
        E_OPTB_UNPINNED_BASE_DECL
    } else if bytes_eq_slice(b, "E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH".as_bytes()) {
        E_OPTB_BINDING_MISMATCH
    } else if bytes_eq_slice(b, "E_NOSTD_OPTB_STMT_MISMATCH".as_bytes()) {
        E_OPTB_PROPOSITION_MISMATCH
    } else {
        code
    }
}

/// Enforce Option B NDJSON line length bound (`<= 16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> line_len <= OPTB_MAX_NDJSON_LINE_BYTES,
))]
pub const fn verify_ndjson_line_bounds(line_len: usize) -> Result<(), SandboxOutputCoreError> {
    if line_len <= OPTB_MAX_NDJSON_LINE_BYTES {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::ExportInvalid)
    }
}

/// Verify that an Option B Lean string literal definition matches the canonical 64-byte lower hex
/// encoding of a 32-byte BLAKE3 identity digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => actual_str@.len() == 64,
            Err(SandboxOutputCoreError::BindingMismatch) => true,
            Err(_) => false,
        }
))]
pub fn verify_binding_def_hex_match(
    actual_str: &[u8],
    expected: &[u8; 32],
) -> Result<(), SandboxOutputCoreError> {
    let exp_hex = encode_hex32_lower(expected);
    if ct_slice_eq_64(actual_str, &exp_hex) {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::BindingMismatch)
    }
}

/// Verify behavioral spec expected-def policy (`decl_kind_tag`: `0` = Def, `1` = Thm, else invalid)
/// and Merkle digest equality, delegating directly to `verify_behavioral_spec_def_policy`.
/// Returns `true` if `Def`, `false` if `Thm`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(is_def) => digest_eq
                && spec_behavioral_spec_valid(is_consumer, decl_kind_tag, has_val, has_nonbase, digest_eq)
                && (is_def <==> decl_kind_tag == 0u8),
            Err(_) => true,
        }
))]
pub fn verify_behavioral_spec_decl_policy(
    is_consumer: bool,
    decl_kind_tag: u8,
    has_val: bool,
    has_nonbase: bool,
    digest_eq: bool,
) -> Result<bool, SandboxOutputCoreError> {
    if decl_kind_tag == 0u8 && has_val {
        if crate::tcb_parsers::sandbox_preflight_core::verify_behavioral_spec_def_policy(
            is_consumer,
            false,
            has_nonbase,
        )
        .is_err()
        {
            return Err(SandboxOutputCoreError::BindingMismatch);
        }
        if is_consumer && has_nonbase {
            return Err(SandboxOutputCoreError::BindingMismatch);
        }
        if !digest_eq {
            return Err(SandboxOutputCoreError::ExpectedDefValueMismatch);
        }
        Ok(true)
    } else if decl_kind_tag == 1u8 {
        if crate::tcb_parsers::sandbox_preflight_core::verify_behavioral_spec_def_policy(
            is_consumer,
            true,
            false,
        )
        .is_err()
        {
            return Err(SandboxOutputCoreError::BindingMismatch);
        }
        if is_consumer {
            return Err(SandboxOutputCoreError::BindingMismatch);
        }
        if !digest_eq {
            return Err(SandboxOutputCoreError::ExpectedDefValueMismatch);
        }
        Ok(false)
    } else {
        Err(SandboxOutputCoreError::BindingMismatch)
    }
}

/// Parse `Checked <N> declarations with no errors` from `nanoda_bin` stdout bytes (`N > 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(n) => n > 0,
            None => true,
        }
))]
pub fn parse_nanoda_checked_count_bytes(stdout: &[u8]) -> Option<usize> {
    let prefix = "Checked ".as_bytes();
    let suffix = " declarations with no errors".as_bytes();
    if prefix.len() != 8 || suffix.len() != 28 {
        return None;
    }
    let n = stdout.len();
    let mut start: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= n,
            n == stdout@.len(),
            prefix@.len() == 8,
            suffix@.len() == 28,
        decreases n - start,
    ))]
    while start < n {
        let mut end: usize = start;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                start <= end && end <= n,
                n == stdout@.len(),
            decreases n - end,
        ))]
        while end < n && stdout[end] != 0x0au8 {
            end = end + 1;
        }
        let line = &stdout[start..end];
        let (ts, te) = trim_ascii_ws_bounds(line);
        let trimmed = &line[ts..te];
        let min_len: usize = 36;
        if trimmed.len() > min_len
            && bytes_eq_slice(&trimmed[0..prefix.len()], prefix)
            && bytes_eq_slice(
                &trimmed[trimmed.len() - suffix.len()..trimmed.len()],
                suffix,
            )
        {
            let num_slice = &trimmed[prefix.len()..trimmed.len() - suffix.len()];
            if let Ok(v) = parse_cli_u64_decimal(num_slice) {
                if v > 0 && v <= usize::MAX as u64 {
                    return Some(v as usize);
                }
            }
        }
        start = if end < n { end + 1 } else { n };
    }
    None
}

/// Verify `con-ron` standalone backstop binary pin (`is_file && sha256 == pinned`) and exact
/// declaration count parity, minting a sealed [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => is_file
                && cnts[0] == cnts[1]
                && spec_sbx_w_con_ron_decls(w) == cnts[0]
                && spec_sbx_w_blake3(w) == export_blake3
                && spec_sbx_w_byte_len(w) == raw_len,
            Err(_) => true,
        }
))]
pub fn verify_con_ron_backstop_output(
    is_file: bool,
    shas: [&[u8]; 2],
    cnts: [usize; 2],
    export_blake3: [u8; 32],
    raw_len: u64,
) -> Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError> {
    let actual_sha256 = shas[0];
    let pinned_sha256 = shas[1];
    let got_count = cnts[0];
    let expected_count = cnts[1];
    if !is_file || !ct_slice_eq_64(actual_sha256, pinned_sha256) {
        return Err(SandboxOutputCoreError::UnpinnedKernel);
    }
    if got_count != expected_count {
        return Err(SandboxOutputCoreError::ConRonBackstopRejected);
    }
    Ok(VerifiedSandboxOutputWitness {
        export_blake3,
        byte_len: raw_len,
        nanoda_decls: 0,
        con_ron_decls: got_count,
        nanoda_stack_bytes: 0,
        leanchecker_paranoid_passed: false,
        crossing_verified: true,
    })
}

/// Verify `nanoda_bin` (strict 8 MiB stack, exit 0, exact decl count), `con-ron` (jobs in `1..=8`,
/// exact top-level decl count), and `leanchecker-paranoid` (`--fresh`, empty stderr, clean stdout),
/// minting a sealed [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_triple_kernel_output_sound(w, counts[0], counts[2])
                && spec_sbx_w_blake3(w) == export_blake3
                && spec_sbx_w_byte_len(w) == stk_len[1]
                && spec_sbx_w_crossing(w),
            Err(_) => true,
        }
))]
pub fn verify_option_b_triple_kernel_outputs(
    fl: [bool; 3],
    nanoda_code: Option<i32>,
    outs: [&[u8]; 3],
    counts: [usize; 3],
    con_ron_jobs: u8,
    stk_len: [u64; 2],
    export_blake3: [u8; 32],
) -> Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError> {
    let nanoda_ok = fl[0];
    let paranoid_ok = fl[1];
    let paranoid_zero = fl[2];
    let nanoda_stdout = outs[0];
    let paranoid_stdout = outs[1];
    let paranoid_stderr = outs[2];
    let stack_bytes = stk_len[0];
    let export_len = stk_len[1];
    let expected_dag_decls = counts[0];
    let con_ron_count = counts[1];
    let expected_top_decls = counts[2];
    if !nanoda_ok || !matches!(nanoda_code, Some(0)) {
        return Err(SandboxOutputCoreError::NanodaFailed);
    }
    let nc = match parse_nanoda_checked_count_bytes(nanoda_stdout) {
        Some(n) if n == expected_dag_decls => n,
        _ => return Err(SandboxOutputCoreError::NanodaFailed),
    };
    if con_ron_count != expected_top_decls || verify_sandbox_con_ron_jobs(con_ron_jobs).is_err() {
        return Err(SandboxOutputCoreError::ConRonFailed);
    }
    if verify_paranoid_stdout_stderr(paranoid_ok, paranoid_zero, paranoid_stdout, paranoid_stderr)
        .is_err()
    {
        return Err(SandboxOutputCoreError::ParanoidFailed);
    }
    let rw = match verify_triple_kernel_replay_witness(
        true,
        stack_bytes,
        nc,
        expected_dag_decls,
        true,
        con_ron_jobs,
        con_ron_count,
        expected_top_decls,
        true,
    ) {
        Ok(w) => w,
        Err(_) => return Err(SandboxOutputCoreError::ReplayIncomplete),
    };
    if rw.nanoda_stack_size_bytes() != OPTB_REQUIRED_NANODA_STACK_BYTES
        || rw.nanoda_decls() == 0
        || rw.nanoda_decls() != expected_dag_decls
        || rw.con_ron_decls() == 0
        || rw.con_ron_decls() != expected_top_decls
        || !rw.leanchecker_paranoid_passed()
    {
        return Err(SandboxOutputCoreError::ReplayIncomplete);
    }
    Ok(VerifiedSandboxOutputWitness {
        export_blake3,
        byte_len: export_len,
        nanoda_decls: rw.nanoda_decls(),
        con_ron_decls: rw.con_ron_decls(),
        nanoda_stack_bytes: rw.nanoda_stack_size_bytes(),
        leanchecker_paranoid_passed: rw.leanchecker_paranoid_passed(),
        crossing_verified: true,
    })
}

// ============================================================================
// 9. Additional Verified Predicates, Policy Checks & Formal Proof Lemmas
// ============================================================================

/// Check whether a section type is a symbol table (`SHT_SYMTAB` or `SHT_DYNSYM`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (sh_type == SHT_SYMTAB || sh_type == SHT_DYNSYM),
))]
pub const fn is_elf_symtab_section_type(sh_type: u32) -> bool {
    sh_type == SHT_SYMTAB || sh_type == SHT_DYNSYM
}

/// Check whether a section should be scanned for IFUNCs (excluding `skip_idx`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (idx != skip_idx && (sh_type == SHT_DYNSYM || (include_symtab && sh_type == SHT_SYMTAB))),
))]
pub const fn should_scan_section_for_ifunc(
    idx: usize,
    skip_idx: usize,
    sh_type: u32,
    include_symtab: bool,
) -> bool {
    idx != skip_idx && (sh_type == SHT_DYNSYM || (include_symtab && sh_type == SHT_SYMTAB))
}

/// Check whether an ELF section is an allocated relocation section (`SHF_ALLOC` + `SHT_RELA|SHT_REL` + non-empty).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((sh_type == SHT_RELA || sh_type == SHT_REL) && (sh_flags & PCC_SHF_ALLOC) != 0 && sh_size > 0),
))]
pub const fn is_alloc_reloc_section(sh_type: u32, sh_flags: u64, sh_size: u64) -> bool {
    (sh_type == SHT_RELA || sh_type == SHT_REL) && (sh_flags & PCC_SHF_ALLOC) != 0 && sh_size > 0
}

/// Check whether a `PT_LOAD` segment is writable and non-executable (`PF_W && !PF_X`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((p_flags & PF_W) != 0 && (p_flags & PF_X) == 0),
))]
pub const fn is_writable_nonexec_pt_load(p_flags: u32) -> bool {
    (p_flags & PF_W) != 0 && (p_flags & PF_X) == 0
}

/// Check whether an ELF file type is a loaded image (`ET_DYN` or `ET_EXEC`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (e_type == 2u16 || e_type == 3u16),
))]
pub const fn is_loaded_elf_type(e_type: u16) -> bool {
    e_type == 2u16 || e_type == 3u16
}

/// Verify `PT_DYNAMIC` count for a loaded ELF image (exactly 1 required; 0 -> `LoaderViewMismatch`, >1 -> `MultiplePtDynamic`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => pt_dynamic_count == 1,
            Err(PccElfCoreCliError::LoaderViewMismatch) => pt_dynamic_count == 0,
            Err(PccElfCoreCliError::MultiplePtDynamic) => pt_dynamic_count > 1,
            Err(_) => false,
        }
))]
pub const fn verify_single_pt_dynamic_count(
    pt_dynamic_count: usize,
) -> Result<(), PccElfCoreCliError> {
    if pt_dynamic_count == 0 {
        Err(PccElfCoreCliError::LoaderViewMismatch)
    } else if pt_dynamic_count > 1 {
        Err(PccElfCoreCliError::MultiplePtDynamic)
    } else {
        Ok(())
    }
}

/// Verify Option B companion theorem `And` shape predicate (non-linked StoreWorld companion).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (is_and && arg_len == 2 && no_link && c1_eq_c2 && r1_eq_r2 && ob_r1),
))]
pub const fn verify_companion_and_shape(
    is_and: bool,
    arg_len: usize,
    no_link: bool,
    c1_eq_c2: bool,
    r1_eq_r2: bool,
    ob_r1: bool,
) -> bool {
    is_and && arg_len == 2 && no_link && c1_eq_c2 && r1_eq_r2 && ob_r1
}

/// Verify Option B `Eq` application arity (`Eq` takes exactly 3 arguments: type, lhs, rhs).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (is_eq && arg_len == 3),
))]
pub const fn is_eq_app_arity(is_eq: bool, arg_len: usize) -> bool {
    is_eq && arg_len == 3
}

/// Verify Option B StoreWorld companion equation arity (`evalStoreWorldProg` = 7, `swStepBound` = 3).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (fl[0] && fl[1] && lens[0] == lens[2] && lens[1] == lens[2] && fl[2] && fl[3]),
))]
pub const fn is_sw_companion_eq_match(fl: [bool; 4], lens: [usize; 3]) -> bool {
    fl[0] && fl[1] && lens[0] == lens[2] && lens[1] == lens[2] && fl[2] && fl[3]
}

/// Verify Option B declaration is monomorphic (zero universe level parameters).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> level_param_count == 0,
))]
pub const fn verify_optb_decl_monomorphic(
    level_param_count: usize,
    is_thm: bool,
) -> Result<(), SandboxOutputCoreError> {
    if level_param_count == 0 {
        Ok(())
    } else if is_thm {
        Err(SandboxOutputCoreError::ExportInvalid)
    } else {
        Err(SandboxOutputCoreError::BindingMismatch)
    }
}

/// Verify non-empty Option B NDJSON export stream.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> any_line_ingested,
))]
pub const fn verify_ndjson_nonempty(any_line_ingested: bool) -> Result<(), SandboxOutputCoreError> {
    if any_line_ingested {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::ExportInvalid)
    }
}

/// Verify Option B non-base constant binding closure membership.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> is_bound,
))]
pub const fn verify_optb_nonbase_bound(is_bound: bool) -> Result<(), SandboxOutputCoreError> {
    if is_bound {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::UnboundNonbaseConst)
    }
}

/// Verify Option B behavioral spec connectivity (`!is_companion_only || connected_to_theorem`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!is_companion_only || connected_to_theorem),
))]
pub const fn verify_optb_spec_connected(
    is_companion_only: bool,
    connected_to_theorem: bool,
) -> Result<(), SandboxOutputCoreError> {
    if !is_companion_only || connected_to_theorem {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::SpecBindingDisconnected)
    }
}

/// Verify Option B replay timeout floor (`>= 1000` ms for standalone `con-ron` backstop).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= 1_000u64,
        res >= requested_ms,
))]
pub const fn clamp_con_ron_backstop_timeout_ms(requested_ms: u64) -> u64 {
    if requested_ms < 1_000u64 {
        1_000u64
    } else {
        requested_ms
    }
}

/// Verify Option B preflight rejection diagnostic formatting category (`0..=7` static, `8..=9` prefixed, `10` token).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 2u8,
))]
pub const fn classify_preflight_label_format(label_idx: usize) -> u8 {
    if label_idx <= 7 {
        0u8
    } else if label_idx == 8 || label_idx == 9 {
        1u8
    } else {
        2u8
    }
}

/// Verify `all_expected_pins_supplied` boolean for `verify-lms-envelope` JSON reporting.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (supplied_count == total_count),
))]
pub const fn cli_all_expected_pins_supplied(supplied_count: usize, total_count: usize) -> bool {
    supplied_count == total_count
}

/// Verify `resolve_portable_tool_path` sibling/PATH fallback priority (`0` = explicit, `1` = toolchain_dir, `2` = search).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 2u8,
))]
pub const fn classify_tool_path_resolution_stage(
    use_explicit: bool,
    has_toolchain_dir: bool,
) -> u8 {
    if use_explicit {
        0u8
    } else if has_toolchain_dir {
        1u8
    } else {
        2u8
    }
}

/// Verify scrubbed Lean subprocess environment `LEAN_PATH` inclusion predicate.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (lean_path_count > 0 && join_succeeded),
))]
pub const fn should_set_scrubbed_lean_path(lean_path_count: usize, join_succeeded: bool) -> bool {
    lean_path_count > 0 && join_succeeded
}

/// Verify `OptionBPinnedBaseClosure` protected namespace count includes base 20 + extra prefixes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= 20,
        extra_count <= usize::MAX - 20 ==> res == 20 + extra_count,
))]
pub const fn expected_protected_ns_count(extra_count: usize) -> usize {
    if extra_count <= usize::MAX - 20 {
        20 + extra_count
    } else {
        usize::MAX
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_single_pt_dynamic_valid(pt_dynamic_count: usize) -> bool {
    pt_dynamic_count == 1
}

pub open spec fn spec_symtab_shndx_valid(sh_type: u32, already_present: bool) -> bool {
    !(sh_type == PCC_SHT_SYMTAB_SHNDX && already_present)
}

pub open spec fn spec_con_ron_backstop_timeout(ms: u64) -> u64 {
    if ms < 1_000u64 { 1_000u64 } else { ms }
}

pub open spec fn spec_ndjson_line_valid(len: usize) -> bool {
    len <= OPTB_MAX_NDJSON_LINE_BYTES
}

pub open spec fn spec_behavioral_spec_valid(
    is_consumer: bool,
    decl_kind_tag: u8,
    has_val: bool,
    has_nonbase: bool,
    digest_eq: bool,
) -> bool {
    digest_eq
        && ((decl_kind_tag == 0u8 && has_val && !(is_consumer && has_nonbase))
            || (decl_kind_tag == 1u8 && !is_consumer))
}

pub open spec fn spec_sib_so_valid(candidate_count: usize, is_pinned: bool) -> bool {
    !(candidate_count == 0 && is_pinned)
}

pub open spec fn spec_sandbox_dir_attempt_valid(attempt: u64) -> bool {
    attempt < PCC_SANDBOX_DIR_MAX_ATTEMPTS
}

pub open spec fn spec_optb_decl_monomorphic(level_param_count: usize) -> bool {
    level_param_count == 0
}

pub open spec fn spec_optb_spec_connected(is_companion_only: bool, connected: bool) -> bool {
    !is_companion_only || connected
}

pub open spec fn spec_writable_nonexec_pt_load(p_flags: u32) -> bool {
    (p_flags & PF_W) != 0 && (p_flags & PF_X) == 0
}

pub open spec fn spec_loaded_elf_type(e_type: u16) -> bool {
    e_type == 2u16 || e_type == 3u16
}

/// Proves zero `PT_DYNAMIC` count fails strict single-PT_DYNAMIC validity.
pub proof fn lemma_zero_pt_dynamic_rejected()
    ensures
        !spec_single_pt_dynamic_valid(0),
{
}

/// Proves multiple `PT_DYNAMIC` headers fail strict single-PT_DYNAMIC validity.
pub proof fn lemma_multiple_pt_dynamic_rejected(c: usize)
    requires
        c > 1,
    ensures
        !spec_single_pt_dynamic_valid(c),
{
}

/// Proves `SHT_SYMTAB_SHNDX` duplicate insertion is always rejected.
pub proof fn lemma_duplicate_symtab_shndx_rejected()
    ensures
        !spec_symtab_shndx_valid(PCC_SHT_SYMTAB_SHNDX, true),
{
}

/// Proves `con-ron` backstop timeout is always at least `1_000` ms.
pub proof fn lemma_con_ron_backstop_timeout_at_least_1s(ms: u64)
    ensures
        spec_con_ron_backstop_timeout(ms) >= 1_000u64,
{
}

/// Proves oversized NDJSON lines (`> 16 MiB`) are rejected.
pub proof fn lemma_oversized_ndjson_line_rejected(len: usize)
    requires
        len > OPTB_MAX_NDJSON_LINE_BYTES,
    ensures
        !spec_ndjson_line_valid(len),
{
}

/// Proves consumer-generated obligations reject theorem-kind behavioral specs (must be pure base-only Def).
pub proof fn lemma_consumer_behavioral_spec_thm_rejected(
    has_val: bool,
    has_nonbase: bool,
    digest_eq: bool,
)
    ensures
        !spec_behavioral_spec_valid(true, 1u8, has_val, has_nonbase, digest_eq),
{
}

/// Proves behavioral spec definitions containing non-base constants are rejected.
pub proof fn lemma_behavioral_spec_nonbase_rejected(digest_eq: bool)
    ensures
        !spec_behavioral_spec_valid(true, 0u8, true, true, digest_eq),
{
}

/// Proves behavioral spec Merkle digest mismatch is always rejected.
pub proof fn lemma_behavioral_spec_digest_mismatch_rejected(
    is_consumer: bool,
    kind_tag: u8,
    has_val: bool,
)
    ensures
        !spec_behavioral_spec_valid(is_consumer, kind_tag, has_val, false, false),
{
}

/// Proves empty sibling `.so` candidate list is rejected when pinned.
pub proof fn lemma_missing_pinned_sib_so_rejected()
    ensures
        !spec_sib_so_valid(0, true),
{
}

/// Proves sandbox directory creation attempt slot `>= 16` is always exhausted.
pub proof fn lemma_sandbox_dir_attempt_ge_16_exhausted(a: u64)
    requires
        a >= 16u64,
    ensures
        !spec_sandbox_dir_attempt_valid(a),
{
}

/// Proves polymorphic Option B declarations (`level_param_count > 0`) are always rejected.
pub proof fn lemma_polymorphic_optb_decl_rejected(lp: usize)
    requires
        lp > 0,
    ensures
        !spec_optb_decl_monomorphic(lp),
{
}

/// Proves disconnected companion-only spec binding fails connectivity.
pub proof fn lemma_disconnected_companion_spec_rejected()
    ensures
        !spec_optb_spec_connected(true, false),
{
}

/// Proves writable + executable `PT_LOAD` (`PF_W | PF_X`) is never classified as writable non-exec.
pub proof fn lemma_wx_pt_load_not_writable_nonexec(p_flags: u32)
    requires
        (p_flags & PF_X) != 0,
    ensures
        !spec_writable_nonexec_pt_load(p_flags),
{
}

/// Proves `ET_REL` (`1`) is never classified as a loaded ELF type.
pub proof fn lemma_et_rel_not_loaded_elf()
    ensures
        !spec_loaded_elf_type(1u16),
{
}

} // verus!

// ============================================================================
// 10. Verified End-to-End ELF64 Loaded/Relocatable & Option B DAG Helpers
// ============================================================================

/// Result of verifying dynamic sections, `PT_DYNAMIC`, symtab/strtab mapping, and hash metadata.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct LoadedDynMetaCoreOut {
    pub dv: ElfDynamicTableView,
    pub dyn_vaddr: u64,
    pub dyn_memsz: u64,
    pub tags: ParsedDynamicTags,
    pub md_off: usize,
    pub md_len: usize,
    pub sv_meta: Option<crate::tcb_parsers::elf_view_core::SysvHashMeta>,
    pub gn_meta: Option<crate::tcb_parsers::elf_view_core::GnuHashMeta>,
}

/// Result of verifying dynamic symtab/strtab/hash-table lookup and target exec span.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct LoadedDynsymCoreOut {
    pub dynsym_idx: usize,
    pub dynstr_idx: usize,
    pub target_sec_idx: usize,
    pub sym_budget_used: usize,
    pub fn_vaddr: u64,
    pub fn_end: u64,
    pub fn_size: u64,
    pub fn_file_off: u64,
    pub fn_off_u: usize,
    pub fn_len_u: usize,
    pub dyn_vaddr: u64,
    pub dyn_memsz: u64,
    pub tags: ParsedDynamicTags,
    pub sv_span: Option<U64Pair>,
    pub gn_span: Option<U64Pair>,
    pub text_witness: VerifiedSandboxOutputWitness,
}

/// Result of verifying relocatable (`ET_REL`) symbol extraction and relocations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct RelExtractOut {
    pub file_offset: u64,
    pub slice_start: usize,
    pub slice_end: usize,
    pub text_witness: VerifiedSandboxOutputWitness,
}

/// Canonical 5 Option B binding definition Lean names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDING_DEF_NAMES: [&'static str; 5] = [
    OPTB_BINDING_DEF_SPEC_ID_STR,
    OPTB_BINDING_DEF_CONTRACT_ID_STR,
    OPTB_BINDING_DEF_ABI_ID_STR,
    OPTB_BINDING_DEF_CANDIDATE_SSA_STR,
    OPTB_BINDING_DEF_ARTIFACT_STR,
];

/// Canonical JSON field names for `verify-lms-envelope --kind approval` pins.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLI_LMS_APPROVAL_PIN_NAMES: [&'static str; 4] =
    ["dossier_blake3", "spec_id", "contract_id", "abi_id"];

/// Canonical JSON field names for `verify-lms-envelope --kind receipt` pins.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLI_LMS_RECEIPT_PIN_NAMES: [&'static str; 2] = ["artifact_blake3", "claim_id"];

/// In-place selection sort of `ivs[0..count]` by `(lo, hi)` in pure `#![no_std]` Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        count <= old(ivs)@.len(),
    ensures
        final(ivs)@.len() == old(ivs)@.len(),
        forall|a: int, b: int| 0 <= a < b < count as int ==> {
            let x = #[trigger] final(ivs)@[a];
            let y = #[trigger] final(ivs)@[b];
            x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
        },
))]
pub fn sort_intervals_by_lo_hi(ivs: &mut [HalfOpenInterval], count: usize) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ivs@.len() == old(ivs)@.len(),
            i <= count && count <= ivs@.len(),
            forall|a: int, b: int| 0 <= a < b < i as int ==> {
                let x = #[trigger] ivs@[a];
                let y = #[trigger] ivs@[b];
                x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
            },
            forall|a: int, b: int| 0 <= a < i as int && i as int <= b < count as int ==> {
                let x = #[trigger] ivs@[a];
                let y = #[trigger] ivs@[b];
                x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
            },
        decreases count - i,
    ))]
    while i < count {
        let mut min_idx = i;
        let mut j = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ivs@.len() == old(ivs)@.len(),
                i < count && count <= ivs@.len(),
                i <= min_idx && min_idx < j && j <= count,
                forall|a: int, b: int| 0 <= a < b < i as int ==> {
                    let x = #[trigger] ivs@[a];
                    let y = #[trigger] ivs@[b];
                    x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
                },
                forall|a: int, b: int| 0 <= a < i as int && i as int <= b < count as int ==> {
                    let x = #[trigger] ivs@[a];
                    let y = #[trigger] ivs@[b];
                    x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
                },
                forall|k: int| i as int <= k < j as int ==> {
                    let x = ivs@[min_idx as int];
                    let y = #[trigger] ivs@[k];
                    x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi)
                },
            decreases count - j,
        ))]
        while j < count {
            let cur = ivs[j];
            let best = ivs[min_idx];
            if cur.lo < best.lo || (cur.lo == best.lo && cur.hi < best.hi) {
                min_idx = j;
            }
            j = j + 1;
        }
        if min_idx != i {
            let tmp = ivs[i];
            ivs[i] = ivs[min_idx];
            ivs[min_idx] = tmp;
        }
        i = i + 1;
    }
}

/// Merge sorted non-empty half-open intervals in `ivs[0..count]` in place, returning merged count.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        count <= old(ivs)@.len(),
    ensures
        final(ivs)@.len() == old(ivs)@.len(),
        match res {
            Ok(n) => n <= count && n <= final(ivs)@.len(),
            Err(_) => true,
        }
))]
pub fn merge_sorted_intervals_prefix(
    ivs: &mut [HalfOpenInterval],
    count: usize,
) -> Result<usize, PccElfCoreCliError> {
    if count == 0 {
        return Ok(0);
    }
    if ivs[0].lo >= ivs[0].hi {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut out_len: usize = 1;
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ivs@.len() == old(ivs)@.len(),
            count <= ivs@.len(),
            1 <= out_len && out_len <= i && i <= count,
        decreases count - i,
    ))]
    while i < count {
        let cur = ivs[i];
        let prev = ivs[out_len - 1];
        if cur.lo >= cur.hi || cur.lo < prev.lo {
            return Err(PccElfCoreCliError::LoaderViewMismatch);
        }
        if cur.lo <= prev.hi {
            if cur.hi > prev.hi {
                ivs[out_len - 1] = HalfOpenInterval {
                    lo: prev.lo,
                    hi: cur.hi,
                };
            }
        } else {
            ivs[out_len] = cur;
            out_len = out_len + 1;
        }
        i = i + 1;
    }
    Ok(out_len)
}

/// Extract a section's file-backed byte range `(start, end)` from [`ElfSectionMeta`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e)) => s <= e && e <= file_len,
            Err(_) => true,
        }
))]
pub fn section_meta_data_span(
    file_len: usize,
    meta: ElfSectionMeta,
) -> Result<UsizePair, PccElfCoreCliError> {
    validate_shdr_data_span(file_len, meta.sh_type, meta.sh_offset, meta.sh_size)
}

/// Phase 1 of loaded ELF64 auditing: verify sections, `PT_DYNAMIC`, `SHT_DYNAMIC`,
/// `.dynsym`/`.dynstr` loader-view equality, and parse SysV/GNU hash table metadata.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => out.dv.dynsym_idx < metas@.len()
                && out.dv.dynstr_idx < metas@.len()
                && out.md_off <= b@.len()
                && out.md_len <= b@.len() - out.md_off,
            Err(_) => true,
        }
))]
pub fn verify_loaded_dyn_and_parse_hashes_core(
    b: &[u8],
    ls: &[PtLoadEntry],
    metas: &[ElfSectionMeta],
    sec_names: &[&[u8]],
    dp: [u64; 4],
) -> Result<LoadedDynMetaCoreOut, PccElfCoreCliError> {
    if metas.len() != sec_names.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    if validate_pt_load_geometry(ls, b.len() as u64).is_err() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let ds_idx = match audit_loaded_sections_and_find_dynsym(metas, sec_names) {
        Ok(idx) => idx,
        Err(e) => return Err(e),
    };
    let dyn_w = match crate::tcb_parsers::elf_view_core::verify_pt_dynamic_table(
        b, ls, dp[0], dp[1], dp[2], dp[3],
    ) {
        Ok(w) => w,
        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
    };
    let di = dyn_w.tags();
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= metas@.len(),
        decreases metas@.len() - si,
    ))]
    while si < metas.len() {
        let m = metas[si];
        if m.sh_type == crate::elf64_loader::SHT_DYNAMIC && m.sh_size > 0 {
            let (s0, s1) = match section_meta_data_span(b.len(), m) {
                Ok(sp) => sp,
                Err(e) => return Err(e),
            };
            if s1 > s0 {
                if let Err(e) = crate::tcb_parsers::elf_view_core::scan_dynamic_table(&b[s0..s1]) {
                    return Err(PccElfCoreCliError::ViewCore(e));
                }
            }
        }
        si = si + 1;
    }
    let (ds_s, ds_e) = match section_meta_data_span(b.len(), metas[ds_idx]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let ds_data = &b[ds_s..ds_e];
    let dv = match verify_dynamic_symtab_strtab_binding(&di, metas, ds_idx, ds_data.len()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (dr_s, dr_e) = match section_meta_data_span(b.len(), metas[dv.dynstr_idx]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let (md_off, md_len) = match resolve_mapped_slice(
        b,
        ls,
        dv.dt_strtab,
        dv.dt_strsz,
        ElfViewCoreError::DynstrExtentMismatch,
    ) {
        Ok(sp) => sp,
        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
    };
    if md_off > b.len() || md_len > b.len() - md_off {
        return Err(PccElfCoreCliError::DynstrExtentMismatch);
    }
    let (ms_off, ms_len) = match resolve_mapped_slice(
        b,
        ls,
        dv.dt_symtab,
        metas[ds_idx].sh_size,
        ElfViewCoreError::LoaderViewMismatch,
    ) {
        Ok(sp) => sp,
        Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
    };
    if ms_off > b.len() || ms_len > b.len() - ms_off {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    if !bytes_eq_slice(&b[ms_off..ms_off + ms_len], ds_data)
        || !bytes_eq_slice(&b[md_off..md_off + md_len], &b[dr_s..dr_e])
    {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let sv_meta = match di.dt_hash {
        Some(va) => match crate::tcb_parsers::elf_view_core::parse_sysv_hash_meta(b, ls, va) {
            Ok(m) => Some(m),
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        },
        None => None,
    };
    let gn_meta = match di.dt_gnu_hash {
        Some(va) => {
            match crate::tcb_parsers::elf_view_core::parse_gnu_hash_meta(b, ls, va, dv.dynsym_count)
            {
                Ok(m) => Some(m),
                Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
            }
        }
        None => None,
    };
    Ok(LoadedDynMetaCoreOut {
        dv,
        dyn_vaddr: dyn_w.dyn_vaddr(),
        dyn_memsz: dyn_w.dyn_memsz(),
        tags: di,
        md_off,
        md_len,
        sv_meta,
        gn_meta,
    })
}

/// Phase 2 of loaded ELF64 auditing: lookup symbol in `.dynsym`, check SysV/GNU hash lookups,
/// resolve executable span, and mint [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => out.dynsym_idx < metas@.len()
                && out.dynstr_idx < metas@.len()
                && out.target_sec_idx < metas@.len()
                && out.fn_off_u <= b@.len()
                && out.fn_len_u <= b@.len() - out.fn_off_u
                && spec_sbx_w_crossing(out.text_witness),
            Err(_) => true,
        }
))]
pub fn verify_loaded_dynsym_lookup_and_span_core(
    b: &[u8],
    ls: &[PtLoadEntry],
    metas: &[ElfSectionMeta],
    sec_names: &[&[u8]],
    symtab_shndx_map: &[usize],
    dm: &LoadedDynMetaCoreOut,
    fn_name: &[u8],
    max_bytes: usize,
    dynstr_ix: &[usize],
) -> Result<LoadedDynsymCoreOut, PccElfCoreCliError> {
    if metas.len() != sec_names.len()
        || metas.len() != symtab_shndx_map.len()
        || dm.dv.dynsym_idx >= metas.len()
        || dm.dv.dynstr_idx >= metas.len()
        || dm.md_off > b.len()
        || dm.md_len > b.len() - dm.md_off
        || dynstr_ix.len() != dm.md_len
    {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    if validate_pt_load_geometry(ls, b.len() as u64).is_err() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let ds_idx = dm.dv.dynsym_idx;
    let (ds_s, ds_e) = match section_meta_data_span(b.len(), metas[ds_idx]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let ds_data = &b[ds_s..ds_e];
    let md = &b[dm.md_off..dm.md_off + dm.md_len];
    let xdata = if symtab_shndx_map[ds_idx] < metas.len() {
        let (xs, xe) = match section_meta_data_span(b.len(), metas[symtab_shndx_map[ds_idx]]) {
            Ok(sp) => sp,
            Err(e) => return Err(e),
        };
        Some(&b[xs..xe])
    } else {
        None
    };
    let bm = elf_sym_budget_max(b.len());
    let (dsym_opt, bu) = match find_elf64_symbol_in_symtab(
        ds_data,
        metas[ds_idx].sh_entsize,
        md,
        dynstr_ix,
        xdata,
        fn_name,
        true,
        0,
        bm,
    ) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let (sym_idx, sec_idx, sym_f) = match dsym_opt {
        Some(v) => v,
        None => return Err(PccElfCoreCliError::DynsymMissing),
    };
    if let Err(e) = crate::tcb_parsers::elf_view_core::validate_target_fn_sym(&sym_f, true) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    let sv_span = if let Some(m) = dm.sv_meta {
        let exp_ch: u64 = 8u64 + (m.nbuckets as u64) * 4u64;
        let exp_len: u64 = 8u64 + ((m.nbuckets as u64) + (m.nchains as u64)) * 4u64;
        if m.nbuckets == 0u32
            || (m.chains_off as u64) != exp_ch
            || (m.table_len as u64) != exp_len
            || m.table_off > b.len()
            || m.table_len > b.len() - m.table_off
        {
            return Err(PccElfCoreCliError::LoaderViewMismatch);
        }
        if let Err(e) = crate::tcb_parsers::elf_view_core::verify_sysv_hash_lookup(
            &b[m.table_off..m.table_off + m.table_len],
            &m,
            ds_data,
            md,
            fn_name,
            sym_idx,
        ) {
            return Err(PccElfCoreCliError::ViewCore(e));
        }
        Some((m.vaddr, m.table_len as u64))
    } else {
        None
    };
    let gn_span = if let Some(m) = dm.gn_meta {
        let exp_bk: u64 = 16u64 + (m.bloom_size as u64) * 8u64;
        let exp_ch: u64 = exp_bk + (m.nbuckets as u64) * 4u64;
        let exp_hs_bytes = match (m.hash_syms as u64).checked_mul(4u64) {
            Some(v) => v,
            None => return Err(PccElfCoreCliError::LoaderViewMismatch),
        };
        let exp_len = match exp_ch.checked_add(exp_hs_bytes) {
            Some(v) => v,
            None => return Err(PccElfCoreCliError::LoaderViewMismatch),
        };
        if m.nbuckets == 0u32
            || m.bloom_size == 0u32
            || (m.bloom_size & (m.bloom_size - 1u32)) != 0u32
            || m.bloom_shift >= 32u32
            || (m.symoffset as u64) > dm.dv.dynsym_count
            || (m.hash_syms as u64) != dm.dv.dynsym_count - (m.symoffset as u64)
            || (m.buckets_off as u64) != exp_bk
            || (m.chains_off as u64) != exp_ch
            || (m.table_len as u64) != exp_len
            || m.table_off > b.len()
            || m.table_len > b.len() - m.table_off
        {
            return Err(PccElfCoreCliError::LoaderViewMismatch);
        }
        if let Err(e) = crate::tcb_parsers::elf_view_core::verify_gnu_hash_lookup(
            &b[m.table_off..m.table_off + m.table_len],
            &m,
            dm.dv.dynsym_count,
            ds_data,
            md,
            fn_name,
            sym_idx,
        ) {
            return Err(PccElfCoreCliError::ViewCore(e));
        }
        Some((m.vaddr, m.table_len as u64))
    } else {
        None
    };
    if sec_idx >= metas.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let (fe, fo, fo_u, len_u) =
        match crate::tcb_parsers::elf_view_core::resolve_verified_exec_symbol_span(
            b,
            ls,
            sym_f.st_value,
            sym_f.st_size,
        ) {
            Ok(v) => v,
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        };
    if fo_u > b.len() || len_u > b.len() - fo_u {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let text_witness = match verify_elf_extracted_text_and_mint(
        metas[sec_idx].sh_type,
        metas[sec_idx].sh_flags,
        sec_names[sec_idx],
        sym_f.st_size,
        max_bytes,
        &b[fo_u..fo_u + len_u],
    ) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    Ok(LoadedDynsymCoreOut {
        dynsym_idx: ds_idx,
        dynstr_idx: dm.dv.dynstr_idx,
        target_sec_idx: sec_idx,
        sym_budget_used: bu,
        fn_vaddr: sym_f.st_value,
        fn_end: fe,
        fn_size: sym_f.st_size,
        fn_file_off: fo,
        fn_off_u: fo_u,
        fn_len_u: len_u,
        dyn_vaddr: dm.dyn_vaddr,
        dyn_memsz: dm.dyn_memsz,
        tags: dm.tags,
        sv_span,
        gn_span,
        text_witness,
    })
}

/// Helper: push an optional half-open interval into `mt_buf` if `len > 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        cnt <= old(mt_buf)@.len(),
    ensures
        final(mt_buf)@.len() == old(mt_buf)@.len(),
        match res {
            Ok(n) => n <= final(mt_buf)@.len(),
            Err(_) => true,
        }
))]
pub fn push_checked_interval(
    mt_buf: &mut [HalfOpenInterval],
    cnt: usize,
    lo: u64,
    len: u64,
) -> Result<usize, PccElfCoreCliError> {
    match checked_half_open_interval(lo, len) {
        Ok(Some(iv)) => {
            if cnt >= mt_buf.len() {
                Err(PccElfCoreCliError::LoaderViewMismatch)
            } else {
                mt_buf[cnt] = iv;
                Ok(cnt + 1)
            }
        }
        Ok(None) => Ok(cnt),
        Err(e) => Err(e),
    }
}

/// Full `#![no_std]` Verus-verified loaded ELF64 exec-section parity, metadata interval union,
/// `PT_DYNAMIC` disjointness, and dynamic + section relocation audit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_loaded_metadata_and_relocs_core(
    b: &[u8],
    ls: &[PtLoadEntry],
    metas: &[ElfSectionMeta],
    hdr: [u64; 3],
    out: &LoadedDynsymCoreOut,
    wr_buf: &mut [HalfOpenInterval],
    mt_buf: &mut [HalfOpenInterval],
) -> Result<(), PccElfCoreCliError> {
    let e_phoff = hdr[0];
    let phdr_table_bytes = hdr[1];
    let dp_flags = hdr[2] as u32;
    if out.target_sec_idx >= metas.len()
        || out.dynsym_idx >= metas.len()
        || out.dynstr_idx >= metas.len()
        || out.fn_off_u > b.len()
        || out.fn_len_u > b.len() - out.fn_off_u
        || wr_buf.len() < ls.len()
    {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let (sec_s, sec_e) = match section_meta_data_span(b.len(), metas[out.target_sec_idx]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    if let Err(e) = verify_loaded_exec_section_parity(
        metas,
        out.target_sec_idx,
        out.fn_vaddr,
        out.fn_end,
        out.fn_size,
        out.fn_file_off,
        &b[sec_s..sec_e],
        &b[out.fn_off_u..out.fn_off_u + out.fn_len_u],
    ) {
        return Err(e);
    }
    let fi = HalfOpenInterval {
        lo: out.fn_vaddr,
        hi: out.fn_end,
    };
    let dsp = match verify_pt_dynamic_span_and_perms(
        out.dyn_vaddr,
        out.dyn_memsz,
        dp_flags,
        ls,
        b.len() as u64,
    ) {
        Ok(iv) => iv,
        Err(e) => return Err(e),
    };
    let wc = match collect_writable_pt_load_intervals(ls, wr_buf) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (eh_hi, pe) = match verify_elf_hdr_file_ranges(e_phoff, phdr_table_bytes) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut mc: usize = 0;
    if let (Some(a), Some(l)) = (out.tags.dt_rela, out.tags.dt_relasz) {
        mc = match push_checked_interval(mt_buf, mc, a, l) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    if let (Some(a), Some(l)) = (out.tags.dt_rel, out.tags.dt_relsz) {
        mc = match push_checked_interval(mt_buf, mc, a, l) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    if let Some(a) = out.tags.dt_symtab {
        mc = match push_checked_interval(mt_buf, mc, a, metas[out.dynsym_idx].sh_size) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    if let (Some(a), Some(l)) = (out.tags.dt_strtab, out.tags.dt_strsz) {
        mc = match push_checked_interval(mt_buf, mc, a, l) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    if let Some((a, l)) = out.sv_span {
        mc = match push_checked_interval(mt_buf, mc, a, l) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    if let Some((a, l)) = out.gn_span {
        mc = match push_checked_interval(mt_buf, mc, a, l) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= metas@.len(),
            mc <= mt_buf@.len(),
        decreases metas@.len() - i,
    ))]
    while i < metas.len() {
        let r = metas[i];
        if is_alloc_reloc_section(r.sh_type, r.sh_flags, r.sh_size) {
            mc = match push_checked_interval(mt_buf, mc, r.sh_addr, r.sh_size) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
        }
        i = i + 1;
    }
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pi <= ls@.len(),
            mc <= mt_buf@.len(),
        decreases ls@.len() - pi,
    ))]
    while pi < ls.len() {
        let p = &ls[pi];
        match crate::tcb_parsers::elf_view_core::verify_file_range_mapped_metadata_overlap(
            p, 0, eh_hi, false,
        ) {
            Ok(Some(ov)) => {
                if mc >= mt_buf.len() {
                    return Err(PccElfCoreCliError::LoaderViewMismatch);
                }
                mt_buf[mc] = ov;
                mc = mc + 1;
            }
            Ok(None) => {}
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        }
        match crate::tcb_parsers::elf_view_core::verify_file_range_mapped_metadata_overlap(
            p, e_phoff, pe, true,
        ) {
            Ok(Some(ov)) => {
                if mc >= mt_buf.len() {
                    return Err(PccElfCoreCliError::LoaderViewMismatch);
                }
                mt_buf[mc] = ov;
                mc = mc + 1;
            }
            Ok(None) => {}
            Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
        }
        pi = pi + 1;
    }
    if let Err(e) = crate::tcb_parsers::elf_view_core::verify_pt_dynamic_disjoint_from_metadata(
        dsp,
        fi,
        &mt_buf[0..mc],
    ) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    if mc >= mt_buf.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    mt_buf[mc] = dsp;
    mc = mc + 1;
    sort_intervals_by_lo_hi(wr_buf, wc);
    sort_intervals_by_lo_hi(mt_buf, mc);
    let merged = match merge_sorted_intervals_prefix(mt_buf, mc) {
        Ok(n) if n <= mc => n,
        _ => return Err(PccElfCoreCliError::LoaderViewMismatch),
    };
    let (ds_s, ds_e) = match section_meta_data_span(b.len(), metas[out.dynsym_idx]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let rb_lim = elf_reloc_budget_max(b.len());
    let mut rb_used = match scan_dynamic_reloc_pair(
        b,
        ls,
        &out.tags,
        &b[ds_s..ds_e],
        metas[out.dynsym_idx].sh_entsize,
        fi,
        &wr_buf[0..wc],
        &mt_buf[0..merged],
        0,
        rb_lim,
    ) {
        Ok(u) => u,
        Err(e) => return Err(e),
    };
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= metas@.len(),
            wc <= wr_buf@.len(),
            merged <= mt_buf@.len(),
        decreases metas@.len() - si,
    ))]
    while si < metas.len() {
        let r = metas[si];
        let (rs, re) = match section_meta_data_span(b.len(), r) {
            Ok(sp) => sp,
            Err(e) => return Err(e),
        };
        let link = r.sh_link as usize;
        let (sym_d, sym_ent) =
            if link < metas.len() && is_elf_symtab_section_type(metas[link].sh_type) {
                let (ss, se) = match section_meta_data_span(b.len(), metas[link]) {
                    Ok(sp) => sp,
                    Err(e) => return Err(e),
                };
                (Some(&b[ss..se]), metas[link].sh_entsize)
            } else {
                (None, 0u64)
            };
        rb_used = match verify_section_reloc_entry(
            r.sh_type,
            &b[rs..re],
            r.sh_entsize,
            sym_d,
            sym_ent,
            Some(fi),
            true,
            false,
            &wr_buf[0..wc],
            &mt_buf[0..merged],
            rb_used,
            rb_lim,
        ) {
            Ok(u) => u,
            Err(e) => return Err(e),
        };
        si = si + 1;
    }
    Ok(())
}

/// Full `#![no_std]` Verus-verified relocatable (`ET_REL`) ELF64 symbol bounds, relocation audit,
/// and text extraction witness minting.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => out.slice_start <= out.slice_end
                && out.slice_end <= b@.len()
                && spec_sbx_w_crossing(out.text_witness),
            Err(_) => true,
        }
))]
pub fn verify_rel_elf_symbol_core(
    b: &[u8],
    metas: &[ElfSectionMeta],
    sym_sec_idx: usize,
    sym: &Elf64SymFields,
    sec_name: &[u8],
    max_bytes: usize,
) -> Result<RelExtractOut, PccElfCoreCliError> {
    if sym_sec_idx >= metas.len() {
        return Err(PccElfCoreCliError::SymbolInvalidSection);
    }
    let sec = metas[sym_sec_idx];
    let (sec_s, sec_e) = match section_meta_data_span(b.len(), sec) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let (rs, re) = match checked_slice_bounds_u64(
        sec_e - sec_s,
        sym.st_value,
        sym.st_size,
        PccElfCoreCliError::SymbolOob,
    ) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let rb_lim = elf_reloc_budget_max(b.len());
    let mut rb_used: usize = 0;
    let fov_iv = HalfOpenInterval {
        lo: sym.st_value,
        hi: sym.st_value.saturating_add(sym.st_size),
    };
    let empty_ivs: [HalfOpenInterval; 0] = [];
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= metas@.len(),
        decreases metas@.len() - si,
    ))]
    while si < metas.len() {
        let r = metas[si];
        let (ds, de) = match section_meta_data_span(b.len(), r) {
            Ok(sp) => sp,
            Err(e) => return Err(e),
        };
        let link = r.sh_link as usize;
        let (sym_d, sym_ent) =
            if link < metas.len() && is_elf_symtab_section_type(metas[link].sh_type) {
                let (ss, se) = match section_meta_data_span(b.len(), metas[link]) {
                    Ok(sp) => sp,
                    Err(e) => return Err(e),
                };
                (Some(&b[ss..se]), metas[link].sh_entsize)
            } else {
                (None, 0u64)
            };
        let fov = if r.sh_info as usize == sym_sec_idx {
            Some(fov_iv)
        } else {
            None
        };
        rb_used = match verify_section_reloc_entry(
            r.sh_type,
            &b[ds..de],
            r.sh_entsize,
            sym_d,
            sym_ent,
            fov,
            false,
            true,
            &empty_ivs,
            &empty_ivs,
            rb_used,
            rb_lim,
        ) {
            Ok(u) => u,
            Err(e) => return Err(e),
        };
        si = si + 1;
    }
    let fo = match checked_add_u64_elf(sec.sh_offset, sym.st_value, PccElfCoreCliError::SymbolOob) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let abs_s = sec_s + rs;
    let abs_e = sec_s + re;
    let w = match verify_elf_extracted_text_and_mint(
        sec.sh_type,
        sec.sh_flags,
        sec_name,
        sym.st_size,
        max_bytes,
        &b[abs_s..abs_e],
    ) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    Ok(RelExtractOut {
        file_offset: fo,
        slice_start: abs_s,
        slice_end: abs_e,
        text_witness: w,
    })
}

/// Compact re-export module for `crates/noble-pcc/src/pcc_elf/elf_view.rs`.
pub mod elf_api {
    pub use super::{
        PCC_MAX_LINKED_TEXT_BYTES as MAX_PCC_LINKED_TEXT_BYTES,
        PCC_MAX_NOTE_BYTES as MAX_PCC_NOTE_BYTES, PCC_MAX_TEXT_BYTES as MAX_PCC_TEXT_BYTES,
        PCC_SHT_NOTE as SHT_NOTE,
    };
}

/// Compact internal helper aliases for `crates/noble-pcc/src/pcc_elf/elf_view.rs`.
pub mod elf_internal {
    pub use super::{
        audit_phdrs_and_extract_loads as audit_ph, check_symtab_shndx_insert as shndx_ins,
        index_elf_strtab_utf8 as idx_st_core, is_loaded_elf_type as is_loaded,
        strtab_lookup_span as st_span, validate_shdr_data_span as shdr_span,
        verify_fn_name_nonempty_trimmed as fn_ne,
        verify_loaded_dyn_and_parse_hashes_core as v_dyn_hash,
        verify_loaded_dynsym_lookup_and_span_core as v_dynsym,
        verify_loaded_metadata_and_relocs_core as v_meta_rel,
        verify_loaded_symtabs_and_ifuncs_core as v_symtabs, verify_rel_elf_full_core as v_rel_full,
        verify_single_pt_dynamic_count as one_dyn, ElfSectionMeta as Sm, PccElfCoreCliError as Pe,
        VerifiedSandboxOutputWitness as Sow,
    };
    pub use crate::{
        elf64_loader::{PtLoadEntry as Ld, ELF64_PHENTSIZE as PHENT, PT_DYNAMIC as PT_DYN},
        interval_math::HalfOpenInterval as Iv,
        tcb_parsers::{
            elf_view_core::{
                parse_elf64_phdr_entry as p_phdr, parse_elf64_shdr_entry as p_shdr,
                validate_gnu_hash_chains as v_gnu, validate_sysv_hash_acyclic as v_sysv,
                verify_elf64_shdr_table_bounds as v_shdr_tbl, ElfViewCoreError as Evce,
            },
            toolchain_loader_core::ZERO_PT_LOAD as Z_LD,
        },
    };
}

/// Compact re-export module for `crates/noble-pcc/src/release/option_b_sandbox.rs`.
pub mod optb_api {
    pub use super::{
        OPTB_BINDING_DEF_ABI_ID_STR as OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_ARTIFACT_STR as OPTB_BINDING_DEF_ARTIFACT,
        OPTB_BINDING_DEF_CANDIDATE_SSA_STR as OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_CONTRACT_ID_STR as OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_SPEC_ID_STR as OPTB_BINDING_DEF_SPEC_ID,
        OPTB_MAX_NDJSON_LINE_BYTES as MAX_OPTB_NDJSON_LINE_BYTES,
        OPTB_PREFLIGHT_DOMAIN as OPTB_PREFLIGHT_DIGEST_DOMAIN,
    };
}

/// Compact internal helper aliases for `crates/noble-pcc/src/pcc_elf/toolchain.rs`.
pub mod tc_api {
    pub use super::{
        should_use_explicit_tool_path as use_exp_path, tool_kind_index_checked as tool_idx,
        use_pinned_sha256_shortcut as use_sha_short,
        verify_independent_kernel_tools_pin_bundle as v_kern_bnd,
        verify_lean_toolchain_pin_bundle as v_lean_bnd, verify_sib_so_candidate_policy as sib_lim,
        verify_toolchain_binary_pin as v_pin, ToolchainCliCoreError as Tpe,
        VerifiedToolchainPinWitness as Tpw, PCC_SANDBOX_DIR_MAX_ATTEMPTS as MAX_DIR_ATT,
    };
    pub use crate::tcb_parsers::toolchain_loader_core::{
        anchor_path_mode as anc_mode, check_canon_anchor as chk_can, check_reloc_chain as chk_rel,
        fs_node_meta as fs_meta, lean_post_plan as l_post, lean_pre_plan as l_pre,
        norm_hex64 as nhex64, proc_status_euid as proc_uid, ToolchainLoaderError as Tle,
        ToolchainToolKind as Ttk, E_PCC_LEAN_UNANCHORED_PATH as E_UA,
        E_PCC_LEAN_UNAVAILABLE as E_UN, E_PCC_TEMP_IO as E_TMP,
        SCRUBBED_LEAN_ENV_DEFAULTS as SCRUB_ENV,
    };
}

/// Verify all `SHT_SYMTAB` entries agree with the dynamic target symbol and scan all symbol
/// tables for forbidden `STT_GNU_IFUNC`s in pure `#![no_std]` Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_loaded_symtabs_and_ifuncs_core(
    b: &[u8],
    metas: &[ElfSectionMeta],
    symtab_shndx_map: &[usize],
    dm: &LoadedDynMetaCoreOut,
    dynstr_ix: &[usize],
    fn_name: &[u8],
    out: &LoadedDynsymCoreOut,
    strtab_ix_scratch: &mut [usize],
    seen_strtabs: &mut [UsizePair],
) -> Result<(), PccElfCoreCliError> {
    let dynstr_idx = dm.dv.dynstr_idx;
    let md_off = dm.md_off;
    let md_len = dm.md_len;
    if metas.len() != symtab_shndx_map.len()
        || dynstr_idx >= metas.len()
        || md_off > b.len()
        || md_len > b.len() - md_off
        || dynstr_ix.len() != md_len
        || seen_strtabs.len() < metas.len()
    {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let bm = elf_sym_budget_max(b.len());
    let mut bu = out.sym_budget_used;
    let st_max = b.len();
    let mut st_used: usize = 0;
    let mut seen_cnt: usize = 0;
    let dr_m = metas[dynstr_idx];
    let (dr_s, dr_e) = match section_meta_data_span(b.len(), dr_m) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let dr_key: UsizePair = if dr_e == dr_s {
        (0, 0)
    } else {
        (dr_s, dr_e - dr_s)
    };
    st_used = match charge_elf_budget(
        st_used,
        dynstr_ix.len(),
        st_max,
        PccElfCoreCliError::StrtabBudgetExceeded,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if seen_cnt < seen_strtabs.len() {
        seen_strtabs[seen_cnt] = dr_key;
        seen_cnt = seen_cnt + 1;
    }
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= metas@.len(),
            metas@.len() == symtab_shndx_map@.len(),
            md_off <= b@.len(),
            md_len <= b@.len() - md_off,
            dynstr_ix@.len() == md_len,
            seen_cnt <= seen_strtabs@.len(),
            strtab_ix_scratch@.len() == old(strtab_ix_scratch)@.len(),
        decreases metas@.len() - si,
    ))]
    while si < metas.len() {
        let s = metas[si];
        if s.sh_type == SHT_SYMTAB {
            let link = s.sh_link as usize;
            if link >= metas.len() || metas[link].sh_type != SHT_STRTAB {
                return Err(PccElfCoreCliError::StrtabMissing);
            }
            let st_m = metas[link];
            let (st_s, st_e) = match section_meta_data_span(b.len(), st_m) {
                Ok(sp) => sp,
                Err(e) => return Err(e),
            };
            let st_len = st_e - st_s;
            let sp_key: UsizePair = if st_len == 0 { (0, 0) } else { (st_s, st_len) };
            let (s_data_s, s_data_e) = match section_meta_data_span(b.len(), s) {
                Ok(sp) => sp,
                Err(e) => return Err(e),
            };
            let xdata = if symtab_shndx_map[si] < metas.len() {
                let (xs, xe) = match section_meta_data_span(b.len(), metas[symtab_shndx_map[si]]) {
                    Ok(sp) => sp,
                    Err(e) => return Err(e),
                };
                Some(&b[xs..xe])
            } else {
                None
            };
            let found_opt = if sp_key.0 == dr_key.0 && sp_key.1 == dr_key.1 {
                let (fo, nb) = match find_elf64_symbol_in_symtab(
                    &b[s_data_s..s_data_e],
                    s.sh_entsize,
                    &b[md_off..md_off + md_len],
                    dynstr_ix,
                    xdata,
                    fn_name,
                    false,
                    bu,
                    bm,
                ) {
                    Ok(r) => r,
                    Err(e) => return Err(e),
                };
                bu = nb;
                fo
            } else {
                let mut already = false;
                let mut k: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= seen_cnt,
                        seen_cnt <= seen_strtabs@.len(),
                    decreases seen_cnt - k,
                ))]
                while k < seen_cnt {
                    if seen_strtabs[k].0 == sp_key.0 && seen_strtabs[k].1 == sp_key.1 {
                        already = true;
                        break;
                    }
                    k = k + 1;
                }
                if !already {
                    st_used = match charge_elf_budget(
                        st_used,
                        st_len,
                        st_max,
                        PccElfCoreCliError::StrtabBudgetExceeded,
                    ) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if seen_cnt < seen_strtabs.len() {
                        seen_strtabs[seen_cnt] = sp_key;
                        seen_cnt = seen_cnt + 1;
                    }
                }
                if st_len > strtab_ix_scratch.len() || st_len >= usize::MAX {
                    return Err(PccElfCoreCliError::StrtabBudgetExceeded);
                }
                index_elf_strtab_utf8_prefix(&b[st_s..st_e], strtab_ix_scratch);
                let (fo, nb) = match find_elf64_symbol_in_symtab(
                    &b[s_data_s..s_data_e],
                    s.sh_entsize,
                    &b[st_s..st_e],
                    &strtab_ix_scratch[0..st_len],
                    xdata,
                    fn_name,
                    false,
                    bu,
                    bm,
                ) {
                    Ok(r) => r,
                    Err(e) => return Err(e),
                };
                bu = nb;
                fo
            };
            if let Some((_, x_sec, x_sym)) = found_opt {
                if let Err(e) =
                    crate::tcb_parsers::elf_view_core::validate_target_fn_sym(&x_sym, true)
                {
                    return Err(PccElfCoreCliError::ViewCore(e));
                }
                if let Err(e) = verify_loaded_symtab_match(
                    x_sym.st_value,
                    x_sym.st_size,
                    x_sec,
                    out.fn_vaddr,
                    out.fn_size,
                    out.target_sec_idx,
                ) {
                    return Err(e);
                }
            }
        }
        si = si + 1;
    }
    let mut ii: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ii <= metas@.len(),
        decreases metas@.len() - ii,
    ))]
    while ii < metas.len() {
        let m = metas[ii];
        if should_scan_section_for_ifunc(m.index, out.dynsym_idx, m.sh_type, false) {
            let (ds, de) = match section_meta_data_span(b.len(), m) {
                Ok(sp) => sp,
                Err(e) => return Err(e),
            };
            let c = match validate_symtab_count(m.sh_entsize, de - ds) {
                Ok(v) => v,
                Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
            };
            bu = match charge_elf_budget(bu, c, bm, PccElfCoreCliError::SymtabBudgetExceeded) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Err(e) =
                crate::tcb_parsers::elf_view_core::scan_symtab_no_ifunc(&b[ds..de], m.sh_entsize)
            {
                return Err(PccElfCoreCliError::ViewCore(e));
            }
        }
        ii = ii + 1;
    }
    Ok(())
}

/// Prefix variant of [`index_elf_strtab_utf8`] writing into `out_nul_end[0..raw.len()]` without
/// requiring exact slice equality (supports caller-reused scratch buffers).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out_nul_end)@.len() >= raw@.len(),
        raw@.len() < usize::MAX,
    ensures
        final(out_nul_end)@.len() == old(out_nul_end)@.len(),
        forall|k: int| 0 <= k < raw@.len() ==> {
            let v = #[trigger] final(out_nul_end)@[k];
            v == 0 || (k < v && v <= raw@.len() && raw@[v - 1] == 0u8)
        },
))]
pub fn index_elf_strtab_utf8_prefix(raw: &[u8], out_nul_end: &mut [usize]) {
    let n = raw.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            out_nul_end@.len() == old(out_nul_end)@.len(),
            out_nul_end@.len() >= n,
            i <= n,
            forall|k: int| 0 <= k < i as int ==> out_nul_end@[k] == 0,
        decreases n - i,
    ))]
    while i < n {
        out_nul_end[i] = 0;
        i = i + 1;
    }
    let mut s: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            n < usize::MAX,
            out_nul_end@.len() == old(out_nul_end)@.len(),
            out_nul_end@.len() >= n,
            s <= n,
            forall|k: int| 0 <= k < n as int ==> {
                let v = #[trigger] out_nul_end@[k];
                v == 0 || (k < v && v <= n && raw@[v - 1] == 0u8)
            },
        decreases n - s,
    ))]
    while s < n {
        let mut z: usize = s;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s <= z && z <= n,
                n == raw@.len(),
            decreases n - z,
        ))]
        while z < n && raw[z] != 0u8 {
            z = z + 1;
        }
        if z >= n {
            break;
        }
        let mut c: usize = s;
        let mut pos: usize = s;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s <= c && c <= pos && pos <= z && z < n,
                n == raw@.len(),
            decreases z - pos,
        ))]
        while pos < z {
            let (ok_ch, step) = utf8_step_in_slice(raw, pos, z);
            pos = pos + step;
            if !ok_ch {
                c = pos;
            }
        }
        let mut o: usize = c;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= o && o <= z + 1 && z < n,
                n == raw@.len(),
                n < usize::MAX,
                out_nul_end@.len() == old(out_nul_end)@.len(),
                out_nul_end@.len() >= n,
                raw@[z as int] == 0u8,
                forall|k: int| 0 <= k < n as int ==> {
                    let v = #[trigger] out_nul_end@[k];
                    v == 0 || (k < v && v <= n && raw@[v - 1] == 0u8)
                },
            decreases (z + 1) - o,
        ))]
        while o <= z {
            if o == z || !is_utf8_continuation_byte(raw[o]) {
                out_nul_end[o] = z + 1;
            }
            o = o + 1;
        }
        s = z + 1;
    }
}

/// Complete `#![no_std]` Verus-verified `ET_REL` symbol extraction: finds `SHT_SYMTAB`, indexes
/// its `SHT_STRTAB`, resolves `fn_name`, scans all symbol tables for IFUNCs, audits all
/// relocation sections (rejecting `SHT_RELR`), and mints [`VerifiedSandboxOutputWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((sec_idx, vaddr, out)) => sec_idx < metas@.len()
                && out.slice_start <= out.slice_end
                && out.slice_end <= b@.len()
                && spec_sbx_w_crossing(out.text_witness),
            Err(_) => true,
        }
))]
pub fn verify_rel_elf_full_core(
    b: &[u8],
    metas: &[ElfSectionMeta],
    sec_names: &[&[u8]],
    symtab_shndx_map: &[usize],
    fn_name: &[u8],
    max_bytes: usize,
    strtab_ix_scratch: &mut [usize],
) -> Result<RelFullOut, PccElfCoreCliError> {
    if metas.len() != sec_names.len() || metas.len() != symtab_shndx_map.len() {
        return Err(PccElfCoreCliError::LoaderViewMismatch);
    }
    let mut st_idx_opt: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= metas@.len(),
            match st_idx_opt { Some(idx) => idx < metas@.len(), None => true },
        decreases metas@.len() - i,
    ))]
    while i < metas.len() {
        if metas[i].sh_type == SHT_SYMTAB {
            st_idx_opt = Some(i);
            break;
        }
        i = i + 1;
    }
    let st_idx = match st_idx_opt {
        Some(idx) => idx,
        None => return Err(PccElfCoreCliError::SymtabMissing),
    };
    let st = metas[st_idx];
    let link = st.sh_link as usize;
    if link >= metas.len() || metas[link].sh_type != SHT_STRTAB {
        return Err(PccElfCoreCliError::StrtabMissing);
    }
    let (str_s, str_e) = match section_meta_data_span(b.len(), metas[link]) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let str_len = str_e - str_s;
    if str_len > strtab_ix_scratch.len() || str_len >= usize::MAX {
        return Err(PccElfCoreCliError::StrtabBudgetExceeded);
    }
    index_elf_strtab_utf8_prefix(&b[str_s..str_e], strtab_ix_scratch);
    let (sym_s, sym_e) = match section_meta_data_span(b.len(), st) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let xdata = if symtab_shndx_map[st_idx] < metas.len() {
        let (xs, xe) = match section_meta_data_span(b.len(), metas[symtab_shndx_map[st_idx]]) {
            Ok(sp) => sp,
            Err(e) => return Err(e),
        };
        Some(&b[xs..xe])
    } else {
        None
    };
    let bm = elf_sym_budget_max(b.len());
    let (sym_opt, mut bu) = match find_elf64_symbol_in_symtab(
        &b[sym_s..sym_e],
        st.sh_entsize,
        &b[str_s..str_e],
        &strtab_ix_scratch[0..str_len],
        xdata,
        fn_name,
        false,
        0,
        bm,
    ) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let (_, sym_sec_idx, sym_f) = match sym_opt {
        Some(v) => v,
        None => return Err(PccElfCoreCliError::SymbolMissing),
    };
    if let Err(e) = crate::tcb_parsers::elf_view_core::validate_target_fn_sym(&sym_f, false) {
        return Err(PccElfCoreCliError::ViewCore(e));
    }
    let mut ii: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ii <= metas@.len(),
        decreases metas@.len() - ii,
    ))]
    while ii < metas.len() {
        let m = metas[ii];
        if should_scan_section_for_ifunc(m.index, st.index, m.sh_type, true) {
            let (ds, de) = match section_meta_data_span(b.len(), m) {
                Ok(sp) => sp,
                Err(e) => return Err(e),
            };
            let c = match validate_symtab_count(m.sh_entsize, de - ds) {
                Ok(v) => v,
                Err(e) => return Err(PccElfCoreCliError::ViewCore(e)),
            };
            bu = match charge_elf_budget(bu, c, bm, PccElfCoreCliError::SymtabBudgetExceeded) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Err(e) =
                crate::tcb_parsers::elf_view_core::scan_symtab_no_ifunc(&b[ds..de], m.sh_entsize)
            {
                return Err(PccElfCoreCliError::ViewCore(e));
            }
        }
        ii = ii + 1;
    }
    if sym_sec_idx >= metas.len() {
        return Err(PccElfCoreCliError::SymbolInvalidSection);
    }
    let out = match verify_rel_elf_symbol_core(
        b,
        metas,
        sym_sec_idx,
        &sym_f,
        sec_names[sym_sec_idx],
        max_bytes,
    ) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    Ok((sym_sec_idx, sym_f.st_value, out))
}

/// Single-line type alias for [`verify_rel_elf_full_core`] return value.
pub type RelFullOut = (usize, u64, RelExtractOut);

/// Legacy archived subcommand JSON boolean key tables indexed by [`cli_legacy_bool_keys_tag`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLI_LEGACY_BOOL_KEYS_0: [&'static str; 1] = ["certified"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLI_LEGACY_BOOL_KEYS_1: [&'static str; 2] = ["passed", "admitted"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLI_LEGACY_BOOL_KEYS_2: [&'static str; 1] = [PCC_CLI_STATUS_VERIFIED];
pub const CLI_LEGACY_BOOL_KEYS: [&[&str]; 3] = [
    &CLI_LEGACY_BOOL_KEYS_0,
    &CLI_LEGACY_BOOL_KEYS_1,
    &CLI_LEGACY_BOOL_KEYS_2,
];

/// Option B compiled-in base closure identifiers and BLAKE3 domain tag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_NBD_CLOSURE_ID: &'static str = "compiled-in-noble-base-defs/v1";
/// Option B compiled-in `StoreWorld` base closure identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SW_CLOSURE_ID: &'static str = "compiled-in-store-world/v2";
/// Option B base closure BLAKE3 domain tag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BASE_CLOSURE_DOMAIN: &'static str = "noble-pcc-optb-base-closure/v2";
/// Option B `con-ron` verified single-job CLI flags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_CON_RON_VERIFIED_ARGS: [&'static str; 2] = ["--verified", "--jobs=1"];
/// Option B `bwrap` `/proc` + `/dev` + `--size` prefix arguments.
pub const OPTB_BWRAP_PROC_DEV_ARGS: [&str; 5] = ["--proc", "/proc", "--dev", "/dev", "--size"];
/// Option B `bwrap` `/tmp` + workdir + base env arguments.
pub const OPTB_BWRAP_TMP_ENV_ARGS: [&str; 12] = [
    "--tmpfs",
    "/tmp",
    "--chdir",
    "/work",
    "--setenv",
    "HOME",
    "/tmp",
    "--setenv",
    "TMPDIR",
    "/tmp",
    "--setenv",
    "LEAN_PATH",
];

/// Verify Option B sandbox resource limits from a packed 4-element `caps` array
/// `[as_bytes, nproc, work_fsize, out_tmpfs]` in `#![no_std]` Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_sandbox_resource_limits_packed(
    cpu_seconds_cap: u64,
    caps: [u64; 4],
    wall_timeout_ms: u64,
    max_export_bytes: usize,
) -> Result<(), SandboxOutputCoreError> {
    match crate::option_b_sandbox_policy_core::verify_sandbox_resource_limits(
        cpu_seconds_cap,
        caps[0],
        caps[1],
        caps[2],
        caps[3],
        wall_timeout_ms,
        max_export_bytes,
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(SandboxOutputCoreError::InvalidPolicy),
    }
}

/// Compact internal constants, types & function aliases for `cli.rs`.
pub mod cli_api {
    pub use super::{
        classify_pcc_cli_subcommand as cls_sub, cli_all_expected_pins_supplied as all_pins,
        cli_has_flag_bytes as has_fl, cli_legacy_bool_keys_tag as leg_tag,
        find_single_cli_flag_value_idx as f_val, parse_cli_u64_decimal as p_u64,
        verify_boundary_audit_cli_args as v_ba, verify_check_claim_registry_cli_args as v_reg,
        verify_lms_envelope_cli_args as v_lms, verify_pcc_cli_flag_allowlist as v_allow,
        verify_static_pvh_entry_cli_args as v_pvh, PccCliCoreError as Ce, PccCliSubcommand as Sub,
        VerifiedPccCliPolicyWitness as Cw, CLI_LEGACY_BOOL_KEYS as LEG_BK,
        CLI_LMS_APPROVAL_PIN_NAMES as AP_PINS, CLI_LMS_RECEIPT_PIN_NAMES as RC_PINS,
        E_PCC_CLI_LMS_BAD_HEX as E_BH, E_PCC_CLI_LMS_IO as E_LIO, E_PCC_CLI_LMS_JSON_PARSE as E_JP,
        E_PCC_CLI_USAGE as E_U, F_PCC_EXPECTED_ARTIFACT_BLAKE3 as F_ART,
        F_PCC_EXPECTED_CLAIM_ID as F_CLM, PCC_CLI_LMS_ALL_FLAGS as LMS_FL,
        PCC_CLI_STATUS_VERIFIED as V_OK,
    };
}

/// Compact internal constants, types & function aliases for `option_b_sandbox.rs`.
pub mod optb_codes {
    pub use super::{
        clamp_con_ron_backstop_timeout_ms as clamp_cr, classify_preflight_label_format as pre_fmt,
        compute_utf8_line_and_col as line_col, expected_protected_ns_count as exp_prot_n,
        is_eq_app_arity as is_eq_ar, is_multicall_binary_name as is_mc,
        is_sw_companion_eq_match as is_sw_eq, map_optb_nostd_error_code as map_err,
        parse_next_pin_table_entry as next_pin, verify_behavioral_spec_decl_policy as v_bspec,
        verify_binding_def_hex_match as v_bhex, verify_companion_and_shape as v_comp_and,
        verify_con_ron_backstop_output as v_cr_out, verify_dag_axiom_pin_core as v_ax_pin,
        verify_dag_base_decl_pin_core as v_base_pin,
        verify_dag_nonbase_prelude_isolation_core as v_prel_iso,
        verify_dag_protected_ns_core as v_prot_ns, verify_ndjson_line_bounds as v_line,
        verify_ndjson_nonempty as v_nonempty, verify_optb_decl_monomorphic as v_mono,
        verify_optb_nonbase_bound as v_nb, verify_optb_spec_connected as v_conn,
        verify_option_b_triple_kernel_outputs as v_tk_out,
        verify_preflight_source_and_digest as v_pre,
        verify_sandbox_crossing_file_output as v_cross,
        verify_sandbox_resource_limits_packed as v_res_lim,
        verify_sandbox_stage_exit_and_output as v_exit, verify_sandbox_stage_plan as v_plan,
        verify_sealed_export_stream_and_meta as v_seal, SandboxOutputCoreError as Soe,
        VerifiedSandboxOutputWitness as Sow, E_CON_RON_BACKSTOP_REJECTED as E_CRB,
        E_OPTB_BINDING_MISMATCH as E_BIND, E_OPTB_CON_RON_FAILED as E_CRF,
        E_OPTB_EXPORT_INVALID as E_EXP, E_OPTB_EXPORT_QUOTA_EXCEEDED as E_QUOTA,
        E_OPTB_FORBIDDEN_AXIOM as E_FAX, E_OPTB_FORBIDDEN_CROSSING_ARTIFACT as E_CROSS,
        E_OPTB_INVALID_IDENTIFIER as E_IID, E_OPTB_INVALID_POLICY as E_POL,
        E_OPTB_MISSING_ARTIFACT_BYTE_DEF as E_MAD, E_OPTB_NANODA_FAILED as E_NF,
        E_OPTB_POLYMORPHIC_THEOREM as E_PTHM, E_OPTB_PROPOSITION_MISMATCH as E_PROP,
        E_OPTB_REPLAY_IO as E_RIO, E_OPTB_SANDBOX_ESCAPE_OR_FAILED as E_ESC,
        E_OPTB_SANDBOX_RESOURCE_LIMIT as E_RLIM, E_OPTB_SANDBOX_SETUP_FAILED as E_SET,
        E_OPTB_SEALED_EXPORT_TAMPERED as E_SEAL, E_OPTB_SECCOMP_UNSUPPORTED as E_SECCOMP,
        E_OPTB_THEOREM_MISSING as E_THM, E_OPTB_UNPINNED_BASE_DECL as E_UNPIN,
        E_WITNESS_UNPINNED_KERNEL as E_WUK, OPTB_BASE_CLOSURE_DOMAIN as BC_DOM,
        OPTB_BINDING_DEF_NAMES as BIND_DEFS, OPTB_BWRAP_PROC_DEV_ARGS as BW_PD,
        OPTB_BWRAP_TMP_ENV_ARGS as BW_TE, OPTB_CON_RON_VERIFIED_ARGS as CR_ARGS,
        OPTB_DEFAULT_CAPS as DEF_CAPS, OPTB_DEFAULT_CPU_SECONDS_CAP as DEF_CPU,
        OPTB_DEFAULT_DIAG_BYTES as DEF_DIAG, OPTB_DEFAULT_MAX_EXPORT_BYTES as DEF_EXP,
        OPTB_DEFAULT_WALL_TIMEOUT_MS as DEF_WALL, OPTB_MAX_SPINE_DEPTH as SPINE_MAX,
        OPTB_MULTICALL_MAX_HOPS as MC_HOPS, OPTB_NBD_CLOSURE_ID as NBD_ID,
        OPTB_PARANOID_CLI_ARGS as PAR_ARGS, OPTB_PIN_KEY_BUF_LEN as PK_LEN,
        OPTB_PRELUDE_ROOT_NAMESPACES as PREL_NS, OPTB_PROTECTED_NS_PREFIXES as PROT_NS,
        OPTB_SW_BIN_DIR as SW_BIN, OPTB_SW_CLOSURE_ID as SW_ID, OPTB_SW_EVAL_PROG as SW_EV,
        OPTB_SW_INCLUSIVE_STEP_BOUND as SW_INC, OPTB_SW_LINKED_CALLEE as SW_LC,
        OPTB_SW_LINK_ENTRY as SW_LE, OPTB_SW_STEP_BOUND as SW_SB,
    };
    pub use crate::{
        optb_stmt_core::validate_artifact_byte_binding,
        option_b_base_stage_core::{BASE_STAGE_DIR_MODE as DM, BASE_STAGE_FILE_MODE as FM},
        tcb_parsers::{
            export_dag_parse_core::decode_hex32_nostd as dec_hex32,
            option_b_custody_core::{CON_RON_JOBS_MAX as CR_MAX, CON_RON_JOBS_MIN as CR_MIN},
            option_b_dag_core::NOSTD_PINNED_PERMITTED_AXIOM_PINS as NOSTD_AX_PINS,
            sandbox_preflight_core::{
                compute_safe_con_ron_jobs_from_limits as safe_jobs,
                preflight_reject_label_idx as pre_idx, verify_byte_list_binding as v_blist,
                verify_option_b_identifier as v_id, verify_sandbox_con_ron_jobs as v_jobs,
                verify_sandbox_sealed_file_metadata as v_smeta, OPTB_BWRAP_BASE_ARGS as BW_BASE,
                OPTB_CORE_PRELUDE_TABLE as CORE_PR, OPTB_NBD_ALLOW_TABLE as NBD_ALW,
                OPTB_NBD_REQ_TABLE as NBD_REQ, OPTB_PREFLIGHT_LABELS as PRE_LBL,
                OPTB_STAGE2_SH_SCRIPT as S2_SH, OPTB_SW_ALLOW_TABLE as SW_ALW,
                OPTB_SW_REQ_TABLE as SW_REQ,
            },
            seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes as seccomp_bpf,
        },
    };
}

/// Verify a DAG axiom name & Merkle pin against compiled-in base closure pins.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_dag_axiom_pin_core(
    ax_name: &[u8],
    has_exp: bool,
    act: &[u8; 32],
    exp: &[u8; 32],
) -> Result<(), SandboxOutputCoreError> {
    match validate_permitted_axiom_and_pin(ax_name, has_exp, act, exp) {
        Ok(_) => Ok(()),
        Err(OptBStmtCoreError::ForbiddenAxiom) => Err(SandboxOutputCoreError::ForbiddenAxiom),
        Err(_) => Err(SandboxOutputCoreError::UnpinnedBaseDecl),
    }
}

/// Verify a DAG required or allowed base declaration Merkle digest pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_dag_base_decl_pin_core(
    is_req: bool,
    present: bool,
    act: &[u8; 32],
    exp: &[u8; 32],
) -> Result<(), SandboxOutputCoreError> {
    match validate_pinned_base_decl_digest(is_req, present, act, exp) {
        Ok(_) => Ok(()),
        Err(_) => Err(SandboxOutputCoreError::UnpinnedBaseDecl),
    }
}

/// Verify protected namespace membership and isolation for a DAG declaration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_dag_protected_ns_core(
    in_prot: bool,
    is_auth: bool,
) -> Result<(), SandboxOutputCoreError> {
    if validate_protected_namespace_membership(in_prot, is_auth).is_err() {
        return Err(SandboxOutputCoreError::UnpinnedBaseDecl);
    }
    if verify_protected_namespace_isolation(in_prot, is_auth, false, true).is_err() {
        return Err(SandboxOutputCoreError::UnpinnedBaseDecl);
    }
    Ok(())
}

/// Verify an Option B non-base dependency is not smuggling a shadowed prelude declaration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_dag_nonbase_prelude_isolation_core(
    in_prelude: bool,
) -> Result<(), SandboxOutputCoreError> {
    match verify_protected_namespace_isolation(false, false, in_prelude, true) {
        Ok(()) => Ok(()),
        Err(_) => Err(SandboxOutputCoreError::UnpinnedBaseDecl),
    }
}
