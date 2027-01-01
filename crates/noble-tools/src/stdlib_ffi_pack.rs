#![forbid(unsafe_code)]
//! Drop-In Verified Stdlib FFI Library Pack (`stdlib_ffi_pack`).
//!
//! Packages Noble's real native x86-64 verified leaf kernels and self-hosted `.nssa` stdlib
//! kernels emitted/compiled by `noble-lower` into a caller-specified output directory:
//! - `kernels/<name>.bin` — raw machine-code bytes with exact BLAKE3 digests
//! - `libnoble_verified.so` — ELF64 shared library embedding exact machine-code bytes under
//!   clean C ABI symbols, built via probed `NOBLE_CLANG`/`CC`/`clang`/`cc`/`gcc`
//! - `noble_verified.h` — C11 header
//! - `noble_verified.rs` — Rust `extern "C"` bindings
//! - `noble_verified.py` — Python `ctypes` bindings
//! - `noble_verified.mjs` — Bun/JS `bun:ffi` bindings
//! - `manifest.json` — deterministic `noble-stdlib-ffi-pack/v1` manifest binding 4-layer
//!   identities (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`), `so_blake3`,
//!   binding digests, honest verification tiers, and a domain-separated manifest self-digest
//!
//! `noble-tools` is strictly out of the TCB: packaging NEVER admits execution or claims
//! independent kernel verification (`independent_kernel_verified: false`, `admitted: false`).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::{self, Write as _};
use std::fs::{self, OpenOptions};
use std::io::{Read, Write as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_lower::adler32_avx512::emit_adler32_avx512_text;
use noble_lower::blake3_superopt_x86::{
    emit_blake3_superopt_x86_text, BLAKE3_SUPEROPT_PEAK_STACK_BYTES,
};
use noble_lower::levenshtein_superopt::{
    emit_levenshtein_superopt_text, LEVENSHTEIN_SUPEROPT_ISA_REQUIRED,
    LEVENSHTEIN_SUPEROPT_STATIC_STACK_BYTES,
};
use noble_lower::literal_find_avx512::{
    emit_literal_find_avx512_text, LITERAL_FIND_AVX512_ISA_REQUIRED,
    LITERAL_FIND_AVX512_STACK_BOUND_BYTES,
};
use noble_lower::multi_target_npkg::{lower_nssa_to_multi_target_npkg_v3, MultiTargetSliceKind};
use noble_lower::nssa_call_ir::CalleeRegistry;
use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::store_world_emit::parse_store_world_ssa as parse_lower_store_world_ssa;
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pcc_elf::{
    PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LIBINIT_SHARED_435_BLAKE3,
    PINNED_LIBLEANSHARED_435_BLAKE3,
};
use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le, PtLoadEntry,
    ELF64_PHENTSIZE, PF_R, PF_X, PT_DYNAMIC,
};
use noble_pcc_elf_core::tcb_parsers::elf_view_core::{
    parse_elf64_phdr_entry, parse_elf64_sym, ELF64_SYM_SIZE,
};
#[cfg(unix)]
use noble_store_core::fs_slot::o_nofollow_flag;
use noble_store_core::fs_slot::{reject_symlink_in_path, verify_existing_dir_no_symlinks};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits,
    BYTEARRAY_REF_MAX_CIC_STEPS,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit_integrity_only, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3StructuralView, ProofSemanticsClass,
};
use noble_verify_core::option_b_dag::{
    decode_hex32_strict, ByteListLayout, OptionBNoStdExprAst, OptionBNoStdLevelAst,
};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::recipe::compute_alpha_canonical_ssa_blake3;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::native_refine_cli::{
    verify_canonical_isa_base_source_pin, CanonicalIsaBasePinReport, EXT6_KERNEL_LIMITS,
    PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3, PINNED_EXT6_BUF_CERT_MEANING_BLAKE3,
    PINNED_EXT6_MEANING_BLAKE3,
};
use crate::valence_bridge::hash_length_prefixed;
use crate::wasm_playground::{
    build_app_const_stmt_ast, bytearray_ref_kernel_limits, cached_bytearray_ref_base_env,
    encode_bytearray_ref_nld1, stmt_ast_to_policy_json,
};

/// Frozen manifest schema identifier for the drop-in stdlib FFI pack.
pub const FFI_PACK_SCHEMA_V1: &str = "noble-stdlib-ffi-pack/v1";

/// Frozen manifest schema identifier for keyless BLAKE3-pinned multi-ISA `.npkg` v3 FFI packs.
pub const DROPIN_KEYLESS_FFI_SCHEMA_V1: &str = "noble-dropin-ffi-pack/v1";

/// Domain separator for deterministic manifest self-digesting.
const MANIFEST_DIGEST_DOMAIN: &[u8] = b"noble-stdlib-ffi-pack-manifest/v1\0";

/// Domain separator for deterministic drop-in keyless multi-ISA FFI manifest self-digesting.
const DROPIN_MANIFEST_DIGEST_DOMAIN: &[u8] = b"noble-dropin-ffi-pack-manifest/v1\0";

static STAGE0_TMP_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Producer trust role recorded in every generated manifest.
pub const FFI_PACK_PRODUCER_TRUST_ROLE: &str = "untrusted_noble_tools_ffi_pack";

/// Shared library output filename.
pub const FFI_PACK_SO_FILENAME: &str = "libnoble_verified.so";

/// Generated C11 header filename.
pub const FFI_PACK_HEADER_FILENAME: &str = "noble_verified.h";

/// Generated Rust FFI bindings filename.
pub const FFI_PACK_RUST_FILENAME: &str = "noble_verified.rs";

/// Generated Python `ctypes` bindings filename.
pub const FFI_PACK_PYTHON_FILENAME: &str = "noble_verified.py";

/// Generated Bun/JS `bun:ffi` bindings filename.
pub const FFI_PACK_JS_FILENAME: &str = "noble_verified.mjs";

/// Generated manifest filename.
pub const FFI_PACK_MANIFEST_FILENAME: &str = "manifest.json";

const MAX_PACK_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_MANIFEST_BYTES: u64 = 2 * 1024 * 1024;
const MAX_JSON_SCAN_DEPTH: usize = 64;

const ADLER32_NSSA: &str = include_str!("../../../kernels/crypto/adler32_swar.nssa");
const BLAKE3_NSSA: &str = include_str!("../../../kernels/crypto/blake3_compress.nssa");
const LEVENSHTEIN_NSSA: &str = include_str!("../../../kernels/search/levenshtein.nssa");
const LITERAL_FIND_NSSA: &str = include_str!("../../../kernels/search/literal_find.nssa");
const UTF8_VALIDATE_NSSA: &str = include_str!("../../../kernels/stdlib/utf8_validate.nssa");
const LZ4_DECOMPRESS_NSSA: &str = include_str!("../../../kernels/stdlib/lz4_decompress.nssa");
const SHA256_COMPRESS_NSSA: &str = include_str!("../../../kernels/stdlib/sha256_compress.nssa");
const JSON_SCAN_VALIDATE_NSSA: &str =
    include_str!("../../../kernels/stdlib/json_scan_validate.nssa");

pub const E_FFI_PACK_UNKNOWN_KERNEL: &str = "E_FFI_PACK_UNKNOWN_KERNEL";
pub const E_FFI_PACK_DUPLICATE_KERNEL: &str = "E_FFI_PACK_DUPLICATE_KERNEL";
pub const E_FFI_PACK_EMPTY_SELECTION: &str = "E_FFI_PACK_EMPTY_SELECTION";
pub const E_FFI_PACK_EMIT_FAILED: &str = "E_FFI_PACK_EMIT_FAILED";
pub const E_FFI_PACK_COMPILER_NOT_FOUND: &str = "E_FFI_PACK_COMPILER_NOT_FOUND";
pub const E_FFI_PACK_SO_LINK_FAILED: &str = "E_FFI_PACK_SO_LINK_FAILED";
pub const E_FFI_PACK_IO: &str = "E_FFI_PACK_IO";
pub const E_FFI_PACK_SYMLINK_FORBIDDEN: &str = "E_FFI_PACK_SYMLINK_FORBIDDEN";
pub const E_FFI_PACK_PATH_TRAVERSAL: &str = "E_FFI_PACK_PATH_TRAVERSAL";
pub const E_FFI_PACK_INVALID_MANIFEST: &str = "E_FFI_PACK_INVALID_MANIFEST";
pub const E_FFI_PACK_SCHEMA_MISMATCH: &str = "E_FFI_PACK_SCHEMA_MISMATCH";
pub const E_FFI_PACK_FORGED_ADMISSION: &str = "E_FFI_PACK_FORGED_ADMISSION";
pub const E_FFI_PACK_MANIFEST_DIGEST_MISMATCH: &str = "E_FFI_PACK_MANIFEST_DIGEST_MISMATCH";
pub const E_FFI_PACK_SO_DIGEST_MISMATCH: &str = "E_FFI_PACK_SO_DIGEST_MISMATCH";
pub const E_FFI_PACK_SO_INVALID_ELF: &str = "E_FFI_PACK_SO_INVALID_ELF";
pub const E_FFI_PACK_SO_BYTES_MISSING: &str = "E_FFI_PACK_SO_BYTES_MISSING";
pub const E_FFI_PACK_BLOB_DIGEST_MISMATCH: &str = "E_FFI_PACK_BLOB_DIGEST_MISMATCH";
pub const E_FFI_PACK_BINDING_DIGEST_MISMATCH: &str = "E_FFI_PACK_BINDING_DIGEST_MISMATCH";
pub const E_FFI_PACK_UNKNOWN_PACKAGE: &str = "E_FFI_PACK_UNKNOWN_PACKAGE";
pub const E_FFI_PACK_INVALID_NPKG_V3: &str = "E_FFI_PACK_INVALID_NPKG_V3";
pub const E_FFI_PACK_STAGE0_BUILD_FAILED: &str = "E_FFI_PACK_STAGE0_BUILD_FAILED";
pub const E_FFI_PACK_STAGE0_UNDEF_SYMS: &str = "E_FFI_PACK_STAGE0_UNDEF_SYMS";
pub const E_FFI_PACK_STAGE0_NM_NOT_FOUND: &str = "E_FFI_PACK_STAGE0_NM_NOT_FOUND";
pub const E_FFI_PACK_STAGE0_POLICY_INVALID: &str = "E_FFI_PACK_STAGE0_POLICY_INVALID";

/// Typed error returned by FFI pack generation and fail-closed verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiPackError {
    pub code: &'static str,
    pub message: String,
}

impl FfiPackError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for FfiPackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

impl std::error::Error for FfiPackError {}

/// Closed enum of all 8 kernels included in the Noble drop-in stdlib FFI pack.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StdlibFfiKernelId {
    Adler32,
    Blake3,
    Levenshtein,
    LiteralFind,
    Utf8Validate,
    Lz4Decompress,
    Sha256Compress,
    JsonScanValidate,
}

#[derive(Clone, Copy, Debug)]
struct StdlibFfiKernelMeta {
    name: &'static str,
    symbol: &'static str,
    source_rel_path: &'static str,
    embedded_nssa_src: &'static str,
    verification_tier: VerificationTier,
    proof_module: Option<&'static str>,
    c_prototype: &'static str,
    c_doc: &'static str,
    rust_extern_decl: &'static str,
}

impl StdlibFfiKernelId {
    /// Canonical deterministic ordering of all 8 pack kernels.
    pub const ALL: [Self; 8] = [
        Self::Adler32,
        Self::Blake3,
        Self::Levenshtein,
        Self::LiteralFind,
        Self::Utf8Validate,
        Self::Lz4Decompress,
        Self::Sha256Compress,
        Self::JsonScanValidate,
    ];

    pub fn parse_name(name: &str) -> Result<Self, FfiPackError> {
        match name.trim() {
            "adler32" => Ok(Self::Adler32),
            "blake3" => Ok(Self::Blake3),
            "levenshtein" => Ok(Self::Levenshtein),
            "literal_find" => Ok(Self::LiteralFind),
            "utf8_validate" => Ok(Self::Utf8Validate),
            "lz4_decompress" => Ok(Self::Lz4Decompress),
            "sha256_compress" => Ok(Self::Sha256Compress),
            "json_scan_validate" => Ok(Self::JsonScanValidate),
            other => Err(FfiPackError::new(
                E_FFI_PACK_UNKNOWN_KERNEL,
                format!(
                    "unknown stdlib FFI kernel `{other}`; expected one of: \
                     adler32, blake3, levenshtein, literal_find, utf8_validate, \
                     lz4_decompress, sha256_compress, json_scan_validate"
                ),
            )),
        }
    }

    const fn meta(self) -> StdlibFfiKernelMeta {
        match self {
            Self::Adler32 => StdlibFfiKernelMeta {
                name: "adler32",
                symbol: "noble_adler32",
                source_rel_path: "kernels/crypto/adler32_swar.nssa",
                embedded_nssa_src: ADLER32_NSSA,
                verification_tier: VerificationTier::T1NativeBytes,
                proof_module: Some("verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean"),
                c_prototype: "int64_t noble_adler32(uint8_t *ctx, const uint8_t *io, int64_t init, int64_t len);",
                c_doc: "RFC 1950 Adler-32 (AVX-512 VNNI/BW). ctx unused; io[0..len) read-only; len > 2^30 => -1.",
                rust_extern_decl: "    pub fn noble_adler32(ctx: *mut u8, io: *const u8, init: i64, len: i64) -> i64;",
            },
            Self::Blake3 => StdlibFfiKernelMeta {
                name: "blake3",
                symbol: "noble_blake3_compress",
                source_rel_path: "kernels/crypto/blake3_compress.nssa",
                embedded_nssa_src: BLAKE3_NSSA,
                verification_tier: VerificationTier::T1NativeBytes,
                proof_module: Some("verification/gpu-lower/proofs/NobleBlake3SuperoptByteProof.lean"),
                c_prototype: "int64_t noble_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);",
                c_doc: concat!(
                    "BLAKE3 7-round block compression (x86_64). ctx[0..48)={cv,ctr,len,flags}; ",
                    "io[0..64)=block, io[64..128)=out; op=1=>64, op=2=>32, else -44."
                ),
                rust_extern_decl: "    pub fn noble_blake3_compress(ctx: *mut u8, io: *mut u8, op: i64, len: i64) -> i64;",
            },
            Self::Levenshtein => StdlibFfiKernelMeta {
                name: "levenshtein",
                symbol: "noble_levenshtein",
                source_rel_path: "kernels/search/levenshtein.nssa",
                embedded_nssa_src: LEVENSHTEIN_NSSA,
                verification_tier: VerificationTier::T1NativeBytes,
                proof_module: Some("verification/gpu-lower/proofs/NobleLevenshteinSuperoptByteProof.lean"),
                c_prototype: "int64_t noble_levenshtein(uint64_t *ctx, const uint8_t *io, uint64_t m, uint64_t n);",
                c_doc: concat!(
                    "Myers bit-parallel Levenshtein distance (x86_64+bmi1+avx2). ",
                    "ctx[0]=x_off, ctx[1]=y_off + 16+2048+40*m scratch; m<=n<=2^30-1, else -1."
                ),
                rust_extern_decl: "    pub fn noble_levenshtein(ctx: *mut u64, io: *const u8, m: u64, n: u64) -> i64;",
            },
            Self::LiteralFind => StdlibFfiKernelMeta {
                name: "literal_find",
                symbol: "noble_literal_find",
                source_rel_path: "kernels/search/literal_find.nssa",
                embedded_nssa_src: LITERAL_FIND_NSSA,
                verification_tier: VerificationTier::T1NativeBytes,
                proof_module: Some("verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean"),
                c_prototype: "int64_t noble_literal_find(const uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len);",
                c_doc: concat!(
                    "Exact first-match literal search (AVX-512BW). ctx[0..8)=needle_len (1..=64), ",
                    "ctx[8..8+nlen)=needle; op=1, len<=65536; >=0 offset, -2 not found."
                ),
                rust_extern_decl: "    pub fn noble_literal_find(ctx: *const u8, io: *const u8, op: i64, len: i64) -> i64;",
            },
            Self::Utf8Validate => StdlibFfiKernelMeta {
                name: "utf8_validate",
                symbol: "noble_utf8_validate",
                source_rel_path: "kernels/stdlib/utf8_validate.nssa",
                embedded_nssa_src: UTF8_VALIDATE_NSSA,
                verification_tier: VerificationTier::CompiledStdlibUnproved,
                proof_module: None,
                c_prototype: "int64_t noble_utf8_validate(uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len);",
                c_doc: concat!(
                    "RFC 3629 strict UTF-8 validator (.nssa superopt). ctx[0..64) status; ",
                    "op=1, len<=65536; 0=valid, -2=invalid UTF-8, -1=bad len, -44=bad op."
                ),
                rust_extern_decl: "    pub fn noble_utf8_validate(ctx: *mut u8, io: *const u8, op: i64, len: i64) -> i64;",
            },
            Self::Lz4Decompress => StdlibFfiKernelMeta {
                name: "lz4_decompress",
                symbol: "noble_lz4_decompress",
                source_rel_path: "kernels/stdlib/lz4_decompress.nssa",
                embedded_nssa_src: LZ4_DECOMPRESS_NSSA,
                verification_tier: VerificationTier::CompiledStdlibUnproved,
                proof_module: None,
                c_prototype: "int64_t noble_lz4_decompress(uint8_t *dst, const uint8_t *src, int64_t dst_cap, int64_t src_len);",
                c_doc: concat!(
                    "Bounds-checked LZ4 raw block decompressor (.nssa superopt, RLE-safe). ",
                    "dst_cap,src_len<=65536; >=0 decoded len, <0 error."
                ),
                rust_extern_decl: "    pub fn noble_lz4_decompress(dst: *mut u8, src: *const u8, dst_cap: i64, src_len: i64) -> i64;",
            },
            Self::Sha256Compress => StdlibFfiKernelMeta {
                name: "sha256_compress",
                symbol: "noble_sha256_compress",
                source_rel_path: "kernels/stdlib/sha256_compress.nssa",
                embedded_nssa_src: SHA256_COMPRESS_NSSA,
                verification_tier: VerificationTier::CompiledStdlibUnproved,
                proof_module: None,
                c_prototype: "int64_t noble_sha256_compress(uint8_t *state, const uint8_t *blocks, int64_t op, int64_t num_blocks);",
                c_doc: concat!(
                    "FIPS 180-4 SHA-256 64-round block compression (.nssa superopt). ",
                    "state[32] BE; op=1 compress num_blocks<=1024, op=2 init IV (returns 32)."
                ),
                rust_extern_decl: "    pub fn noble_sha256_compress(state: *mut u8, blocks: *const u8, op: i64, num_blocks: i64) -> i64;",
            },
            Self::JsonScanValidate => StdlibFfiKernelMeta {
                name: "json_scan_validate",
                symbol: "noble_json_scan_validate",
                source_rel_path: "kernels/stdlib/json_scan_validate.nssa",
                embedded_nssa_src: JSON_SCAN_VALIDATE_NSSA,
                verification_tier: VerificationTier::CompiledStdlibUnproved,
                proof_module: None,
                c_prototype: "int64_t noble_json_scan_validate(uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len);",
                c_doc: concat!(
                    "RFC 8259 strict zero-copy structural JSON validator (.nssa superopt, max depth 64). ",
                    "ctx[0..128) scratch; op=1, len<=65536; 0=valid, <0 error."
                ),
                rust_extern_decl: "    pub fn noble_json_scan_validate(ctx: *mut u8, io: *const u8, op: i64, len: i64) -> i64;",
            },
        }
    }

    pub const fn name(self) -> &'static str {
        self.meta().name
    }

    pub const fn symbol(self) -> &'static str {
        self.meta().symbol
    }

    pub const fn source_rel_path(self) -> &'static str {
        self.meta().source_rel_path
    }

    const fn embedded_nssa_src(self) -> &'static str {
        self.meta().embedded_nssa_src
    }

    pub const fn verification_tier(self) -> VerificationTier {
        self.meta().verification_tier
    }

    pub const fn proof_module(self) -> Option<&'static str> {
        self.meta().proof_module
    }

    const fn c_prototype(self) -> &'static str {
        self.meta().c_prototype
    }

    const fn c_doc(self) -> &'static str {
        self.meta().c_doc
    }

    const fn rust_extern_decl(self) -> &'static str {
        self.meta().rust_extern_decl
    }

    const fn python_argtypes_tuple(self) -> &'static str {
        match self {
            Self::Levenshtein => {
                "(ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64)"
            }
            Self::Adler32
            | Self::Blake3
            | Self::LiteralFind
            | Self::Utf8Validate
            | Self::Lz4Decompress
            | Self::Sha256Compress
            | Self::JsonScanValidate => {
                "(ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64, ctypes.c_int64)"
            }
        }
    }

    const fn js_ffi_args_list(self) -> &'static str {
        match self {
            Self::Levenshtein => "[FFIType.ptr, FFIType.ptr, FFIType.u64, FFIType.u64]",
            Self::Adler32
            | Self::Blake3
            | Self::LiteralFind
            | Self::Utf8Validate
            | Self::Lz4Decompress
            | Self::Sha256Compress
            | Self::JsonScanValidate => "[FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64]",
        }
    }
}

/// Honest verification tier enum distinguishing triple-kernel proved leaves from general
/// compiled `.nssa` stdlib kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationTier {
    /// Backed by a dedicated pure Lean 4.35 byte-level machine-code proof module in
    /// `verification/gpu-lower/proofs/` (triple-kernel checked: Lean 4.35 + `nanoda_bin` +
    /// `con-ron` + `leanchecker-paranoid`).
    T1NativeBytes,
    /// Compiled from pure `.nssa` by `noble-lower`'s `store_world_superopt` backend without
    /// a standalone per-byte Lean proof module; validated via differential hardware fuzzing only.
    CompiledStdlibUnproved,
}

impl VerificationTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::CompiledStdlibUnproved => "COMPILED_STDLIB_UNPROVED",
        }
    }

    pub fn parse_str(raw: &str) -> Result<Self, FfiPackError> {
        match raw {
            "T1_NATIVE_BYTES" => Ok(Self::T1NativeBytes),
            "COMPILED_STDLIB_UNPROVED" => Ok(Self::CompiledStdlibUnproved),
            other => Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("unknown verification_tier `{other}`"),
            )),
        }
    }
}

/// Configuration for `export_ffi_pack`.
#[derive(Clone, Debug)]
pub struct FfiPackConfig {
    pub out_dir: PathBuf,
    pub kernels: Vec<StdlibFfiKernelId>,
}

fn require_unique<T: Ord>(
    seen: &mut BTreeSet<T>,
    val: T,
    kind: &str,
    label: &str,
    ctx: &str,
) -> Result<(), FfiPackError> {
    if !seen.insert(val) {
        return Err(FfiPackError::new(
            E_FFI_PACK_DUPLICATE_KERNEL,
            format!("duplicate {kind} `{label}` in {ctx}"),
        ));
    }
    Ok(())
}

fn reject_symlink(meta: &fs::Metadata, label: &str, path: &Path) -> Result<(), FfiPackError> {
    if meta.file_type().is_symlink() {
        return Err(FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("{label} `{}` must not be a symlink", path.display()),
        ));
    }
    Ok(())
}

fn check_digest_eq(
    actual: &str,
    expected: &str,
    code: &'static str,
    prefix: &str,
) -> Result<(), FfiPackError> {
    if actual != expected {
        return Err(FfiPackError::new(
            code,
            format!("{prefix}: expected {expected}, got {actual}"),
        ));
    }
    Ok(())
}

fn verify_bytes_len_and_digest(
    bytes: &[u8],
    expected_len: u64,
    expected_b3: &str,
    code: &'static str,
    len_prefix: &str,
    b3_prefix: &str,
) -> Result<(), FfiPackError> {
    if (bytes.len() as u64) != expected_len {
        return Err(FfiPackError::new(
            code,
            format!("{len_prefix}: expected {expected_len}, got {}", bytes.len()),
        ));
    }
    let actual = encode_hex(blake3::hash(bytes).as_bytes());
    check_digest_eq(&actual, expected_b3, code, b3_prefix)
}

/// Parse `--kernels` CLI spec (`all` or comma-separated kernel names) fail-closed.
pub fn parse_kernel_selection(spec: &str) -> Result<Vec<StdlibFfiKernelId>, FfiPackError> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_EMPTY_SELECTION,
            "--kernels requires `all` or a non-empty comma-separated list of kernel names",
        ));
    }
    if trimmed == "all" {
        return Ok(StdlibFfiKernelId::ALL.to_vec());
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for part in trimmed.split(',') {
        let id = StdlibFfiKernelId::parse_name(part)?;
        require_unique(&mut seen, id, "kernel", id.name(), "--kernels selection")?;
        out.push(id);
    }
    if out.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_EMPTY_SELECTION,
            "kernel selection must contain at least one kernel",
        ));
    }
    Ok(out)
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct FfiPackBindingRecord {
    pub filename: String,
    pub byte_len: u64,
    pub blake3: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct FfiPackBindings {
    pub header: FfiPackBindingRecord,
    pub rust: FfiPackBindingRecord,
    pub python: FfiPackBindingRecord,
    pub js: FfiPackBindingRecord,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct FfiPackKernelRecord {
    pub name: String,
    pub symbol: String,
    pub bin_rel_path: String,
    pub source_rel_path: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub byte_len: u64,
    pub stack_bound_bytes: u64,
    pub isa_required: String,
    pub verification_tier: String,
    pub proof_module: Option<String>,
    pub residual_assumptions: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct FfiPackManifest {
    pub schema: String,
    pub producer_trust_role: String,
    pub independent_kernel_verified: bool,
    pub admitted: bool,
    pub notice: String,
    pub so_filename: String,
    pub so_byte_len: u64,
    pub so_blake3: String,
    pub bindings: FfiPackBindings,
    pub kernels: Vec<FfiPackKernelRecord>,
    pub manifest_content_blake3: String,
}

/// Summary returned by `export_ffi_pack`.
#[derive(Clone, Debug)]
pub struct FfiPackExportResult {
    pub out_dir: PathBuf,
    pub compiler_used: String,
    pub manifest: FfiPackManifest,
}

/// Sealed, non-forgeable summary returned by fail-closed [`verify_ffi_pack`]
/// (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::stdlib_ffi_pack::FfiPackVerifyReport;
///
/// fn forge() -> FfiPackVerifyReport {
///     FfiPackVerifyReport {
///         schema: String::from("noble-stdlib-ffi-pack/v1"),
///         integrity_verified: true,
///         independent_kernel_verified: false,
///         admitted: false,
///         kernel_count: 1,
///         so_byte_len: 64,
///         so_blake3: String::new(),
///         manifest_content_blake3: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiPackVerifyReport {
    schema: String,
    integrity_verified: bool,
    independent_kernel_verified: bool,
    admitted: bool,
    kernel_count: usize,
    so_byte_len: u64,
    so_blake3: String,
    manifest_content_blake3: String,
}

impl FfiPackVerifyReport {
    #[must_use]
    pub fn schema(&self) -> &str {
        &self.schema
    }

    #[must_use]
    pub const fn integrity_verified(&self) -> bool {
        self.integrity_verified
    }

    #[must_use]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[must_use]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[must_use]
    pub const fn kernel_count(&self) -> usize {
        self.kernel_count
    }

    #[must_use]
    pub const fn so_byte_len(&self) -> u64 {
        self.so_byte_len
    }

    #[must_use]
    pub fn so_blake3(&self) -> &str {
        &self.so_blake3
    }

    #[must_use]
    pub fn manifest_content_blake3(&self) -> &str {
        &self.manifest_content_blake3
    }
}

struct EmittedKernel {
    id: StdlibFfiKernelId,
    text_bytes: Vec<u8>,
    isa_required: String,
    stack_bound_bytes: u64,
}

fn emit_kernel_bytes(id: StdlibFfiKernelId) -> Result<EmittedKernel, FfiPackError> {
    match id {
        StdlibFfiKernelId::Adler32 => {
            let text_bytes = emit_adler32_avx512_text().map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!("adler32 emitter failed: {e}"),
                )
            })?;
            Ok(EmittedKernel {
                id,
                text_bytes,
                isa_required: "x86_64+avx512f+avx512bw+avx512vnni".to_string(),
                stack_bound_bytes: 0,
            })
        }
        StdlibFfiKernelId::Blake3 => {
            let text_bytes = emit_blake3_superopt_x86_text();
            Ok(EmittedKernel {
                id,
                text_bytes,
                isa_required: "x86_64".to_string(),
                stack_bound_bytes: BLAKE3_SUPEROPT_PEAK_STACK_BYTES as u64,
            })
        }
        StdlibFfiKernelId::Levenshtein => {
            let text_bytes = emit_levenshtein_superopt_text().map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!("levenshtein emitter failed: {e}"),
                )
            })?;
            Ok(EmittedKernel {
                id,
                text_bytes,
                isa_required: LEVENSHTEIN_SUPEROPT_ISA_REQUIRED.to_string(),
                stack_bound_bytes: LEVENSHTEIN_SUPEROPT_STATIC_STACK_BYTES as u64,
            })
        }
        StdlibFfiKernelId::LiteralFind => {
            let text_bytes = emit_literal_find_avx512_text().map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!("literal_find emitter failed: {e}"),
                )
            })?;
            Ok(EmittedKernel {
                id,
                text_bytes,
                isa_required: LITERAL_FIND_AVX512_ISA_REQUIRED.to_string(),
                stack_bound_bytes: LITERAL_FIND_AVX512_STACK_BOUND_BYTES as u64,
            })
        }
        StdlibFfiKernelId::Utf8Validate
        | StdlibFfiKernelId::Lz4Decompress
        | StdlibFfiKernelId::Sha256Compress
        | StdlibFfiKernelId::JsonScanValidate => {
            let compiled =
                compile_store_world_ssa_superopt(id.embedded_nssa_src(), None).map_err(|e| {
                    FfiPackError::new(
                        E_FFI_PACK_EMIT_FAILED,
                        format!("{} superopt compile failed: {e}", id.name()),
                    )
                })?;
            Ok(EmittedKernel {
                id,
                text_bytes: compiled.text_bytes,
                isa_required: "x86_64".to_string(),
                stack_bound_bytes: compiled.static_stack_bound_bytes as u64,
            })
        }
    }
}

fn compute_kernel_four_layer_ids(
    id: StdlibFfiKernelId,
    isa_required: &str,
    stack_bound_bytes: u64,
    text_bytes: &[u8],
) -> (String, String, String, String) {
    let ssa_b3 = compute_alpha_canonical_ssa_blake3(id.embedded_nssa_src());

    let mut sh = blake3::Hasher::new();
    sh.update(b"noble-spec/v1");
    sh.update(&[0u8]);
    sh.update(ssa_b3.as_bytes());
    let spec_id = encode_hex(sh.finalize().as_bytes());

    let mut ch = blake3::Hasher::new();
    ch.update(b"noble-contract/v1");
    ch.update(&[0u8]);
    ch.update(spec_id.as_bytes());
    ch.update(&[0u8]);
    ch.update(id.symbol().as_bytes());
    ch.update(&[0u8]);
    ch.update(id.c_prototype().as_bytes());
    let contract_id = encode_hex(ch.finalize().as_bytes());

    let mut ah = blake3::Hasher::new();
    ah.update(b"noble-abi/v1");
    ah.update(&[0u8]);
    ah.update(contract_id.as_bytes());
    ah.update(&[0u8]);
    ah.update(isa_required.as_bytes());
    ah.update(&[0u8]);
    ah.update(b"sysv-amd64");
    ah.update(&[0u8]);
    ah.update(&stack_bound_bytes.to_le_bytes());
    let abi_id = encode_hex(ah.finalize().as_bytes());

    let artifact_blake3 = encode_hex(blake3::hash(text_bytes).as_bytes());
    (spec_id, contract_id, abi_id, artifact_blake3)
}

fn kernel_residual_assumptions(id: StdlibFfiKernelId, isa_required: &str) -> Vec<String> {
    let mut out = vec![
        format!("host CPU must satisfy ISA precondition `{isa_required}` before invocation"),
        "caller must supply non-overlapping, valid System V AMD64 buffer pointers honoring C header preconditions".to_string(),
        "host OS dynamic loader (dlopen/ld.so) and C/Rust/Python/JS FFI runtime sit outside the Lean TCB".to_string(),
        "out-of-order CPU cycle timing (WCET) is not proved; step bounds only".to_string(),
    ];
    match id.verification_tier() {
        VerificationTier::T1NativeBytes => {
            out.push(
                "packaging does not replay Lean proofs; run noble-pcc / noble verify for admission"
                    .to_string(),
            );
        }
        VerificationTier::CompiledStdlibUnproved => {
            out.push("compiled from pure .nssa without a standalone per-byte Lean proof module (differential hardware fuzzing only)".to_string());
        }
    }
    out
}

/// Probe a C compiler/assembler strictly from environment (`NOBLE_CLANG`, `CC`) or `PATH`
fn compiler_runs(bin: &str) -> bool {
    Command::new(bin)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// (`clang`, `cc`, `gcc`). NEVER embeds hardcoded store paths.
pub fn probe_c_compiler() -> Result<String, FfiPackError> {
    for var in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && (Path::new(trimmed).is_file() || compiler_runs(trimmed)) {
                return Ok(trimmed.to_string());
            }
        }
    }
    for candidate in ["clang", "cc", "gcc"] {
        if compiler_runs(candidate) {
            return Ok(candidate.to_string());
        }
    }
    Err(FfiPackError::new(
        E_FFI_PACK_COMPILER_NOT_FOUND,
        "no C compiler/assembler found; set NOBLE_CLANG or CC, or ensure clang/cc/gcc is on PATH",
    ))
}

fn render_shared_object_asm(emitted: &[EmittedKernel]) -> String {
    let mut asm = String::new();
    asm.push_str("/* Generated by noble export-ffi: exact raw machine-code bytes */\n");
    asm.push_str(".text\n");
    for k in emitted {
        let sym = k.id.symbol();
        let _ = writeln!(asm, ".p2align 6");
        let _ = writeln!(asm, ".globl {sym}");
        let _ = writeln!(asm, ".type {sym}, @function");
        let _ = writeln!(asm, "{sym}:");
        for chunk in k.text_bytes.chunks(16) {
            let hex_bytes = chunk
                .iter()
                .map(|b| format!("0x{b:02x}"))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(asm, "  .byte {hex_bytes}");
        }
        let _ = writeln!(asm, ".size {sym}, .-{sym}");
    }
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    asm
}

fn build_shared_library(
    compiler: &str,
    out_dir: &Path,
    emitted: &[EmittedKernel],
) -> Result<(PathBuf, Vec<u8>), FfiPackError> {
    let asm_src = render_shared_object_asm(emitted);
    let tmp_asm = write_unique_nofollow_file(out_dir, ".noble_ffi_pack", "S", asm_src.as_bytes())?;
    let so_path = out_dir.join(FFI_PACK_SO_FILENAME);

    let mut link_cmd = Command::new(compiler);
    link_cmd
        .env("NIX_HARDENING_ENABLE", "")
        .args([
            "-shared",
            "-fPIC",
            "-nostdlib",
            "-Wl,-z,noexecstack",
            "-Wl,-z,relro,-z,now",
            "-Wl,--build-id=none",
            "-Wl,-soname,libnoble_verified.so",
            "-o",
        ])
        .arg(safe_positional_path(&so_path));
    if compiler_is_clang(compiler) {
        link_cmd.arg("--");
    }
    let link_out = link_cmd.arg(safe_positional_path(&tmp_asm)).output();

    let _ = fs::remove_file(&tmp_asm);

    let output = link_out.map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SO_LINK_FAILED,
            format!("failed executing `{compiler}` to link {FFI_PACK_SO_FILENAME}: {e}"),
        )
    })?;

    if !output.status.success() {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_LINK_FAILED,
            format!(
                "`{compiler}` failed building {FFI_PACK_SO_FILENAME} ({}):\nstdout={}\nstderr={}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ),
        ));
    }

    let so_bytes = read_regular_file_bounded(&so_path, MAX_PACK_FILE_BYTES, FFI_PACK_SO_FILENAME)?;
    let expected_syms: Vec<(&str, &[u8])> = emitted
        .iter()
        .map(|k| (k.id.symbol(), k.text_bytes.as_slice()))
        .collect();
    verify_elf64_so_exported_symbols(&so_bytes, &expected_syms)?;
    Ok((so_path, so_bytes))
}

const DT_NULL_TAG: i64 = 0;
const DT_HASH_TAG: i64 = 4;
const DT_STRTAB_TAG: i64 = 5;
const DT_SYMTAB_TAG: i64 = 6;
const DT_STRSZ_TAG: i64 = 10;
const DT_SYMENT_TAG: i64 = 11;
const DT_GNU_HASH_TAG: i64 = 0x6fff_fef5;
const ELF_STB_GLOBAL: u8 = 1;
const ELF_STT_FUNC: u8 = 2;

fn map_vaddr_slice_in_pt_loads<'a>(
    so_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    len: u64,
    label: &str,
) -> Result<&'a [u8], FfiPackError> {
    let idx = find_containing_pt_load(pt_loads, vaddr, len, PF_R, PF_X).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} [0x{vaddr:x}, +{len}) not in readable non-exec PT_LOAD: {e:?}"),
        )
    })?;
    let seg = &pt_loads[idx];
    let delta = vaddr.checked_sub(seg.p_vaddr).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} underflow"),
        )
    })?;
    let file_off = seg.p_offset.checked_add(delta).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} offset overflow"),
        )
    })?;
    let seg_file_end = seg.p_offset.checked_add(seg.p_filesz).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} seg overflow"),
        )
    })?;
    let file_end = file_off.checked_add(len).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} end overflow"),
        )
    })?;
    if file_end > seg_file_end {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} extends past PT_LOAD p_filesz"),
        ));
    }
    let start_u = usize::try_from(file_off).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} offset exceeds usize"),
        )
    })?;
    let end_u = usize::try_from(file_end).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} end exceeds usize"),
        )
    })?;
    so_bytes.get(start_u..end_u).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 {label} slice out of bounds"),
        )
    })
}

fn infer_dynsym_count_from_hashes(
    so_bytes: &[u8],
    pt_loads: &[PtLoadEntry],
    dt_hash: Option<u64>,
    dt_gnu_hash: Option<u64>,
) -> Result<usize, FfiPackError> {
    if let Some(hash_va) = dt_hash {
        let hdr = map_vaddr_slice_in_pt_loads(so_bytes, pt_loads, hash_va, 8, "DT_HASH")?;
        let nchains = read_u32_le(hdr, 4).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_HASH truncated nchains")
        })?;
        return usize::try_from(nchains).map_err(|_| {
            FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_HASH nchains exceeds usize")
        });
    }
    let Some(gnu_va) = dt_gnu_hash else {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "shared library missing both DT_HASH and DT_GNU_HASH to bound DT_SYMTAB",
        ));
    };
    let hdr = map_vaddr_slice_in_pt_loads(so_bytes, pt_loads, gnu_va, 16, "DT_GNU_HASH")?;
    let nbuckets = u64::from(read_u32_le(hdr, 0).unwrap_or(0));
    let symoffset = u64::from(read_u32_le(hdr, 4).unwrap_or(0));
    let bloom_size = u64::from(read_u32_le(hdr, 8).unwrap_or(0));
    if nbuckets == 0 || bloom_size == 0 || nbuckets > 1_048_576 || bloom_size > 1_048_576 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "malformed DT_GNU_HASH nbuckets/bloom_size",
        ));
    }
    let buckets_va = gnu_va
        .checked_add(16)
        .and_then(|v| v.checked_add(bloom_size.checked_mul(8)?))
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_SO_INVALID_ELF,
                "DT_GNU_HASH buckets vaddr overflow",
            )
        })?;
    let buckets_len = nbuckets.checked_mul(4).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "DT_GNU_HASH buckets len overflow",
        )
    })?;
    let buckets = map_vaddr_slice_in_pt_loads(
        so_bytes,
        pt_loads,
        buckets_va,
        buckets_len,
        "DT_GNU_HASH buckets",
    )?;
    let mut max_sym: u64 = 0;
    for chunk in buckets.chunks_exact(4) {
        let val = u64::from(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        if val > max_sym {
            max_sym = val;
        }
    }
    if max_sym < symoffset {
        return usize::try_from(symoffset).map_err(|_| {
            FfiPackError::new(
                E_FFI_PACK_SO_INVALID_ELF,
                "DT_GNU_HASH symoffset exceeds usize",
            )
        });
    }
    let chains_va = buckets_va.checked_add(buckets_len).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "DT_GNU_HASH chains vaddr overflow",
        )
    })?;
    let mut cur_sym = max_sym;
    for _ in 0..65_536u32 {
        let chain_idx = cur_sym.checked_sub(symoffset).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_GNU_HASH chain underflow")
        })?;
        let entry_va = chains_va
            .checked_add(chain_idx.checked_mul(4).ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_SO_INVALID_ELF,
                    "DT_GNU_HASH chain offset overflow",
                )
            })?)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_SO_INVALID_ELF,
                    "DT_GNU_HASH chain vaddr overflow",
                )
            })?;
        let entry_bytes =
            map_vaddr_slice_in_pt_loads(so_bytes, pt_loads, entry_va, 4, "DT_GNU_HASH chain")?;
        let entry = read_u32_le(entry_bytes, 0).unwrap_or(0);
        if (entry & 1) != 0 {
            let total = cur_sym.checked_add(1).ok_or_else(|| {
                FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_GNU_HASH count overflow")
            })?;
            return usize::try_from(total).map_err(|_| {
                FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_GNU_HASH count exceeds usize")
            });
        }
        cur_sym = cur_sym.checked_add(1).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_GNU_HASH sym index overflow")
        })?;
    }
    Err(FfiPackError::new(
        E_FFI_PACK_SO_INVALID_ELF,
        "DT_GNU_HASH chain exceeded bound without terminator",
    ))
}

fn read_cstr_from_dynstr<'a>(dynstr: &'a [u8], off: u32) -> Result<&'a str, FfiPackError> {
    let start = usize::try_from(off).map_err(|_| {
        FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_SYMTAB st_name exceeds usize")
    })?;
    let tail = dynstr.get(start..).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "DT_SYMTAB st_name out of DT_STRTAB bounds",
        )
    })?;
    let nul_pos = tail.iter().position(|&b| b == 0).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "unterminated string in DT_STRTAB",
        )
    })?;
    std::str::from_utf8(&tail[..nul_pos]).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "non-UTF-8 symbol name in DT_STRTAB",
        )
    })
}

/// Real ELF64 `PT_LOAD` (`PF_X`) + `PT_DYNAMIC` / `DT_SYMTAB` symbol address verification via
/// Verus-verified `LoaderImage<DynamicCarrier>` and `noble_pcc_elf_core`.
///
/// Asserts every `(symbol, blob_bytes)` pair is uniquely exported as a defined global `STT_FUNC`
/// in `DT_SYMTAB` whose `[st_value, st_value + st_size)` maps inside a `PF_X` (non-writable)
/// `PT_LOAD` segment to exact `blob_bytes`. Zero substring scanning.
fn verify_elf64_so_exported_symbols(
    so_bytes: &[u8],
    expected: &[(&str, &[u8])],
) -> Result<(), FfiPackError> {
    let image = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("LoaderImage<DynamicCarrier> rejected shared object: {e}"),
        )
    })?;
    let ehdr = parse_elf64_header(so_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("ELF64 header parse failed: {e:?}"),
        )
    })?;
    let e_machine = u16::from_le_bytes([so_bytes[18], so_bytes[19]]);
    if ehdr.e_type != 3 || e_machine != ELF_EM_X86_64 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!(
                "expected ELF64 ET_DYN (3) x86_64 (62), got e_type={} e_machine={e_machine}",
                ehdr.e_type
            ),
        ));
    }

    let phoff = usize::try_from(ehdr.e_phoff)
        .map_err(|_| FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "e_phoff exceeds usize"))?;
    let phentsize = usize::from(ELF64_PHENTSIZE);
    let mut pt_dynamic = None;
    for i in 0..usize::from(ehdr.e_phnum) {
        let off = phoff
            .checked_add(i.saturating_mul(phentsize))
            .ok_or_else(|| FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "phdr offset overflow"))?;
        let ph = parse_elf64_phdr_entry(so_bytes, off).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_SO_INVALID_ELF,
                format!("invalid PHDR {i}: {e:?}"),
            )
        })?;
        if ph.p_type == PT_DYNAMIC {
            if pt_dynamic.is_some() {
                return Err(FfiPackError::new(
                    E_FFI_PACK_SO_INVALID_ELF,
                    "multiple PT_DYNAMIC program headers forbidden",
                ));
            }
            pt_dynamic = Some(ph);
        }
    }
    let dyn_ph = pt_dynamic.ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "missing PT_DYNAMIC program header",
        )
    })?;
    if dyn_ph.p_filesz == 0 || dyn_ph.p_memsz != dyn_ph.p_filesz || (dyn_ph.p_filesz % 16) != 0 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "invalid PT_DYNAMIC p_filesz/p_memsz geometry",
        ));
    }
    let dyn_file_start = usize::try_from(dyn_ph.p_offset).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC p_offset exceeds usize",
        )
    })?;
    let dyn_file_len = usize::try_from(dyn_ph.p_filesz).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC p_filesz exceeds usize",
        )
    })?;
    let dyn_file_end = dyn_file_start.checked_add(dyn_file_len).ok_or_else(|| {
        FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "PT_DYNAMIC file end overflow")
    })?;
    let dyn_file_slice = so_bytes.get(dyn_file_start..dyn_file_end).ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC file slice out of bounds",
        )
    })?;
    let dyn_mapped_slice = map_vaddr_slice_in_pt_loads(
        so_bytes,
        image.pt_loads(),
        dyn_ph.p_vaddr,
        dyn_ph.p_filesz,
        "PT_DYNAMIC",
    )?;
    if dyn_file_slice != dyn_mapped_slice {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC file bytes disagree with mapped PT_LOAD bytes",
        ));
    }

    let mut dt_symtab: Option<u64> = None;
    let mut dt_strtab: Option<u64> = None;
    let mut dt_strsz: Option<u64> = None;
    let mut dt_syment: Option<u64> = None;
    let mut dt_hash: Option<u64> = None;
    let mut dt_gnu_hash: Option<u64> = None;
    let mut saw_dt_null = false;
    for chunk in dyn_mapped_slice.chunks_exact(16) {
        let tag = i64::from_le_bytes([
            chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
        ]);
        let val = read_u64_le(chunk, 8).unwrap_or(0);
        match tag {
            DT_NULL_TAG => {
                saw_dt_null = true;
                break;
            }
            DT_SYMTAB_TAG => dt_symtab = Some(val),
            DT_STRTAB_TAG => dt_strtab = Some(val),
            DT_STRSZ_TAG => dt_strsz = Some(val),
            DT_SYMENT_TAG => dt_syment = Some(val),
            DT_HASH_TAG => dt_hash = Some(val),
            DT_GNU_HASH_TAG => dt_gnu_hash = Some(val),
            _ => {}
        }
    }
    if !saw_dt_null {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC table missing DT_NULL terminator",
        ));
    }
    let (Some(symtab_va), Some(strtab_va), Some(strsz), Some(syment)) =
        (dt_symtab, dt_strtab, dt_strsz, dt_syment)
    else {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "PT_DYNAMIC missing DT_SYMTAB, DT_STRTAB, DT_STRSZ, or DT_SYMENT",
        ));
    };
    if syment != (ELF64_SYM_SIZE as u64) || strsz == 0 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("unexpected DT_SYMENT={syment} or empty DT_STRSZ={strsz}"),
        ));
    }
    let dynstr =
        map_vaddr_slice_in_pt_loads(so_bytes, image.pt_loads(), strtab_va, strsz, "DT_STRTAB")?;
    let dynsym_count =
        infer_dynsym_count_from_hashes(so_bytes, image.pt_loads(), dt_hash, dt_gnu_hash)?;
    let dynsym_bytes_len = u64::try_from(dynsym_count)
        .ok()
        .and_then(|c| c.checked_mul(ELF64_SYM_SIZE as u64))
        .ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_SO_INVALID_ELF, "DT_SYMTAB byte length overflow")
        })?;
    let dynsym = map_vaddr_slice_in_pt_loads(
        so_bytes,
        image.pt_loads(),
        symtab_va,
        dynsym_bytes_len,
        "DT_SYMTAB",
    )?;

    let mut exported_funcs: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for idx in 0..dynsym_count {
        let sym = parse_elf64_sym(dynsym, idx.saturating_mul(ELF64_SYM_SIZE)).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_SO_INVALID_ELF,
                format!("failed parsing DT_SYMTAB entry {idx}: {e:?}"),
            )
        })?;
        let bind = sym.st_info >> 4;
        let sym_type = sym.st_info & 0x0f;
        if sym.st_shndx == 0 || bind != ELF_STB_GLOBAL || sym_type != ELF_STT_FUNC {
            continue;
        }
        let name = read_cstr_from_dynstr(dynstr, sym.st_name)?;
        if exported_funcs
            .insert(name.to_string(), (sym.st_value, sym.st_size))
            .is_some()
        {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_INVALID_ELF,
                format!("duplicate exported global function symbol `{name}` in DT_SYMTAB"),
            ));
        }
    }

    for &(sym_name, blob_bytes) in expected {
        let Some(&(st_value, st_size)) = exported_funcs.get(sym_name) else {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!("shared library DT_SYMTAB missing exported global function `{sym_name}`"),
            ));
        };
        if st_size != (blob_bytes.len() as u64) {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!(
                    "DT_SYMTAB symbol `{sym_name}` st_size={st_size} != expected {} bytes",
                    blob_bytes.len()
                ),
            ));
        }
        let rx_range = image.rx_range(st_value, st_size).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!(
                    "symbol `{sym_name}` [0x{st_value:x}, +{st_size}) not mapped in PF_X PT_LOAD: {e}"
                ),
            )
        })?;
        let mapped_bytes = image.rx_slice(&rx_range).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!("failed slicing PF_X PT_LOAD bytes for `{sym_name}`: {e}"),
            )
        })?;
        if mapped_bytes != blob_bytes {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!(
                    "PF_X PT_LOAD bytes at DT_SYMTAB symbol `{sym_name}` (0x{st_value:x}) \
                     disagree with verified kernel blob"
                ),
            ));
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FfiBindingLang {
    C,
    Rust,
    Python,
    Js,
}

struct BindingLangTemplate {
    header: &'static str,
    footer: &'static str,
}

impl FfiBindingLang {
    const fn template(self) -> BindingLangTemplate {
        match self {
            Self::C => BindingLangTemplate {
                header: concat!(
                    "#ifndef NOBLE_VERIFIED_H\n",
                    "#define NOBLE_VERIFIED_H\n\n",
                    "/*\n",
                    " * Generated by `noble export-ffi` (schema: noble-stdlib-ffi-pack/v1).\n",
                    " * Pure System V AMD64 C11 declarations for libnoble_verified.so.\n",
                    " * Packaging is untrusted; check manifest.json verification_tier and verify\n",
                    " * artifacts with `noble verify` / `noble-pcc` before execution admission.\n",
                    " */\n\n",
                    "#include <stddef.h>\n",
                    "#include <stdint.h>\n\n",
                    "#define NOBLE_FFI_PACK_SCHEMA \"{SCHEMA}\"\n",
                    "#define NOBLE_FFI_PACK_KERNEL_COUNT {COUNT}U\n\n",
                    "#ifdef __cplusplus\n",
                    "extern \"C\" {\n",
                    "#endif\n\n",
                ),
                footer: "#ifdef __cplusplus\n}\n#endif\n\n#endif /* NOBLE_VERIFIED_H */\n",
            },
            Self::Rust => BindingLangTemplate {
                header: concat!(
                    "//! Generated by `noble export-ffi` (schema: noble-stdlib-ffi-pack/v1).\n",
                    "//! Drop-in Rust `extern \"C\"` declarations for `libnoble_verified.so`.\n\n",
                    "pub const NOBLE_FFI_PACK_SCHEMA: &str = \"{SCHEMA}\";\n",
                    "pub const NOBLE_FFI_PACK_KERNEL_COUNT: usize = {COUNT};\n\n",
                    "#[link(name = \"noble_verified\")]\n",
                    "extern \"C\" {\n",
                ),
                footer: "}\n",
            },
            Self::Python => BindingLangTemplate {
                header: concat!(
                    "\"\"\"Generated by `noble export-ffi` (schema: noble-stdlib-ffi-pack/v1).\n",
                    "Drop-in Python ctypes bindings for libnoble_verified.so.\n",
                    "\"\"\"\n\n",
                    "import ctypes\n",
                    "from pathlib import Path\n\n",
                    "NOBLE_FFI_PACK_SCHEMA = \"{SCHEMA}\"\n",
                    "DEFAULT_LIB_PATH = Path(__file__).resolve().parent / \"{SO}\"\n\n",
                    "def load_library(path=None):\n",
                    "    lib_path = str(DEFAULT_LIB_PATH if path is None else Path(path))\n",
                    "    lib = ctypes.CDLL(lib_path)\n",
                ),
                footer: "    return lib\n",
            },
            Self::Js => BindingLangTemplate {
                header: concat!(
                    "// Generated by `noble export-ffi` (schema: noble-stdlib-ffi-pack/v1).\n",
                    "// Drop-in Bun FFI bindings for libnoble_verified.so.\n\n",
                    "import { dlopen, FFIType } from \"bun:ffi\";\n",
                    "import { fileURLToPath } from \"node:url\";\n\n",
                    "export const NOBLE_FFI_PACK_SCHEMA = \"{SCHEMA}\";\n",
                    "export const DEFAULT_LIB_PATH = fileURLToPath(new URL(\"./{SO}\", import.meta.url));\n\n",
                    "export function loadNobleVerified(libPath = DEFAULT_LIB_PATH) {\n",
                    "  return dlopen(libPath, {\n",
                ),
                footer: "  }).symbols;\n}\n",
            },
        }
    }
}

fn render_ffi_binding_doc(lang: FfiBindingLang, records: &[FfiPackKernelRecord]) -> String {
    let tpl = lang.template();
    let count = records.len().to_string();
    let mut out = tpl
        .header
        .replace("{SCHEMA}", FFI_PACK_SCHEMA_V1)
        .replace("{SO}", FFI_PACK_SO_FILENAME)
        .replace("{COUNT}", &count);

    for rec in records {
        if let Ok(id) = StdlibFfiKernelId::parse_name(&rec.name) {
            match lang {
                FfiBindingLang::C => {
                    let _ = writeln!(
                        out,
                        "/* {} | tier={} | isa={} | bytes={} | blake3={} */",
                        id.c_doc(),
                        rec.verification_tier,
                        rec.isa_required,
                        rec.byte_len,
                        rec.artifact_blake3
                    );
                    let _ = writeln!(out, "{}\n", id.c_prototype());
                }
                FfiBindingLang::Rust => {
                    let _ = writeln!(
                        out,
                        "    /// {} (tier={}, isa={}, artifact_blake3={})",
                        id.c_doc(),
                        rec.verification_tier,
                        rec.isa_required,
                        rec.artifact_blake3
                    );
                    let _ = writeln!(out, "{}", id.rust_extern_decl());
                }
                FfiBindingLang::Python => {
                    let sym = id.symbol();
                    let _ = writeln!(
                        out,
                        "    lib.{sym}.argtypes = {}",
                        id.python_argtypes_tuple()
                    );
                    let _ = writeln!(out, "    lib.{sym}.restype = ctypes.c_int64");
                }
                FfiBindingLang::Js => {
                    let sym = id.symbol();
                    let _ = writeln!(
                        out,
                        "    {sym}: {{ args: {}, returns: FFIType.i64 }},",
                        id.js_ffi_args_list()
                    );
                }
            }
        }
    }

    out.push_str(tpl.footer);
    out
}

fn write_binding_record(
    out_dir: &Path,
    filename: &str,
    contents: &str,
) -> Result<FfiPackBindingRecord, FfiPackError> {
    let rel = validate_safe_rel_path(filename, "binding filename")?;
    let path = out_dir.join(rel);
    let bytes = contents.as_bytes();
    write_regular_file_atomic_nofollow(&path, bytes)?;
    Ok(FfiPackBindingRecord {
        filename: filename.to_string(),
        byte_len: bytes.len() as u64,
        blake3: encode_hex(blake3::hash(bytes).as_bytes()),
    })
}

fn update_hasher_binding(h: &mut blake3::Hasher, rec: &FfiPackBindingRecord) {
    let FfiPackBindingRecord {
        filename,
        byte_len,
        blake3,
    } = rec;
    hash_length_prefixed(h, filename.as_bytes());
    h.update(&byte_len.to_le_bytes());
    hash_length_prefixed(h, blake3.as_bytes());
}

fn update_hasher_kernel(h: &mut blake3::Hasher, rec: &FfiPackKernelRecord) {
    let FfiPackKernelRecord {
        name,
        symbol,
        bin_rel_path,
        source_rel_path,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        byte_len,
        stack_bound_bytes,
        isa_required,
        verification_tier,
        proof_module,
        residual_assumptions,
    } = rec;
    hash_length_prefixed(h, name.as_bytes());
    hash_length_prefixed(h, symbol.as_bytes());
    hash_length_prefixed(h, bin_rel_path.as_bytes());
    hash_length_prefixed(h, source_rel_path.as_bytes());
    hash_length_prefixed(h, spec_id.as_bytes());
    hash_length_prefixed(h, contract_id.as_bytes());
    hash_length_prefixed(h, abi_id.as_bytes());
    hash_length_prefixed(h, artifact_blake3.as_bytes());
    h.update(&byte_len.to_le_bytes());
    h.update(&stack_bound_bytes.to_le_bytes());
    hash_length_prefixed(h, isa_required.as_bytes());
    hash_length_prefixed(h, verification_tier.as_bytes());
    match proof_module {
        Some(m) => {
            h.update(&[1u8]);
            hash_length_prefixed(h, m.as_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&(residual_assumptions.len() as u64).to_le_bytes());
    for item in residual_assumptions {
        hash_length_prefixed(h, item.as_bytes());
    }
}

/// Compute the deterministic domain-separated BLAKE3 digest covering every field of
/// [`FfiPackManifest`] except `manifest_content_blake3` itself (exhaustive destructuring,
/// zero `..` wildcards).
pub fn compute_manifest_content_blake3(manifest: &FfiPackManifest) -> String {
    let FfiPackManifest {
        schema,
        producer_trust_role,
        independent_kernel_verified,
        admitted,
        notice,
        so_filename,
        so_byte_len,
        so_blake3,
        bindings,
        kernels,
        manifest_content_blake3: _self_digest,
    } = manifest;

    let FfiPackBindings {
        header,
        rust,
        python,
        js,
    } = bindings;

    let mut h = blake3::Hasher::new();
    h.update(MANIFEST_DIGEST_DOMAIN);
    hash_length_prefixed(&mut h, schema.as_bytes());
    hash_length_prefixed(&mut h, producer_trust_role.as_bytes());
    h.update(&[u8::from(*independent_kernel_verified)]);
    h.update(&[u8::from(*admitted)]);
    hash_length_prefixed(&mut h, notice.as_bytes());
    hash_length_prefixed(&mut h, so_filename.as_bytes());
    h.update(&so_byte_len.to_le_bytes());
    hash_length_prefixed(&mut h, so_blake3.as_bytes());
    update_hasher_binding(&mut h, header);
    update_hasher_binding(&mut h, rust);
    update_hasher_binding(&mut h, python);
    update_hasher_binding(&mut h, js);
    h.update(&(kernels.len() as u64).to_le_bytes());
    for k in kernels {
        update_hasher_kernel(&mut h, k);
    }
    encode_hex(h.finalize().as_bytes())
}

/// Export the drop-in stdlib FFI library pack into `config.out_dir`.
pub fn export_ffi_pack(config: &FfiPackConfig) -> Result<FfiPackExportResult, FfiPackError> {
    let FfiPackConfig { out_dir, kernels } = config;
    if kernels.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_EMPTY_SELECTION,
            "FfiPackConfig.kernels must contain at least one kernel",
        ));
    }
    let mut seen = BTreeSet::new();
    for &k in kernels {
        require_unique(&mut seen, k, "kernel", k.name(), "FfiPackConfig")?;
    }

    let compiler = probe_c_compiler()?;

    ensure_dir_no_symlinks(out_dir)?;
    let kernels_dir = out_dir.join("kernels");
    ensure_dir_no_symlinks(&kernels_dir)?;

    let mut emitted = Vec::with_capacity(kernels.len());
    let mut records = Vec::with_capacity(kernels.len());

    for &id in kernels {
        let k = emit_kernel_bytes(id)?;
        let bin_rel_path = format!("kernels/{}.bin", id.name());
        let bin_abs_path = out_dir.join(&bin_rel_path);
        write_regular_file_atomic_nofollow(&bin_abs_path, &k.text_bytes)?;

        let (spec_id, contract_id, abi_id, artifact_blake3) =
            compute_kernel_four_layer_ids(id, &k.isa_required, k.stack_bound_bytes, &k.text_bytes);

        records.push(FfiPackKernelRecord {
            name: id.name().to_string(),
            symbol: id.symbol().to_string(),
            bin_rel_path,
            source_rel_path: id.source_rel_path().to_string(),
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            byte_len: k.text_bytes.len() as u64,
            stack_bound_bytes: k.stack_bound_bytes,
            isa_required: k.isa_required.clone(),
            verification_tier: id.verification_tier().as_str().to_string(),
            proof_module: id.proof_module().map(str::to_string),
            residual_assumptions: kernel_residual_assumptions(id, &k.isa_required),
        });
        emitted.push(k);
    }

    let (_so_path, so_bytes) = build_shared_library(&compiler, out_dir, &emitted)?;
    let so_blake3 = encode_hex(blake3::hash(&so_bytes).as_bytes());

    let bindings = FfiPackBindings {
        header: write_binding_record(
            out_dir,
            FFI_PACK_HEADER_FILENAME,
            &render_ffi_binding_doc(FfiBindingLang::C, &records),
        )?,
        rust: write_binding_record(
            out_dir,
            FFI_PACK_RUST_FILENAME,
            &render_ffi_binding_doc(FfiBindingLang::Rust, &records),
        )?,
        python: write_binding_record(
            out_dir,
            FFI_PACK_PYTHON_FILENAME,
            &render_ffi_binding_doc(FfiBindingLang::Python, &records),
        )?,
        js: write_binding_record(
            out_dir,
            FFI_PACK_JS_FILENAME,
            &render_ffi_binding_doc(FfiBindingLang::Js, &records),
        )?,
    };

    let mut manifest = FfiPackManifest {
        schema: FFI_PACK_SCHEMA_V1.to_string(),
        producer_trust_role: FFI_PACK_PRODUCER_TRUST_ROLE.to_string(),
        independent_kernel_verified: false,
        admitted: false,
        notice: concat!(
            "Drop-in FFI bundle emitted by untrusted noble-tools. T1_NATIVE_BYTES leaves ",
            "have pure Lean 4.35 byte proofs in verification/gpu-lower/proofs/; ",
            "COMPILED_STDLIB_UNPROVED kernels are compiled from pure .nssa without ",
            "standalone Lean byte proofs. Packaging does NOT replay proofs or admit execution."
        )
        .to_string(),
        so_filename: FFI_PACK_SO_FILENAME.to_string(),
        so_byte_len: so_bytes.len() as u64,
        so_blake3,
        bindings,
        kernels: records,
        manifest_content_blake3: String::new(),
    };
    manifest.manifest_content_blake3 = compute_manifest_content_blake3(&manifest);

    let manifest_json = serde_json::to_string_pretty(&manifest).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed serializing manifest.json: {e}"),
        )
    })?;
    let manifest_path = out_dir.join(FFI_PACK_MANIFEST_FILENAME);
    write_regular_file_atomic_nofollow(&manifest_path, format!("{manifest_json}\n").as_bytes())?;

    Ok(FfiPackExportResult {
        out_dir: out_dir.clone(),
        compiler_used: compiler,
        manifest,
    })
}

fn validate_safe_rel_path(rel: &str, label: &str) -> Result<PathBuf, FfiPackError> {
    if rel.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            format!("{label} path must be non-empty"),
        ));
    }
    let p = Path::new(rel);
    if p.is_absolute() {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            format!("{label} path `{rel}` must be relative"),
        ));
    }
    for comp in p.components() {
        match comp {
            Component::Normal(_) => {}
            Component::CurDir
            | Component::ParentDir
            | Component::RootDir
            | Component::Prefix(_) => {
                return Err(FfiPackError::new(
                    E_FFI_PACK_PATH_TRAVERSAL,
                    format!("{label} path `{rel}` contains forbidden path component"),
                ));
            }
        }
    }
    Ok(p.to_path_buf())
}

fn ensure_dir_no_symlinks(dir: &Path) -> Result<(), FfiPackError> {
    if dir.as_os_str().is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            "directory path must not be empty",
        ));
    }
    if dir.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            format!("directory `{}` must not contain `..`", dir.display()),
        ));
    }
    reject_symlink_in_path(dir, true).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("directory `{}` failed symlink check: {e}", dir.display()),
        )
    })?;
    fs::create_dir_all(dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed creating directory `{}`: {e}", dir.display()),
        )
    })?;
    verify_existing_dir_no_symlinks(dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "directory `{}` failed post-create symlink audit: {e}",
                dir.display()
            ),
        )
    })
}

fn write_regular_file_atomic_nofollow(path: &Path, bytes: &[u8]) -> Result<(), FfiPackError> {
    if path.as_os_str().is_empty() || path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            format!(
                "write target `{}` is empty or contains `..`",
                path.display()
            ),
        ));
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_PATH_TRAVERSAL,
                format!("write target `{}` has no parent directory", path.display()),
            )
        })?;
    ensure_dir_no_symlinks(parent)?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        reject_symlink(&meta, "write target", path)?;
        if !meta.is_file() {
            return Err(FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "write target `{}` exists and is not a regular file",
                    path.display()
                ),
            ));
        }
    }
    let tmp_path = write_unique_nofollow_file(parent, ".noble_atomic", "tmp", bytes)?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            let _ = fs::remove_file(&tmp_path);
            return Err(FfiPackError::new(
                E_FFI_PACK_SYMLINK_FORBIDDEN,
                format!("write target `{}` became a symlink", path.display()),
            ));
        }
    }
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed atomically replacing `{}`: {e}", path.display()),
        ));
    }
    Ok(())
}

fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, FfiPackError> {
    reject_symlink_in_path(path, false).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("{label} `{}` symlink forbidden: {e}", path.display()),
        )
    })?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(o_nofollow_flag());
    }
    let file = opts.open(path).map_err(|e| {
        let code = if e.raw_os_error() == Some(40) || e.raw_os_error() == Some(62) {
            E_FFI_PACK_SYMLINK_FORBIDDEN
        } else {
            E_FFI_PACK_IO
        };
        FfiPackError::new(
            code,
            format!("failed opening {label} `{}`: {e}", path.display()),
        )
    })?;
    let meta = file.metadata().map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed fstat for {label} `{}`: {e}", path.display()),
        )
    })?;
    if !meta.is_file() {
        return Err(FfiPackError::new(
            E_FFI_PACK_IO,
            format!("{label} `{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "{label} `{}` exceeds max allowed size ({} > {max_bytes})",
                path.display(),
                meta.len()
            ),
        ));
    }
    let mut out = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut out)
        .map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!("failed reading {label} `{}`: {e}", path.display()),
            )
        })?;
    if (out.len() as u64) > max_bytes {
        return Err(FfiPackError::new(
            E_FFI_PACK_IO,
            format!("{label} `{}` grew past max allowed size", path.display()),
        ));
    }
    Ok(out)
}

fn validate_lower_hex32(raw: &str, label: &str) -> Result<(), FfiPackError> {
    let is_lower_hex = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    if raw.len() != 64 || !raw.bytes().all(is_lower_hex) {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("{label} must be 64 lowercase hex characters"),
        ));
    }
    decode_hex32_strict(raw).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("invalid 32-byte hex digest for {label}: {e}"),
        )
    })?;
    Ok(())
}

fn verify_binding_file(
    dir: &Path,
    label: &str,
    rec: &FfiPackBindingRecord,
) -> Result<(), FfiPackError> {
    let FfiPackBindingRecord {
        filename,
        byte_len,
        blake3,
    } = rec;
    validate_lower_hex32(blake3, label)?;
    let rel = validate_safe_rel_path(filename, label)?;
    let bytes = read_regular_file_bounded(&dir.join(rel), MAX_PACK_FILE_BYTES, label)?;
    verify_bytes_len_and_digest(
        &bytes,
        *byte_len,
        blake3,
        E_FFI_PACK_BINDING_DIGEST_MISMATCH,
        &format!("binding `{filename}` byte length mismatch"),
        &format!("binding `{filename}` BLAKE3 mismatch"),
    )
}

/// Strict fail-closed verifier for an exported stdlib FFI pack directory.
///
/// Re-hashes `manifest.json` self-digest, `libnoble_verified.so`, every `kernels/<name>.bin`,
/// verifies every kernel's exact machine-code bytes appear verbatim inside `libnoble_verified.so`,
/// and verifies all generated binding files. Uses exhaustive struct destructuring (zero `..`).
pub fn verify_ffi_pack(dir: &Path) -> Result<FfiPackVerifyReport, FfiPackError> {
    let dir_meta = fs::symlink_metadata(dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed reading FFI pack directory `{}`: {e}", dir.display()),
        )
    })?;
    reject_symlink(&dir_meta, "FFI pack directory", dir)?;
    if !dir_meta.is_dir() {
        return Err(FfiPackError::new(
            E_FFI_PACK_IO,
            format!("FFI pack path `{}` is not a directory", dir.display()),
        ));
    }

    let manifest_bytes = read_regular_file_bounded(
        &dir.join(FFI_PACK_MANIFEST_FILENAME),
        MAX_MANIFEST_BYTES,
        FFI_PACK_MANIFEST_FILENAME,
    )?;
    let manifest_str = std::str::from_utf8(&manifest_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("manifest.json is not valid UTF-8: {e}"),
        )
    })?;
    reject_duplicate_json_keys(
        manifest_str,
        E_FFI_PACK_INVALID_MANIFEST,
        E_FFI_PACK_INVALID_MANIFEST,
    )
    .map_err(|(code, msg)| FfiPackError::new(code, msg))?;

    let manifest: FfiPackManifest = serde_json::from_str(manifest_str).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("manifest.json failed strict schema deserialization: {e}"),
        )
    })?;

    let expected_manifest_b3 = compute_manifest_content_blake3(&manifest);

    let FfiPackManifest {
        schema,
        producer_trust_role,
        independent_kernel_verified,
        admitted,
        notice,
        so_filename,
        so_byte_len,
        so_blake3,
        bindings,
        kernels,
        manifest_content_blake3,
    } = manifest;

    if schema != FFI_PACK_SCHEMA_V1 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            format!("expected schema `{FFI_PACK_SCHEMA_V1}`, got `{schema}`"),
        ));
    }
    if producer_trust_role != FFI_PACK_PRODUCER_TRUST_ROLE {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("unexpected producer_trust_role `{producer_trust_role}`"),
        ));
    }
    if independent_kernel_verified || admitted {
        return Err(FfiPackError::new(
            E_FFI_PACK_FORGED_ADMISSION,
            "manifest must NOT claim independent_kernel_verified or execution admission",
        ));
    }
    if notice.trim().is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "manifest notice must be non-empty",
        ));
    }

    validate_lower_hex32(&manifest_content_blake3, "manifest_content_blake3")?;
    check_digest_eq(
        &manifest_content_blake3,
        &expected_manifest_b3,
        E_FFI_PACK_MANIFEST_DIGEST_MISMATCH,
        "manifest_content_blake3 mismatch",
    )?;

    validate_lower_hex32(&so_blake3, "so_blake3")?;
    let so_rel = validate_safe_rel_path(&so_filename, "so_filename")?;
    let so_bytes = read_regular_file_bounded(&dir.join(so_rel), MAX_PACK_FILE_BYTES, &so_filename)?;
    verify_bytes_len_and_digest(
        &so_bytes,
        so_byte_len,
        &so_blake3,
        E_FFI_PACK_SO_DIGEST_MISMATCH,
        &format!("`{so_filename}` length mismatch"),
        &format!("`{so_filename}` BLAKE3 mismatch"),
    )?;

    let FfiPackBindings {
        header,
        rust,
        python,
        js,
    } = bindings;
    verify_binding_file(dir, "bindings.header", &header)?;
    verify_binding_file(dir, "bindings.rust", &rust)?;
    verify_binding_file(dir, "bindings.python", &python)?;
    verify_binding_file(dir, "bindings.js", &js)?;

    if kernels.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_EMPTY_SELECTION,
            "manifest must contain at least one kernel entry",
        ));
    }

    let mut seen_ids = BTreeSet::new();
    let mut seen_symbols = BTreeSet::new();
    let mut expected_so_syms: Vec<(String, Vec<u8>)> = Vec::with_capacity(kernels.len());

    for rec in &kernels {
        let FfiPackKernelRecord {
            name,
            symbol,
            bin_rel_path,
            source_rel_path,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            byte_len,
            stack_bound_bytes,
            isa_required,
            verification_tier,
            proof_module,
            residual_assumptions,
        } = rec;

        let id = StdlibFfiKernelId::parse_name(name)?;
        require_unique(&mut seen_ids, id, "kernel", name, "manifest")?;
        if symbol != id.symbol() {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!(
                    "kernel `{name}` symbol mismatch: expected `{}`, got `{symbol}`",
                    id.symbol()
                ),
            ));
        }
        require_unique(
            &mut seen_symbols,
            symbol.clone(),
            "symbol",
            symbol,
            "manifest",
        )?;
        if source_rel_path != id.source_rel_path() {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!(
                    "kernel `{name}` source_rel_path mismatch: expected `{}`, got `{source_rel_path}`",
                    id.source_rel_path()
                ),
            ));
        }

        let parsed_tier = VerificationTier::parse_str(verification_tier)?;
        if parsed_tier != id.verification_tier() {
            return Err(FfiPackError::new(
                E_FFI_PACK_FORGED_ADMISSION,
                format!(
                    "kernel `{name}` claimed verification_tier `{verification_tier}`, expected `{}`",
                    id.verification_tier().as_str()
                ),
            ));
        }
        if proof_module.as_deref() != id.proof_module() {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("kernel `{name}` proof_module mismatch"),
            ));
        }
        if isa_required.trim().is_empty() || residual_assumptions.is_empty() {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!(
                    "kernel `{name}` must declare non-empty isa_required and residual_assumptions"
                ),
            ));
        }

        validate_lower_hex32(spec_id, "spec_id")?;
        validate_lower_hex32(contract_id, "contract_id")?;
        validate_lower_hex32(abi_id, "abi_id")?;
        validate_lower_hex32(artifact_blake3, "artifact_blake3")?;

        let bin_rel = validate_safe_rel_path(bin_rel_path, "bin_rel_path")?;
        let blob_bytes =
            read_regular_file_bounded(&dir.join(bin_rel), MAX_PACK_FILE_BYTES, bin_rel_path)?;
        if blob_bytes.is_empty() {
            return Err(FfiPackError::new(
                E_FFI_PACK_BLOB_DIGEST_MISMATCH,
                format!(
                    "kernel blob `{bin_rel_path}` byte_len mismatch: expected {byte_len}, got 0"
                ),
            ));
        }
        verify_bytes_len_and_digest(
            &blob_bytes,
            *byte_len,
            artifact_blake3,
            E_FFI_PACK_BLOB_DIGEST_MISMATCH,
            &format!("kernel blob `{bin_rel_path}` byte_len mismatch"),
            &format!("kernel blob `{bin_rel_path}` BLAKE3 mismatch"),
        )?;

        let (exp_spec_id, exp_contract_id, exp_abi_id, _) =
            compute_kernel_four_layer_ids(id, isa_required, *stack_bound_bytes, &blob_bytes);
        if *spec_id != exp_spec_id || *contract_id != exp_contract_id || *abi_id != exp_abi_id {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("kernel `{name}` 4-layer identity binding mismatch"),
            ));
        }

        expected_so_syms.push((symbol.clone(), blob_bytes));
    }

    let expected_so_refs: Vec<(&str, &[u8])> = expected_so_syms
        .iter()
        .map(|(sym, bytes)| (sym.as_str(), bytes.as_slice()))
        .collect();
    verify_elf64_so_exported_symbols(&so_bytes, &expected_so_refs)?;

    Ok(FfiPackVerifyReport {
        schema,
        integrity_verified: true,
        independent_kernel_verified: false,
        admitted: false,
        kernel_count: kernels.len(),
        so_byte_len,
        so_blake3,
        manifest_content_blake3,
    })
}

/// Zero-dependency strict JSON duplicate-key scanner (enforces unique keys at every object depth).
///
/// Returns `Err((err_code, message))` using `duplicate_key_code` for duplicate object keys and
/// `invalid_json_code` for any syntax, escape, or nesting error.
pub fn reject_duplicate_json_keys(
    input: &str,
    invalid_json_code: &'static str,
    duplicate_key_code: &'static str,
) -> Result<(), (&'static str, String)> {
    struct Scanner<'a> {
        bytes: &'a [u8],
        pos: usize,
        invalid_json_code: &'static str,
        duplicate_key_code: &'static str,
    }

    impl<'a> Scanner<'a> {
        fn invalid(&self, msg: impl Into<String>) -> (&'static str, String) {
            (self.invalid_json_code, msg.into())
        }

        fn advance_while(&mut self, pred: impl Fn(u8) -> bool) {
            while self.bytes.get(self.pos).copied().is_some_and(&pred) {
                self.pos += 1;
            }
        }

        fn skip_ws(&mut self) {
            self.advance_while(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'));
        }

        fn consume_if(&mut self, expected: u8) -> bool {
            if self.bytes.get(self.pos) == Some(&expected) {
                self.pos += 1;
                true
            } else {
                false
            }
        }

        fn expect_byte(&mut self, expected: u8, msg: &str) -> Result<(), (&'static str, String)> {
            if self.consume_if(expected) {
                Ok(())
            } else {
                Err(self.invalid(msg))
            }
        }

        fn scan_delimited_next(
            &mut self,
            close: u8,
            err_msg: &str,
        ) -> Result<bool, (&'static str, String)> {
            self.skip_ws();
            if self.consume_if(b',') {
                Ok(false)
            } else if self.consume_if(close) {
                Ok(true)
            } else {
                Err(self.invalid(err_msg))
            }
        }

        fn parse_string(&mut self) -> Result<String, (&'static str, String)> {
            self.expect_byte(b'"', "expected JSON string")?;
            let mut out = String::new();
            while let Some(&b) = self.bytes.get(self.pos) {
                self.pos += 1;
                match b {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = *self
                            .bytes
                            .get(self.pos)
                            .ok_or_else(|| self.invalid("unterminated escape"))?;
                        self.pos += 1;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'b' => out.push('\u{0008}'),
                            b'f' => out.push('\u{000C}'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            b'u' => {
                                let end = self.pos.saturating_add(4);
                                let hex_slice = self
                                    .bytes
                                    .get(self.pos..end)
                                    .ok_or_else(|| self.invalid("truncated \\u escape"))?;
                                self.pos = end;
                                if !hex_slice.iter().all(u8::is_ascii_hexdigit) {
                                    return Err(self.invalid("invalid \\u hex escape"));
                                }
                                let hex_str = std::str::from_utf8(hex_slice)
                                    .map_err(|_| self.invalid("non-ASCII \\u escape"))?;
                                let code = u32::from_str_radix(hex_str, 16)
                                    .map_err(|_| self.invalid("invalid \\u hex escape"))?;
                                let ch = char::from_u32(code).ok_or_else(|| {
                                    self.invalid("invalid unicode scalar in \\u escape")
                                })?;
                                out.push(ch);
                            }
                            _ => return Err(self.invalid("unsupported JSON escape")),
                        }
                    }
                    c if c < 0x20 => {
                        return Err(self.invalid("unescaped control character in JSON string"));
                    }
                    first => {
                        if first.is_ascii() {
                            out.push(first as char);
                        } else {
                            let start = self.pos - 1;
                            let mut end = self.pos;
                            while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                                end += 1;
                            }
                            let s = std::str::from_utf8(&self.bytes[start..end])
                                .map_err(|_| self.invalid("invalid UTF-8"))?;
                            out.push_str(s);
                            self.pos = end;
                        }
                    }
                }
            }
            Err(self.invalid("unterminated JSON string"))
        }

        fn scan_value(&mut self, depth: usize) -> Result<(), (&'static str, String)> {
            if depth > MAX_JSON_SCAN_DEPTH {
                return Err(self.invalid("JSON nesting depth exceeded"));
            }
            self.skip_ws();
            let &b = self
                .bytes
                .get(self.pos)
                .ok_or_else(|| self.invalid("unexpected EOF in JSON"))?;
            match b {
                b'{' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.consume_if(b'}') {
                        return Ok(());
                    }
                    let mut seen = BTreeSet::new();
                    loop {
                        self.skip_ws();
                        let key = self.parse_string()?;
                        if !seen.insert(key.clone()) {
                            return Err((
                                self.duplicate_key_code,
                                format!("duplicate JSON key `{key}`"),
                            ));
                        }
                        self.skip_ws();
                        self.expect_byte(b':', "expected `:` after JSON key")?;
                        self.scan_value(depth + 1)?;
                        if self.scan_delimited_next(b'}', "expected `,` or `}` in JSON object")? {
                            return Ok(());
                        }
                    }
                }
                b'[' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.consume_if(b']') {
                        return Ok(());
                    }
                    loop {
                        self.scan_value(depth + 1)?;
                        if self.scan_delimited_next(b']', "expected `,` or `]` in JSON array")? {
                            return Ok(());
                        }
                    }
                }
                b'"' => {
                    let _ = self.parse_string()?;
                    Ok(())
                }
                b't' => self.expect_lit(b"true"),
                b'f' => self.expect_lit(b"false"),
                b'n' => self.expect_lit(b"null"),
                b'-' | b'0'..=b'9' => {
                    self.advance_while(|nb| {
                        matches!(nb, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                    });
                    Ok(())
                }
                _ => Err(self.invalid(format!("unexpected JSON token byte 0x{b:02x}"))),
            }
        }

        fn expect_lit(&mut self, lit: &[u8]) -> Result<(), (&'static str, String)> {
            let end = self.pos.saturating_add(lit.len());
            if self.bytes.get(self.pos..end) == Some(lit) {
                self.pos = end;
                Ok(())
            } else {
                Err(self.invalid("unexpected JSON literal"))
            }
        }
    }

    let mut scanner = Scanner {
        bytes: input.as_bytes(),
        pos: 0,
        invalid_json_code,
        duplicate_key_code,
    };
    scanner.scan_value(0)?;
    scanner.skip_ws();
    if scanner.pos != scanner.bytes.len() {
        return Err(scanner.invalid("trailing bytes after JSON document"));
    }
    Ok(())
}

// ============================================================================
// Track 6: Drop-In Keyless Multi-ISA `.npkg` v3 FFI Manifests + ISO C89
//          `stage0_cic.c` vs Verus-Rust `NoStdLeanKernel` Cross-Check
// ============================================================================

/// Closed enum of canonical drop-in multi-ISA `.npkg` v3 FFI packages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DropinFfiPackageName {
    NobleCrypto,
    NobleParse,
    NobleJson,
    NobleSql,
}

impl DropinFfiPackageName {
    /// Canonical ordered list of all drop-in multi-ISA FFI packages.
    pub const ALL: [Self; 4] = [
        Self::NobleCrypto,
        Self::NobleParse,
        Self::NobleJson,
        Self::NobleSql,
    ];

    /// Canonical lowercase package slug.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NobleCrypto => "noble-crypto",
            Self::NobleParse => "noble-parse",
            Self::NobleJson => "noble-json",
            Self::NobleSql => "noble-sql",
        }
    }

    /// Parse a canonical drop-in FFI package name fail-closed.
    pub fn parse_name(raw: &str) -> Result<Self, FfiPackError> {
        match raw.trim() {
            "noble-crypto" => Ok(Self::NobleCrypto),
            "noble-parse" => Ok(Self::NobleParse),
            "noble-json" => Ok(Self::NobleJson),
            "noble-sql" => Ok(Self::NobleSql),
            other => Err(FfiPackError::new(
                E_FFI_PACK_UNKNOWN_PACKAGE,
                format!(
                    "unknown drop-in FFI package `{other}`; expected one of: \
                     noble-crypto, noble-parse, noble-json, noble-sql"
                ),
            )),
        }
    }
}

/// Per-ISA slice entry in a `noble-dropin-ffi-pack/v1` manifest.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct DropinKeylessFfiSliceRecord {
    pub isa: String,
    pub isa_profile: String,
    pub offset: u64,
    pub byte_len: u64,
    pub artifact_blake3: String,
    pub symbol_count: usize,
}

/// Per-symbol proof-table entry in a `noble-dropin-ffi-pack/v1` manifest.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct DropinKeylessFfiSymbolRecord {
    pub name: String,
    pub isa_profile: String,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub target_root: String,
    pub artifact_blake3: String,
    pub nld1_blake3: String,
}

/// Canonical keyless BLAKE3-pinned `noble-dropin-ffi-pack/v1` manifest for a fat multi-ISA
/// `.npkg` v3 FFI bundle (`execution_admitted` is structurally pinned to `false`).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct DropinKeylessFfiManifest {
    pub schema: String,
    pub package_name: String,
    pub npkg_v3_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub expected_exec_text_blake3: String,
    pub expected_artifact_blake3: String,
    pub proof_table_blake3: String,
    pub is_fat_multi_isa: bool,
    pub isa_slices: Vec<DropinKeylessFfiSliceRecord>,
    pub symbols: Vec<DropinKeylessFfiSymbolRecord>,
    pub consumer_verify_command: String,
    pub stage0_c89_crosscheck_supported: bool,
    pub execution_admitted: bool,
    pub manifest_content_blake3: String,
}

const fn short_isa_family(profile: NpkgCoreIsaProfile) -> &'static str {
    match profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Baseline => "x86_64",
        NpkgCoreIsaProfile::Aarch64Neon => "aarch64",
        NpkgCoreIsaProfile::Riscv64 => "riscv64",
        NpkgCoreIsaProfile::Wasm32 => "wasm32",
    }
}

fn update_hasher_dropin_slice(h: &mut blake3::Hasher, rec: &DropinKeylessFfiSliceRecord) {
    let DropinKeylessFfiSliceRecord {
        isa,
        isa_profile,
        offset,
        byte_len,
        artifact_blake3,
        symbol_count,
    } = rec;
    hash_length_prefixed(h, isa.as_bytes());
    hash_length_prefixed(h, isa_profile.as_bytes());
    h.update(&offset.to_le_bytes());
    h.update(&byte_len.to_le_bytes());
    hash_length_prefixed(h, artifact_blake3.as_bytes());
    h.update(&(*symbol_count as u64).to_le_bytes());
}

fn update_hasher_dropin_symbol(h: &mut blake3::Hasher, rec: &DropinKeylessFfiSymbolRecord) {
    let DropinKeylessFfiSymbolRecord {
        name,
        isa_profile,
        exec_offset,
        size_bytes,
        stack_bound_bytes,
        target_root,
        artifact_blake3,
        nld1_blake3,
    } = rec;
    hash_length_prefixed(h, name.as_bytes());
    hash_length_prefixed(h, isa_profile.as_bytes());
    h.update(&exec_offset.to_le_bytes());
    h.update(&size_bytes.to_le_bytes());
    h.update(&stack_bound_bytes.to_le_bytes());
    hash_length_prefixed(h, target_root.as_bytes());
    hash_length_prefixed(h, artifact_blake3.as_bytes());
    hash_length_prefixed(h, nld1_blake3.as_bytes());
}

/// Compute the deterministic domain-separated BLAKE3 digest covering every field of
/// [`DropinKeylessFfiManifest`] except `manifest_content_blake3` itself (exhaustive destructuring,
/// zero `..` wildcards).
pub fn compute_dropin_manifest_content_blake3(manifest: &DropinKeylessFfiManifest) -> String {
    let DropinKeylessFfiManifest {
        schema,
        package_name,
        npkg_v3_blake3,
        spec_id,
        contract_id,
        abi_id,
        expected_exec_text_blake3,
        expected_artifact_blake3,
        proof_table_blake3,
        is_fat_multi_isa,
        isa_slices,
        symbols,
        consumer_verify_command,
        stage0_c89_crosscheck_supported,
        execution_admitted,
        manifest_content_blake3: _self_digest,
    } = manifest;

    let mut h = blake3::Hasher::new();
    h.update(DROPIN_MANIFEST_DIGEST_DOMAIN);
    hash_length_prefixed(&mut h, schema.as_bytes());
    hash_length_prefixed(&mut h, package_name.as_bytes());
    hash_length_prefixed(&mut h, npkg_v3_blake3.as_bytes());
    hash_length_prefixed(&mut h, spec_id.as_bytes());
    hash_length_prefixed(&mut h, contract_id.as_bytes());
    hash_length_prefixed(&mut h, abi_id.as_bytes());
    hash_length_prefixed(&mut h, expected_exec_text_blake3.as_bytes());
    hash_length_prefixed(&mut h, expected_artifact_blake3.as_bytes());
    hash_length_prefixed(&mut h, proof_table_blake3.as_bytes());
    h.update(&[u8::from(*is_fat_multi_isa)]);
    h.update(&(isa_slices.len() as u64).to_le_bytes());
    for slice in isa_slices {
        update_hasher_dropin_slice(&mut h, slice);
    }
    h.update(&(symbols.len() as u64).to_le_bytes());
    for sym in symbols {
        update_hasher_dropin_symbol(&mut h, sym);
    }
    hash_length_prefixed(&mut h, consumer_verify_command.as_bytes());
    h.update(&[u8::from(*stage0_c89_crosscheck_supported)]);
    h.update(&[u8::from(*execution_admitted)]);
    encode_hex(h.finalize().as_bytes())
}

fn collect_dropin_isa_slices(view: &NpkgV3StructuralView<'_>) -> Vec<DropinKeylessFfiSliceRecord> {
    let mut sym_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    for pe in view.proof_entries() {
        let key = pe.isa_profile().as_str();
        let entry = sym_counts.entry(key).or_insert(0);
        *entry = entry.saturating_add(1);
    }
    if view.is_fat_multi_isa() {
        return view
            .fat_slices()
            .iter()
            .map(|sl| {
                let profile = sl.isa_profile();
                let count = sym_counts.get(profile.as_str()).copied().unwrap_or(0);
                DropinKeylessFfiSliceRecord {
                    isa: short_isa_family(profile).to_string(),
                    isa_profile: profile.as_str().to_string(),
                    offset: sl.payload_offset(),
                    byte_len: sl.payload_size_bytes(),
                    artifact_blake3: encode_hex(sl.artifact_blake3()),
                    symbol_count: count,
                }
            })
            .collect();
    }
    let mut single_slices = Vec::new();
    if let Some(first_pe) = view.proof_entries().first() {
        let profile = first_pe.isa_profile();
        single_slices.push(DropinKeylessFfiSliceRecord {
            isa: short_isa_family(profile).to_string(),
            isa_profile: profile.as_str().to_string(),
            offset: view.payload_off(),
            byte_len: view.payload_len(),
            artifact_blake3: encode_hex(view.artifact_blake3()),
            symbol_count: view.proof_entries().len(),
        });
    }
    single_slices
}

fn collect_dropin_symbol_records(
    view: &NpkgV3StructuralView<'_>,
) -> Vec<DropinKeylessFfiSymbolRecord> {
    let syms = view.symbols();
    view.proof_entries()
        .iter()
        .enumerate()
        .map(|(idx, pe)| {
            let (exec_offset, size_bytes) = syms
                .get(idx)
                .map_or((0u32, 0u32), |s| (s.exec_offset(), s.size_bytes()));
            DropinKeylessFfiSymbolRecord {
                name: pe.symbol_name().to_string(),
                isa_profile: pe.isa_profile().as_str().to_string(),
                exec_offset,
                size_bytes,
                stack_bound_bytes: pe.stack_bound_bytes(),
                target_root: pe.target_root().to_string(),
                artifact_blake3: encode_hex(pe.artifact_blake3()),
                nld1_blake3: encode_hex(pe.nld1_blake3()),
            }
        })
        .collect()
}

/// Emit a canonical keyless BLAKE3-pinned `noble-dropin-ffi-pack/v1` manifest from a structurally
/// verified `.npkg` v3 multi-ISA bundle (`execution_admitted: false`).
pub fn emit_dropin_keyless_ffi_manifest(
    package: DropinFfiPackageName,
    npkg_bytes: &[u8],
    npkg_filename: &str,
    pinned_spec_manifest_path: &str,
    admission_policy_json_path: &str,
) -> Result<DropinKeylessFfiManifest, FfiPackError> {
    let _ = validate_safe_rel_path(npkg_filename, "npkg_filename")?;
    let _ = validate_safe_rel_path(pinned_spec_manifest_path, "pinned_spec_manifest_path")?;
    let _ = validate_safe_rel_path(admission_policy_json_path, "admission_policy_json_path")?;

    let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("drop-in .npkg v3 failed structural verification: {e}"),
        )
    })?;

    let consumer_verify_command = format!(
        "noble-witness-check verify-npkg --release --npkg {npkg_filename} \
         --pinned-spec-manifest {pinned_spec_manifest_path} \
         --admission-policy-json {admission_policy_json_path}"
    );
    let mut manifest = DropinKeylessFfiManifest {
        schema: DROPIN_KEYLESS_FFI_SCHEMA_V1.to_string(),
        package_name: package.as_str().to_string(),
        npkg_v3_blake3: encode_hex(blake3::hash(npkg_bytes).as_bytes()),
        spec_id: encode_hex(view.spec_id()),
        contract_id: encode_hex(view.contract_id()),
        abi_id: encode_hex(view.abi_id()),
        expected_exec_text_blake3: encode_hex(view.exec_text_blake3()),
        expected_artifact_blake3: encode_hex(view.artifact_blake3()),
        proof_table_blake3: encode_hex(view.proof_table_blake3()),
        is_fat_multi_isa: view.is_fat_multi_isa(),
        isa_slices: collect_dropin_isa_slices(&view),
        symbols: collect_dropin_symbol_records(&view),
        consumer_verify_command,
        stage0_c89_crosscheck_supported: true,
        execution_admitted: false,
        manifest_content_blake3: String::new(),
    };
    manifest.manifest_content_blake3 = compute_dropin_manifest_content_blake3(&manifest);
    Ok(manifest)
}

fn verify_dropin_manifest_against_view(
    view: &NpkgV3StructuralView<'_>,
    manifest: &DropinKeylessFfiManifest,
) -> Result<(), FfiPackError> {
    check_digest_eq(
        &encode_hex(view.spec_id()),
        &manifest.spec_id,
        E_FFI_PACK_INVALID_MANIFEST,
        "spec_id mismatch",
    )?;
    check_digest_eq(
        &encode_hex(view.contract_id()),
        &manifest.contract_id,
        E_FFI_PACK_INVALID_MANIFEST,
        "contract_id mismatch",
    )?;
    check_digest_eq(
        &encode_hex(view.abi_id()),
        &manifest.abi_id,
        E_FFI_PACK_INVALID_MANIFEST,
        "abi_id mismatch",
    )?;
    check_digest_eq(
        &encode_hex(view.exec_text_blake3()),
        &manifest.expected_exec_text_blake3,
        E_FFI_PACK_BLOB_DIGEST_MISMATCH,
        "expected_exec_text_blake3 mismatch",
    )?;
    check_digest_eq(
        &encode_hex(view.artifact_blake3()),
        &manifest.expected_artifact_blake3,
        E_FFI_PACK_BLOB_DIGEST_MISMATCH,
        "expected_artifact_blake3 mismatch",
    )?;
    check_digest_eq(
        &encode_hex(view.proof_table_blake3()),
        &manifest.proof_table_blake3,
        E_FFI_PACK_BLOB_DIGEST_MISMATCH,
        "proof_table_blake3 mismatch",
    )?;
    if manifest.is_fat_multi_isa != view.is_fat_multi_isa()
        || manifest.isa_slices != collect_dropin_isa_slices(view)
        || manifest.symbols != collect_dropin_symbol_records(view)
    {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "drop-in manifest ISA slices or symbol table disagree with .npkg v3 container",
        ));
    }
    Ok(())
}

/// Fail-closed verifier for a `noble-dropin-ffi-pack/v1` manifest against its `.npkg` v3 bytes.
pub fn verify_dropin_keyless_ffi_manifest(
    manifest: &DropinKeylessFfiManifest,
    npkg_bytes: &[u8],
) -> Result<(), FfiPackError> {
    let expected_self = compute_dropin_manifest_content_blake3(manifest);
    let DropinKeylessFfiManifest {
        schema,
        package_name,
        npkg_v3_blake3,
        spec_id: _,
        contract_id: _,
        abi_id: _,
        expected_exec_text_blake3: _,
        expected_artifact_blake3: _,
        proof_table_blake3: _,
        is_fat_multi_isa: _,
        isa_slices: _,
        symbols: _,
        consumer_verify_command,
        stage0_c89_crosscheck_supported,
        execution_admitted,
        manifest_content_blake3,
    } = manifest;

    if schema != DROPIN_KEYLESS_FFI_SCHEMA_V1 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            format!("expected schema `{DROPIN_KEYLESS_FFI_SCHEMA_V1}`, got `{schema}`"),
        ));
    }
    let _ = DropinFfiPackageName::parse_name(package_name)?;
    if *execution_admitted {
        return Err(FfiPackError::new(
            E_FFI_PACK_FORGED_ADMISSION,
            "drop-in keyless FFI manifest must pin execution_admitted=false",
        ));
    }
    if !*stage0_c89_crosscheck_supported
        || !consumer_verify_command.contains("noble-witness-check verify-npkg --release")
    {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "drop-in manifest missing stage0_c89_crosscheck_supported or keyless verify command",
        ));
    }
    check_digest_eq(
        manifest_content_blake3,
        &expected_self,
        E_FFI_PACK_MANIFEST_DIGEST_MISMATCH,
        "drop-in manifest_content_blake3 mismatch",
    )?;
    let actual_npkg_b3 = encode_hex(blake3::hash(npkg_bytes).as_bytes());
    check_digest_eq(
        &actual_npkg_b3,
        npkg_v3_blake3,
        E_FFI_PACK_BLOB_DIGEST_MISMATCH,
        "drop-in npkg_v3_blake3 mismatch",
    )?;
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("drop-in .npkg v3 failed structural verification: {e}"),
        )
    })?;
    verify_dropin_manifest_against_view(&view, manifest)
}

/// Mandatory cryptographic `.npkg` v3 identity pins enforced symmetrically by BOTH Rust
/// `NoStdLeanKernel` and freestanding ISO C89 `nld1_stage0_check npkg --pin-spec --pin-exec
/// --pin-artifact`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage0NpkgPins {
    pub spec_id: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

impl Stage0NpkgPins {
    /// Derive the exact `(spec_id, exec_text_blake3, artifact_blake3)` pins from a structurally
    /// valid `.npkg` v3 container.
    pub fn from_npkg_v3_bytes(npkg_bytes: &[u8]) -> Result<Self, FfiPackError> {
        let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_NPKG_V3,
                format!("cannot derive Stage0NpkgPins from invalid .npkg v3: {e}"),
            )
        })?;
        Ok(Self {
            spec_id: *view.spec_id(),
            exec_text_blake3: *view.exec_text_blake3(),
            artifact_blake3: *view.artifact_blake3(),
        })
    }
}

/// Sealed, non-forgeable handle for a compiled freestanding ISO C89 `stage0_cic.c` /
/// `nld1_stage0_check` verifier bundle (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// Constructible ONLY via [`build_and_verify_stage0_c89_verifier`].
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use std::path::PathBuf;
/// use noble_tools::stdlib_ffi_pack::Stage0C89Toolchain;
///
/// fn forge() -> Stage0C89Toolchain {
///     Stage0C89Toolchain {
///         compiler: String::from("clang"),
///         freestanding_obj_path: PathBuf::from("/tmp/fake.o"),
///         verifier_bin_path: PathBuf::from("/tmp/fake"),
///         freestanding_zero_libc_verified: true,
///     }
/// }
/// ```
#[derive(Clone, Debug)]
pub struct Stage0C89Toolchain {
    compiler: String,
    freestanding_obj_path: PathBuf,
    verifier_bin_path: PathBuf,
    freestanding_zero_libc_verified: bool,
}

impl Stage0C89Toolchain {
    #[must_use]
    pub fn compiler(&self) -> &str {
        &self.compiler
    }

    #[must_use]
    pub fn freestanding_obj_path(&self) -> &Path {
        &self.freestanding_obj_path
    }

    #[must_use]
    pub fn verifier_bin_path(&self) -> &Path {
        &self.verifier_bin_path
    }

    #[must_use]
    pub const fn freestanding_zero_libc_verified(&self) -> bool {
        self.freestanding_zero_libc_verified
    }
}

/// Sealed, non-forgeable result of 2-way cross-checking Verus-Rust `NoStdLeanKernel` vs ISO C89
/// `stage0_cic.c` (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// Constructible ONLY via [`crosscheck_npkg_v3_with_stage0_c89`] or
/// [`crosscheck_nld1_delta_with_stage0_c89`].
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::stdlib_ffi_pack::Stage0CrossCheckReport;
///
/// fn forge() -> Stage0CrossCheckReport {
///     Stage0CrossCheckReport {
///         rust_accepted: true,
///         c89_accepted: true,
///         verdict_parity: true,
///         freestanding_zero_libc_verified: true,
///         symbols_checked: 1,
///         rust_detail: String::new(),
///         c89_detail: String::new(),
///         execution_admitted: false,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage0CrossCheckReport {
    rust_accepted: bool,
    c89_accepted: bool,
    verdict_parity: bool,
    freestanding_zero_libc_verified: bool,
    symbols_checked: usize,
    rust_detail: String,
    c89_detail: String,
    execution_admitted: bool,
}

impl Stage0CrossCheckReport {
    #[must_use]
    pub const fn rust_accepted(&self) -> bool {
        self.rust_accepted
    }

    #[must_use]
    pub const fn c89_accepted(&self) -> bool {
        self.c89_accepted
    }

    #[must_use]
    pub const fn verdict_parity(&self) -> bool {
        self.verdict_parity
    }

    #[must_use]
    pub const fn freestanding_zero_libc_verified(&self) -> bool {
        self.freestanding_zero_libc_verified
    }

    #[must_use]
    pub const fn symbols_checked(&self) -> usize {
        self.symbols_checked
    }

    #[must_use]
    pub fn rust_detail(&self) -> &str {
        &self.rust_detail
    }

    #[must_use]
    pub fn c89_detail(&self) -> &str {
        &self.c89_detail
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

fn ensure_private_stage0_work_dir(
    work_dir: &Path,
    create_if_missing: bool,
) -> Result<(), FfiPackError> {
    if work_dir.as_os_str().is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            "stage0 work_dir path must not be empty",
        ));
    }
    if work_dir
        .components()
        .any(|c| matches!(c, Component::ParentDir))
    {
        return Err(FfiPackError::new(
            E_FFI_PACK_PATH_TRAVERSAL,
            format!(
                "stage0 work_dir `{}` must not contain `..` traversal components",
                work_dir.display()
            ),
        ));
    }
    match fs::symlink_metadata(work_dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(FfiPackError::new(
                    E_FFI_PACK_SYMLINK_FORBIDDEN,
                    format!(
                        "stage0 work_dir `{}` is a symlink (forbidden)",
                        work_dir.display()
                    ),
                ));
            }
            if !meta.file_type().is_dir() {
                return Err(FfiPackError::new(
                    E_FFI_PACK_SYMLINK_FORBIDDEN,
                    format!(
                        "stage0 work_dir `{}` is not a regular directory",
                        work_dir.display()
                    ),
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && create_if_missing => {
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            {
                builder.mode(0o700);
            }
            builder.create(work_dir).map_err(|err| {
                FfiPackError::new(
                    E_FFI_PACK_IO,
                    format!(
                        "failed creating stage0 work_dir `{}`: {err}",
                        work_dir.display()
                    ),
                )
            })?;
        }
        Err(e) => {
            return Err(FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "failed inspecting stage0 work_dir `{}`: {e}",
                    work_dir.display()
                ),
            ));
        }
    }
    verify_existing_dir_no_symlinks(work_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "stage0 work_dir `{}` failed symlink-free directory audit: {e}",
                work_dir.display()
            ),
        )
    })?;
    #[cfg(unix)]
    {
        let meta_before = fs::symlink_metadata(work_dir).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "failed inspecting stage0 work_dir `{}` metadata: {e}",
                    work_dir.display()
                ),
            )
        })?;
        if meta_before.file_type().is_symlink() || !meta_before.file_type().is_dir() {
            return Err(FfiPackError::new(
                E_FFI_PACK_SYMLINK_FORBIDDEN,
                format!(
                    "stage0 work_dir `{}` changed to symlink or non-directory",
                    work_dir.display()
                ),
            ));
        }
        if (meta_before.permissions().mode() & 0o077) != 0 {
            fs::set_permissions(work_dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_IO,
                    format!(
                        "failed hardening stage0 work_dir `{}` to 0o700: {e}",
                        work_dir.display()
                    ),
                )
            })?;
        }
        let meta_after = fs::symlink_metadata(work_dir).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "failed re-verifying stage0 work_dir `{}` permissions: {e}",
                    work_dir.display()
                ),
            )
        })?;
        if meta_after.file_type().is_symlink()
            || !meta_after.file_type().is_dir()
            || (meta_after.permissions().mode() & 0o077) != 0
        {
            return Err(FfiPackError::new(
                E_FFI_PACK_SYMLINK_FORBIDDEN,
                format!(
                    "stage0 work_dir `{}` does not satisfy non-symlink 0o700 invariant",
                    work_dir.display()
                ),
            ));
        }
    }
    Ok(())
}

fn write_unique_nofollow_file(
    dir: &Path,
    prefix: &str,
    ext: &str,
    bytes: &[u8],
) -> Result<PathBuf, FfiPackError> {
    let payload_hash = blake3::hash(bytes);
    let pid = std::process::id();
    for attempt in 0u32..16u32 {
        let seq = STAGE0_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(b"noble-stage0-tmp/v1\0");
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        h.update(&attempt.to_le_bytes());
        h.update(payload_hash.as_bytes());
        let tag = encode_hex(&h.finalize().as_bytes()[..12]);
        let candidate = dir.join(format!("{prefix}_{tag}.{ext}"));
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            opts.mode(0o600).custom_flags(o_nofollow_flag());
        }
        match opts.open(&candidate) {
            Ok(mut f) => {
                if let Err(e) = f.write_all(bytes).and_then(|()| f.flush()) {
                    let _ = fs::remove_file(&candidate);
                    return Err(FfiPackError::new(
                        E_FFI_PACK_IO,
                        format!(
                            "failed writing temporary file `{}`: {e}",
                            candidate.display()
                        ),
                    ));
                }
                return Ok(candidate);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(FfiPackError::new(
                    E_FFI_PACK_IO,
                    format!(
                        "failed creating exclusive O_NOFOLLOW temp file `{}`: {e}",
                        candidate.display()
                    ),
                ));
            }
        }
    }
    Err(FfiPackError::new(
        E_FFI_PACK_IO,
        format!(
            "exhausted unique O_NOFOLLOW temp file attempts in `{}`",
            dir.display()
        ),
    ))
}

fn probe_nm_tool() -> Result<String, FfiPackError> {
    for candidate in ["nm", "llvm-nm"] {
        if compiler_runs(candidate) {
            return Ok(candidate.to_string());
        }
    }
    Err(FfiPackError::new(
        E_FFI_PACK_STAGE0_NM_NOT_FOUND,
        "neither `nm` nor `llvm-nm` found on PATH to verify zero undefined libc symbols",
    ))
}

fn compiler_is_clang(compiler: &str) -> bool {
    Path::new(compiler)
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|name| name.contains("clang"))
}

fn safe_positional_path(path: &Path) -> PathBuf {
    let starts_with_dash = path
        .as_os_str()
        .to_str()
        .is_some_and(|s| s.starts_with('-'));
    if starts_with_dash {
        Path::new(".").join(path)
    } else {
        path.to_path_buf()
    }
}

fn compile_stage0_c89_cmd(
    compiler: &str,
    args: &[&str],
    out_path: &Path,
    inputs: &[&Path],
    label: &str,
) -> Result<(), FfiPackError> {
    let mut cmd = Command::new(compiler);
    cmd.env("NIX_HARDENING_ENABLE", "")
        .args(args)
        .arg("-o")
        .arg(safe_positional_path(out_path));
    if compiler_is_clang(compiler) {
        cmd.arg("--");
    }
    for inp in inputs {
        cmd.arg(safe_positional_path(inp));
    }
    let out = cmd.output().map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_STAGE0_BUILD_FAILED,
            format!("failed running `{compiler}` for {label}: {e}"),
        )
    })?;
    if !out.status.success() {
        return Err(FfiPackError::new(
            E_FFI_PACK_STAGE0_BUILD_FAILED,
            format!(
                "`{compiler}` failed building {label} ({}):\nstdout={}\nstderr={}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        ));
    }
    Ok(())
}

fn verify_zero_undefined_symbols(nm_bin: &str, obj_path: &Path) -> Result<(), FfiPackError> {
    let nm_out = Command::new(nm_bin)
        .arg("-u")
        .arg("--")
        .arg(safe_positional_path(obj_path))
        .output()
        .map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_STAGE0_BUILD_FAILED,
                format!("failed running `{nm_bin} -u`: {e}"),
            )
        })?;
    if !nm_out.status.success() {
        return Err(FfiPackError::new(
            E_FFI_PACK_STAGE0_BUILD_FAILED,
            format!(
                "`{nm_bin} -u` failed: {}",
                String::from_utf8_lossy(&nm_out.stderr)
            ),
        ));
    }
    let undef_lines: Vec<String> = String::from_utf8_lossy(&nm_out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect();
    if !undef_lines.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_STAGE0_UNDEF_SYMS,
            format!(
                "freestanding stage0_cic.o has undefined external/libc symbols: {:?}",
                undef_lines
            ),
        ));
    }
    Ok(())
}

const STAGE0_FREESTANDING_C89_FLAGS: &[&str] = &[
    "-ffreestanding",
    "-nostdlib",
    "-fno-stack-protector",
    "-fno-builtin",
    "-c",
    "-std=c89",
    "-O2",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-DSTAGE0_FREESTANDING",
];

const STAGE0_HOSTED_OBJ_C89_FLAGS: &[&str] = &[
    "-c",
    "-std=c89",
    "-O2",
    "-fno-stack-protector",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
];

const STAGE0_HOSTED_BIN_C89_FLAGS: &[&str] = &[
    "-std=c89",
    "-O2",
    "-fno-stack-protector",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-DSTAGE0_CIC_SEPARATE_TU",
];

/// Compile `tools/noble-stage0-check/stage0_cic.c` in freestanding zero-libc ISO C89 mode
/// (`-std=c89 -O2 -fno-stack-protector -ffreestanding -nostdlib -fno-builtin`), verify `0`
/// undefined libc symbols via `nm -u`, and build the standalone C89 verifier binary in `work_dir`.
pub fn build_and_verify_stage0_c89_verifier(
    stage0_dir: &Path,
    work_dir: &Path,
) -> Result<Stage0C89Toolchain, FfiPackError> {
    let compiler = probe_c_compiler()?;
    let nm_bin = probe_nm_tool()?;
    ensure_private_stage0_work_dir(work_dir, true)?;

    let cic_c = stage0_dir.join("stage0_cic.c");
    let main_c = stage0_dir.join("nld1_stage0_check.c");
    let freestanding_obj = work_dir.join("stage0_cic_freestanding.o");
    let hosted_cic_obj = work_dir.join("stage0_cic_hosted.o");
    let verifier_bin = work_dir.join("nld1_stage0_check");

    compile_stage0_c89_cmd(
        &compiler,
        STAGE0_FREESTANDING_C89_FLAGS,
        &freestanding_obj,
        &[&cic_c],
        "freestanding stage0_cic.o",
    )?;
    verify_zero_undefined_symbols(&nm_bin, &freestanding_obj)?;

    compile_stage0_c89_cmd(
        &compiler,
        STAGE0_HOSTED_OBJ_C89_FLAGS,
        &hosted_cic_obj,
        &[&cic_c],
        "hosted stage0_cic.o",
    )?;
    compile_stage0_c89_cmd(
        &compiler,
        STAGE0_HOSTED_BIN_C89_FLAGS,
        &verifier_bin,
        &[&main_c, &hosted_cic_obj],
        "standalone nld1_stage0_check",
    )?;

    Ok(Stage0C89Toolchain {
        compiler,
        freestanding_obj_path: freestanding_obj,
        verifier_bin_path: verifier_bin,
        freestanding_zero_libc_verified: true,
    })
}

fn verify_npkg_v3_with_rust_nostd_kernel(
    npkg_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    pins: &Stage0NpkgPins,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    limits: KernelCheckLimits,
) -> (bool, usize, String) {
    if expected_statements.is_empty() {
        return (
            false,
            0,
            format!("{E_FFI_PACK_STAGE0_POLICY_INVALID}: expected_statements must not be empty"),
        );
    }
    let view = match verify_npkg_v3_structural_bytes(npkg_bytes) {
        Ok(v) => v,
        Err(e) => return (false, 0, format!("structural reject: {e}")),
    };
    if view.spec_id() != &pins.spec_id {
        return (
            false,
            0,
            "pin reject: .npkg v3 spec_id disagrees with pinned spec_id".to_string(),
        );
    }
    if view.exec_text_blake3() != &pins.exec_text_blake3 {
        return (
            false,
            0,
            "pin reject: .npkg v3 exec_text_blake3 disagrees with pinned exec_text_blake3"
                .to_string(),
        );
    }
    if view.artifact_blake3() != &pins.artifact_blake3 {
        return (
            false,
            0,
            "pin reject: .npkg v3 artifact_blake3 disagrees with pinned artifact_blake3"
                .to_string(),
        );
    }
    if view.proof_entries().is_empty() {
        return (
            false,
            0,
            format!(
                "{E_FFI_PACK_STAGE0_POLICY_INVALID}: .npkg v3 contains 0 embedded NLD1 proof entries"
            ),
        );
    }
    let kernel = NoStdLeanKernel::new();
    let mut checked = 0usize;
    for pe in view.proof_entries() {
        let target_root = pe.target_root();
        if target_root.is_empty() {
            return (
                false,
                checked,
                format!(
                    "{E_FFI_PACK_STAGE0_POLICY_INVALID}: proof entry for ({}, {}) has empty target_root",
                    pe.isa_profile().as_str(),
                    pe.symbol_name()
                ),
            );
        }
        let key = (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        );
        let Some(expected_stmt) = expected_statements.get(&key) else {
            return (
                false,
                checked,
                format!(
                    "{E_FFI_PACK_STAGE0_POLICY_INVALID}: missing expected_statement for ({}, {})",
                    key.0, key.1
                ),
            );
        };
        let policy = DeltaVerifyPolicy {
            target_root: Some(target_root.to_string()),
            expected_statement: Some(expected_stmt.clone()),
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        match kernel.verify_binary_delta_export(base_checkpoint, pe.nld1_slice(), &policy) {
            Ok(_) => {
                checked = checked.saturating_add(1);
            }
            Err(e) => {
                return (
                    false,
                    checked,
                    format!("NoStdLeanKernel rejected `{target_root}`: {e}"),
                );
            }
        }
    }
    (
        true,
        checked,
        format!("NoStdLeanKernel verified {checked} embedded NLD1 symbol proof(s)"),
    )
}

fn run_stage0_c89_cli(
    toolchain: &Stage0C89Toolchain,
    args: &[String],
) -> Result<(bool, String), FfiPackError> {
    let out = Command::new(&toolchain.verifier_bin_path)
        .args(args)
        .output()
        .map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "failed executing stage0 verifier `{}`: {e}",
                    toolchain.verifier_bin_path.display()
                ),
            )
        })?;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
    let detail = if out.status.success() {
        stdout
    } else if !stderr.is_empty() {
        stderr
    } else {
        format!("exit status {}", out.status)
    };
    Ok((out.status.success(), detail))
}

/// Cross-check an `.npkg` v3 container and all embedded `NLD1` proof deltas using BOTH
/// Verus-verified `#![no_std]` Rust `NoStdLeanKernel` and freestanding ISO C89 `stage0_cic.c`.
///
/// Enforces mandatory cryptographic pins (`--pin-spec`, `--pin-exec`, `--pin-artifact`,
/// `--pin-base`, `--pin-base-decls`), non-empty `expected_statements` covering every proof entry,
/// and non-symlink `0o700` staging with `create_new` + `O_NOFOLLOW`.
pub fn crosscheck_npkg_v3_with_stage0_c89(
    toolchain: &Stage0C89Toolchain,
    work_dir: &Path,
    npkg_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    pins: &Stage0NpkgPins,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    limits: KernelCheckLimits,
) -> Result<Stage0CrossCheckReport, FfiPackError> {
    ensure_private_stage0_work_dir(work_dir, false)?;
    let base_decl_count = u32::try_from(base_checkpoint.base_decl_names().len()).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_STAGE0_POLICY_INVALID,
            "base_checkpoint declaration count exceeds u32",
        )
    })?;
    let (rust_accepted, symbols_checked, rust_detail) = verify_npkg_v3_with_rust_nostd_kernel(
        npkg_bytes,
        base_checkpoint,
        pins,
        expected_statements,
        limits,
    );

    let tmp_npkg = write_unique_nofollow_file(work_dir, "crosscheck", "npkg", npkg_bytes)?;
    let base_hex = encode_hex(&base_checkpoint.closure_blake3());
    let spec_hex = encode_hex(&pins.spec_id);
    let exec_hex = encode_hex(&pins.exec_text_blake3);
    let artifact_hex = encode_hex(&pins.artifact_blake3);
    let cli_args = vec![
        "npkg".to_string(),
        tmp_npkg.display().to_string(),
        "--pin-spec".to_string(),
        spec_hex,
        "--pin-exec".to_string(),
        exec_hex,
        "--pin-artifact".to_string(),
        artifact_hex,
        "--pin-base".to_string(),
        base_hex,
        "--pin-base-decls".to_string(),
        base_decl_count.to_string(),
    ];
    let c89_res = run_stage0_c89_cli(toolchain, &cli_args);
    let _ = fs::remove_file(&tmp_npkg);
    let (c89_accepted, c89_detail) = c89_res?;

    Ok(Stage0CrossCheckReport {
        rust_accepted,
        c89_accepted,
        verdict_parity: rust_accepted == c89_accepted,
        freestanding_zero_libc_verified: toolchain.freestanding_zero_libc_verified,
        symbols_checked,
        rust_detail,
        c89_detail,
        execution_admitted: false,
    })
}

/// Cross-check a standalone `NLD1` binary Merkle-delta proof using BOTH Verus-verified `#![no_std]`
/// Rust `NoStdLeanKernel` and freestanding ISO C89 `stage0_cic.c`.
///
/// Fails closed if `policy.target_root` or `policy.expected_statement` is missing/empty, wires
/// `--pin-base`, `--pin-base-decls`, and `--max-steps` to C89, and stages temp inputs exclusively
/// via non-symlink `0o700` `work_dir` + `create_new` + `O_NOFOLLOW`.
pub fn crosscheck_nld1_delta_with_stage0_c89(
    toolchain: &Stage0C89Toolchain,
    work_dir: &Path,
    nld1_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    policy: &DeltaVerifyPolicy,
) -> Result<Stage0CrossCheckReport, FfiPackError> {
    ensure_private_stage0_work_dir(work_dir, false)?;
    let base_decl_count = u32::try_from(base_checkpoint.base_decl_names().len()).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_STAGE0_POLICY_INVALID,
            "base_checkpoint declaration count exceeds u32",
        )
    })?;
    let max_steps_u32 = u32::try_from(policy.limits.max_steps).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_STAGE0_POLICY_INVALID,
            format!(
                "DeltaVerifyPolicy limits.max_steps ({}) exceeds C89 u32 CLI cap",
                policy.limits.max_steps
            ),
        )
    })?;
    if max_steps_u32 == 0 {
        return Err(FfiPackError::new(
            E_FFI_PACK_STAGE0_POLICY_INVALID,
            "DeltaVerifyPolicy limits.max_steps must be > 0",
        ));
    }
    let has_target_root = policy.target_root.as_deref().is_some_and(|r| !r.is_empty());
    let (rust_accepted, rust_detail) = if !has_target_root || policy.expected_statement.is_none() {
        (
            false,
            format!(
                "{E_FFI_PACK_STAGE0_POLICY_INVALID}: DeltaVerifyPolicy requires non-empty \
                 target_root and expected_statement"
            ),
        )
    } else {
        let kernel = NoStdLeanKernel::new();
        match kernel.verify_binary_delta_export(base_checkpoint, nld1_bytes, policy) {
            Ok(rep) => (
                true,
                format!(
                    "NoStdLeanKernel OK (delta_decls={})",
                    rep.delta_checked_decls()
                ),
            ),
            Err(e) => (false, format!("NoStdLeanKernel rejected: {e}")),
        }
    };

    let tmp_nld1 = write_unique_nofollow_file(work_dir, "crosscheck", "nld1", nld1_bytes)?;
    let base_hex = encode_hex(&base_checkpoint.closure_blake3());
    let cli_args = vec![
        "nld1".to_string(),
        tmp_nld1.display().to_string(),
        "--pin-base".to_string(),
        base_hex,
        "--pin-base-decls".to_string(),
        base_decl_count.to_string(),
        "--max-steps".to_string(),
        max_steps_u32.to_string(),
    ];
    let c89_res = run_stage0_c89_cli(toolchain, &cli_args);
    let _ = fs::remove_file(&tmp_nld1);
    let (c89_accepted, c89_detail) = c89_res?;

    Ok(Stage0CrossCheckReport {
        rust_accepted,
        c89_accepted,
        verdict_parity: rust_accepted == c89_accepted,
        freestanding_zero_libc_verified: toolchain.freestanding_zero_libc_verified,
        symbols_checked: usize::from(rust_accepted),
        rust_detail,
        c89_detail,
        execution_admitted: false,
    })
}

// ============================================================================
// Track E (v1.3.0): Canonical Drop-In `ByteArrayRef`-Bound `.npkg` v3 Packs
//   (`noble-crypto.npkg`, `noble-parse.npkg`, `noble-db-kernels.npkg`)
//   + Gate-17 `verify_npkg_v3_embed_admitted` Replay & Sealed Admission Report
// ============================================================================

/// Schema identifier for sealed canonical drop-in pack verification reports.
pub const DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1: &str = "noble-dropin-pack-admission-report/v1";

/// Honest evidence tier for `Eq c c` code-binding / `ByteArrayRef` digest-binding drop-in packs.
pub const DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY: &str = "CODE_DIGEST_BOUND_ONLY";

/// Evidence tier minted SOLELY by [`verify_behavioral_dropin_pack_with_out_of_band_policy`]
/// after Gate-17 `verify_npkg_v3_embed_admitted` replays genuine compiled-in-pinned `Ext5`/`Ext6`
/// machine-byte-decoding behavioral refinement theorems against out-of-band consumer policy + pins.
pub const DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_EXT6: &str =
    "SPEC_VERIFIED_BEHAVIORAL_EXT6";

/// Evidence tier minted SOLELY by [`verify_behavioral_dropin_pack_with_out_of_band_policy`]
/// after Gate-17 `verify_npkg_v3_embed_admitted` replays genuine compiled-in-pinned
/// `NobleCanonicalDropInPacks` machine-byte behavioral certificates unified directly over
/// the compact 9,877-LOC `NobleCanonicalIsaBase` 5-module closure.
pub const DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA: &str =
    "SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA";

/// Compiled-in BLAKE3 source digest of
/// `verification/gpu-lower/proofs/NobleCanonicalDropInPacks.lean`.
pub const PINNED_CANONICAL_DROPIN_PACKS_SOURCE_BLAKE3: &str =
    "5388f433f38e546cac1ebbc58025fe2e658b42052cb2dca9824c921349ceafb2";

/// Compiled-in `NoStdLeanKernel` `BaseEnvCheckpoint` meaning-closure BLAKE3 of
/// `NobleCanonicalDropInPacks` rooted at
/// `["NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_of_validate", "UInt8.instOfNat"]`.
pub const PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3: &str =
    "968f8a09d3e221341b325f04f2e763ca9810947d9b2de318c510f98ac8d70472";

/// Environment variable overriding the directory holding `NobleCanonicalDropInPacks.olean`.
pub const NOBLE_CANONICAL_DROPIN_OLEAN_DIR_ENV: &str = "NOBLE_CANONICAL_DROPIN_OLEAN_DIR";

/// Schema identifier for sealed [`CanonicalDropInSourcePinReport`] outputs.
pub const CANONICAL_DROPIN_SOURCE_PIN_REPORT_SCHEMA: &str =
    "noble-canonical-dropin-source-pin-report/v1";

/// Schema identifier for consumer `.npkg` v3 admission policies emitted by drop-in packs.
pub const DROPIN_ADMISSION_POLICY_SCHEMA_V1: &str = "noble-npkg-v3-admission-policy/v1";

/// Schema identifier for keyless pinned-spec manifests emitted by drop-in packs.
pub const DROPIN_PINNED_SPEC_SCHEMA_V2: &str = "noble-pinned-spec-manifest/v2";

pub const E_DROPIN_PACK_SUITE_UNKNOWN: &str = "E_DROPIN_PACK_SUITE_UNKNOWN";
pub const E_DROPIN_PACK_ADMISSION_FAILED: &str = "E_DROPIN_PACK_ADMISSION_FAILED";
pub const E_DROPIN_PACK_BYTEARRAY_REF_FAILED: &str = "E_DROPIN_PACK_BYTEARRAY_REF_FAILED";
pub const E_DROPIN_PACK_PIN_MISMATCH: &str = "E_DROPIN_PACK_PIN_MISMATCH";
pub const E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN: &str = "E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN";
pub const E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED: &str = "E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED";

const RFC8439_CT_VERIFY_NSSA: &str = include_str!("../../../kernels/crypto/rfc8439_ct_verify.nssa");
const HTTP1_REQ_PARSE_NSSA: &str = include_str!("../../../kernels/parse/http1_req_parse.nssa");
const DNS_WIRE_PARSE_NSSA: &str = include_str!("../../../kernels/parse/dns_wire_parse.nssa");
const OS_RESP_FRAME_PARSE_NSSA: &str = include_str!("../../../kernels/os/os_resp_frame_parse.nssa");
const MCP_JSON_EGRESS_GATEKEEPER_NSSA: &str =
    include_str!("../../../kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa");
const SQL_VARINT_DECODE_NSSA: &str = include_str!("../../../kernels/sqlite/sql_varint_decode.nssa");
const SQL_BTREE_SEARCH_NSSA: &str = include_str!("../../../kernels/sqlite/sql_btree_search.nssa");
const SQL_WAL_CHECKSUM_NSSA: &str = include_str!("../../../kernels/sqlite/sql_wal_checksum.nssa");
const SQL_FILTER_AGG_NSSA: &str = include_str!("../../../kernels/sqlite/sql_filter_agg.nssa");

const DROPIN_PROOF_NS: &str = "NobleDropInPack";
const DROPIN_BREF_SPEC: &str = "codeSpecByteArrayRef";
const DROPIN_BREF_CODE_DEF: &str = "kernelCodeRef";
const DROPIN_BREF_THM: &str = "kernel_bref_bound";
const DROPIN_BREF_CODE_DEF_QUAL: &str = "NobleDropInPack.kernelCodeRef";
const DROPIN_BREF_THM_QUAL: &str = "NobleDropInPack.kernel_bref_bound";
const MAX_BEHAVIORAL_BASE_NDJSON_BYTES: u64 = 32 * 1024 * 1024;

const ELF_EM_X86_64: u16 = 62;
const ELF_EM_AARCH64: u16 = 183;
const ELF_EM_RISCV: u16 = 243;

/// Closed enum of the 3 canonical Noble v1.3.0 drop-in `CODE_DIGEST_BOUND_ONLY` `.npkg` v3 packs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum DropInPackSuite {
    NobleCrypto,
    NobleParse,
    NobleDbKernels,
}

impl DropInPackSuite {
    /// Deterministic ordering of all 3 canonical drop-in pack suites.
    pub const ALL: [Self; 3] = [Self::NobleCrypto, Self::NobleParse, Self::NobleDbKernels];

    /// Canonical lowercase suite slug.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NobleCrypto => "noble-crypto",
            Self::NobleParse => "noble-parse",
            Self::NobleDbKernels => "noble-db-kernels",
        }
    }

    /// Canonical `.npkg` v3 filename for this pack suite.
    #[must_use]
    pub const fn npkg_filename(self) -> &'static str {
        match self {
            Self::NobleCrypto => "noble-crypto.npkg",
            Self::NobleParse => "noble-parse.npkg",
            Self::NobleDbKernels => "noble-db-kernels.npkg",
        }
    }

    /// Parse a canonical drop-in pack suite slug fail-closed.
    pub fn parse_name(raw: &str) -> Result<Self, FfiPackError> {
        match raw.trim() {
            "noble-crypto" => Ok(Self::NobleCrypto),
            "noble-parse" => Ok(Self::NobleParse),
            "noble-db-kernels" => Ok(Self::NobleDbKernels),
            other => Err(FfiPackError::new(
                E_DROPIN_PACK_SUITE_UNKNOWN,
                format!(
                    "unknown DropInPackSuite `{other}`; expected one of: \
                     noble-crypto, noble-parse, noble-db-kernels"
                ),
            )),
        }
    }
}

#[derive(Clone, Copy)]
enum DropInKernelEmitter {
    Blake3SuperoptX86,
    Adler32Avx512,
    StoreWorldNssa,
}

#[derive(Clone, Copy)]
struct DropInKernelSpec {
    symbol: &'static str,
    source_rel_path: &'static str,
    nssa_src: &'static str,
    emitter: DropInKernelEmitter,
    try_multi_isa: bool,
    c_prototype: &'static str,
    doc: &'static str,
}

const NOBLE_CRYPTO_SUITE_KERNELS: &[DropInKernelSpec] = &[
    DropInKernelSpec {
        symbol: "noble_blake3_compress",
        source_rel_path: "kernels/crypto/blake3_compress.nssa",
        nssa_src: BLAKE3_NSSA,
        emitter: DropInKernelEmitter::Blake3SuperoptX86,
        try_multi_isa: false,
        c_prototype: "int64_t noble_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);",
        doc: "BLAKE3 7-round block compression.",
    },
    DropInKernelSpec {
        symbol: "noble_rfc8439_ct_verify",
        source_rel_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        nssa_src: RFC8439_CT_VERIFY_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: true,
        c_prototype: "int64_t noble_rfc8439_ct_verify(uint8_t *tags, uint8_t *out, int64_t op, int64_t arg);",
        doc: "RFC 8439 constant-time 128-bit Poly1305 tag verification and fail-closed zeroing gate.",
    },
    DropInKernelSpec {
        symbol: "noble_sha256_compress",
        source_rel_path: "kernels/stdlib/sha256_compress.nssa",
        nssa_src: SHA256_COMPRESS_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_sha256_compress(uint8_t *state, const uint8_t *blocks, int64_t op, int64_t num_blocks);",
        doc: "FIPS 180-4 SHA-256 64-round block compression.",
    },
    DropInKernelSpec {
        symbol: "noble_adler32_swar",
        source_rel_path: "kernels/crypto/adler32_swar.nssa",
        nssa_src: ADLER32_NSSA,
        emitter: DropInKernelEmitter::Adler32Avx512,
        try_multi_isa: false,
        c_prototype: "int64_t noble_adler32_swar(uint8_t *ctx, const uint8_t *io, int64_t init, int64_t len);",
        doc: "RFC 1950 Adler-32 checksum kernel.",
    },
];

const NOBLE_PARSE_SUITE_KERNELS: &[DropInKernelSpec] = &[
    DropInKernelSpec {
        symbol: "noble_http1_req_parse",
        source_rel_path: "kernels/parse/http1_req_parse.nssa",
        nssa_src: HTTP1_REQ_PARSE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_http1_req_parse(const uint8_t *req, uint8_t *out, int64_t len, int64_t flags);",
        doc: "RFC 9112 zero-copy HTTP/1.1 request parser.",
    },
    DropInKernelSpec {
        symbol: "noble_dns_wire_parse",
        source_rel_path: "kernels/parse/dns_wire_parse.nssa",
        nssa_src: DNS_WIRE_PARSE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_dns_wire_parse(const uint8_t *pkt, uint8_t *out, int64_t len, int64_t flags);",
        doc: "RFC 1035 bounds-checked DNS wire parser.",
    },
    DropInKernelSpec {
        symbol: "noble_os_resp_frame_parse",
        source_rel_path: "kernels/os/os_resp_frame_parse.nssa",
        nssa_src: OS_RESP_FRAME_PARSE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_os_resp_frame_parse(const uint8_t *req, uint8_t *io, int64_t op, int64_t arg);",
        doc: "Verified RESP2 frame parser & command classifier.",
    },
    DropInKernelSpec {
        symbol: "noble_utf8_validate",
        source_rel_path: "kernels/stdlib/utf8_validate.nssa",
        nssa_src: UTF8_VALIDATE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_utf8_validate(uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len);",
        doc: "RFC 3629 strict UTF-8 validator.",
    },
    DropInKernelSpec {
        symbol: "noble_json_scan_validate",
        source_rel_path: "kernels/stdlib/json_scan_validate.nssa",
        nssa_src: JSON_SCAN_VALIDATE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_json_scan_validate(uint8_t *ctx, const uint8_t *io, int64_t op, int64_t len);",
        doc: "RFC 8259 strict structural JSON validator.",
    },
    DropInKernelSpec {
        symbol: "noble_mcp_json_egress_gatekeeper",
        source_rel_path: "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
        nssa_src: MCP_JSON_EGRESS_GATEKEEPER_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_mcp_json_egress_gatekeeper(const uint8_t *req, uint8_t *out, int64_t op, int64_t len);",
        doc: "Verified MCP JSON egress gatekeeper.",
    },
];

const NOBLE_DB_SUITE_KERNELS: &[DropInKernelSpec] = &[
    DropInKernelSpec {
        symbol: "noble_lz4_decompress",
        source_rel_path: "kernels/stdlib/lz4_decompress.nssa",
        nssa_src: LZ4_DECOMPRESS_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_lz4_decompress(uint8_t *dst, const uint8_t *src, int64_t dst_cap, int64_t src_len);",
        doc: "Bounds-checked LZ4 raw block decompressor.",
    },
    DropInKernelSpec {
        symbol: "noble_adler32_swar",
        source_rel_path: "kernels/crypto/adler32_swar.nssa",
        nssa_src: ADLER32_NSSA,
        emitter: DropInKernelEmitter::Adler32Avx512,
        try_multi_isa: false,
        c_prototype: "int64_t noble_adler32_swar(uint8_t *ctx, const uint8_t *io, int64_t init, int64_t len);",
        doc: "RFC 1950 Adler-32 page checksum.",
    },
    DropInKernelSpec {
        symbol: "noble_sql_varint_decode",
        source_rel_path: "kernels/sqlite/sql_varint_decode.nssa",
        nssa_src: SQL_VARINT_DECODE_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: true,
        c_prototype: "int64_t noble_sql_varint_decode(const uint8_t *in_buf, uint8_t *out_buf, int64_t len, int64_t off);",
        doc: "SQLite3 9-byte big-endian varint decoder.",
    },
    DropInKernelSpec {
        symbol: "noble_sql_btree_search",
        source_rel_path: "kernels/sqlite/sql_btree_search.nssa",
        nssa_src: SQL_BTREE_SEARCH_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_sql_btree_search(const uint8_t *page, uint8_t *out, int64_t key, int64_t flags);",
        doc: "SQLite3 B-tree page search kernel.",
    },
    DropInKernelSpec {
        symbol: "noble_sql_wal_checksum",
        source_rel_path: "kernels/sqlite/sql_wal_checksum.nssa",
        nssa_src: SQL_WAL_CHECKSUM_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_sql_wal_checksum(const uint8_t *frame, uint8_t *state, int64_t num_pairs, int64_t flags);",
        doc: "SQLite3 WAL cumulative checksum kernel.",
    },
    DropInKernelSpec {
        symbol: "noble_sql_filter_agg",
        source_rel_path: "kernels/sqlite/sql_filter_agg.nssa",
        nssa_src: SQL_FILTER_AGG_NSSA,
        emitter: DropInKernelEmitter::StoreWorldNssa,
        try_multi_isa: false,
        c_prototype: "int64_t noble_sql_filter_agg(const uint8_t *rows, uint8_t *out, int64_t count, int64_t threshold);",
        doc: "SQLite3 filtered row aggregation kernel.",
    },
];

fn dropin_suite_kernel_specs(suite: DropInPackSuite) -> &'static [DropInKernelSpec] {
    match suite {
        DropInPackSuite::NobleCrypto => NOBLE_CRYPTO_SUITE_KERNELS,
        DropInPackSuite::NobleParse => NOBLE_PARSE_SUITE_KERNELS,
        DropInPackSuite::NobleDbKernels => NOBLE_DB_SUITE_KERNELS,
    }
}

/// Summary returned by [`build_canonical_dropin_pack_suite`] (`execution_admitted` is always `false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DropInPackBuildResult {
    pub suite: DropInPackSuite,
    pub out_dir: PathBuf,
    pub npkg_path: PathBuf,
    pub admission_policy_path: PathBuf,
    pub pinned_spec_manifest_path: PathBuf,
    pub manifest_path: PathBuf,
    pub npkg_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub symbol_count: usize,
    pub isa_profiles: Vec<String>,
    pub execution_admitted: bool,
}

/// Sealed, non-forgeable Gate-17 verification report minted SOLELY by
/// [`verify_dropin_pack_suite_with_out_of_band_pins`], [`verify_dropin_pack_suite_admitted`],
/// or [`verify_behavioral_dropin_pack_with_out_of_band_policy`]
/// (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// - For `Eq c c` / `ByteArrayRef` digest-binding packs, `admitted` and `spec_verified` are ALWAYS
///   `false`, `integrity_bound` and `bytearray_ref_digest_bound` are `true`, and `evidence_tier`
///   is `"CODE_DIGEST_BOUND_ONLY"`.
/// - ONLY [`verify_behavioral_dropin_pack_with_out_of_band_policy`] over genuine compiled-in-pinned
///   `NobleCanonicalDropInPacks` (compact `NobleCanonicalIsaBase` closure) or `Ext5`/`Ext6`
///   behavioral machine-byte refinement theorems against out-of-band consumer policy + pins may
///   mint `admitted: true, spec_verified: true` (`SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA` or
///   `SPEC_VERIFIED_BEHAVIORAL_EXT6`).
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::stdlib_ffi_pack::{DropInPackAdmissionReport, DropInPackSuite};
///
/// fn forge() -> DropInPackAdmissionReport {
///     DropInPackAdmissionReport {
///         schema: "noble-dropin-pack-admission-report/v1",
///         suite: DropInPackSuite::NobleCrypto,
///         npkg_filename: String::from("noble-crypto.npkg"),
///         npkg_blake3: String::new(),
///         spec_id: String::new(),
///         contract_id: String::new(),
///         abi_id: String::new(),
///         base_closure_blake3: String::new(),
///         admitted: false,
///         spec_verified: false,
///         integrity_bound: true,
///         bytearray_ref_digest_bound: true,
///         evidence_tier: "CODE_DIGEST_BOUND_ONLY",
///         self_attested_in_bundle_only: false,
///         code_bound: true,
///         authenticated: true,
///         independent_kernel_verified: false,
///         symbol_count: 1,
///         replayed_symbol_count: 1,
///         isa_profiles: Vec::new(),
///         bytearray_ref_verified_count: 1,
///         max_bytearray_ref_cic_steps: 20,
///         bytearray_ref_replay_us: 100,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DropInPackAdmissionReport {
    schema: &'static str,
    suite: DropInPackSuite,
    npkg_filename: String,
    npkg_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    base_closure_blake3: String,
    admitted: bool,
    spec_verified: bool,
    integrity_bound: bool,
    bytearray_ref_digest_bound: bool,
    evidence_tier: &'static str,
    self_attested_in_bundle_only: bool,
    code_bound: bool,
    authenticated: bool,
    independent_kernel_verified: bool,
    symbol_count: usize,
    replayed_symbol_count: usize,
    isa_profiles: Vec<String>,
    bytearray_ref_verified_count: usize,
    max_bytearray_ref_cic_steps: u64,
    bytearray_ref_replay_us: u64,
}

impl DropInPackAdmissionReport {
    #[must_use]
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    #[must_use]
    pub const fn suite(&self) -> DropInPackSuite {
        self.suite
    }

    #[must_use]
    pub fn npkg_filename(&self) -> &str {
        &self.npkg_filename
    }

    #[must_use]
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    #[must_use]
    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    #[must_use]
    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }

    #[must_use]
    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    #[must_use]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[must_use]
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }

    #[must_use]
    pub const fn integrity_bound(&self) -> bool {
        self.integrity_bound
    }

    #[must_use]
    pub const fn bytearray_ref_digest_bound(&self) -> bool {
        self.bytearray_ref_digest_bound
    }

    #[must_use]
    pub const fn evidence_tier(&self) -> &'static str {
        self.evidence_tier
    }

    #[must_use]
    pub const fn self_attested_in_bundle_only(&self) -> bool {
        self.self_attested_in_bundle_only
    }

    #[must_use]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[must_use]
    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    #[must_use]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[must_use]
    pub const fn symbol_count(&self) -> usize {
        self.symbol_count
    }

    #[must_use]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    #[must_use]
    pub fn isa_profiles(&self) -> &[String] {
        &self.isa_profiles
    }

    #[must_use]
    pub const fn bytearray_ref_verified_count(&self) -> usize {
        self.bytearray_ref_verified_count
    }

    #[must_use]
    pub const fn max_bytearray_ref_cic_steps(&self) -> u64 {
        self.max_bytearray_ref_cic_steps
    }

    #[must_use]
    pub const fn bytearray_ref_replay_us(&self) -> u64 {
        self.bytearray_ref_replay_us
    }
}

fn build_wx_clean_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 0x1000usize;
    let total = text_off.saturating_add(code.len());
    let mut buf = vec![0u8; total];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum

    let ph = 64usize;
    let clen = code.len() as u64;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, Vec<u8>)]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE
        .saturating_add(slices.len().saturating_mul(NFAT_SLICE_RECORD_SIZE));
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, (profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16).saturating_mul(16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec =
            NFAT_PAYLOAD_HEADER_SIZE.saturating_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE));
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

struct CompiledDropInSlice {
    symbol: &'static str,
    isa_profile: NpkgCoreIsaProfile,
    code_bytes: Vec<u8>,
    stack_bound_bytes: u32,
    spec_id: [u8; 32],
}

fn compile_dropin_x86_kernel(spec: &DropInKernelSpec) -> Result<(Vec<u8>, u32), FfiPackError> {
    match spec.emitter {
        DropInKernelEmitter::Blake3SuperoptX86 => Ok((
            emit_blake3_superopt_x86_text(),
            u32::try_from(BLAKE3_SUPEROPT_PEAK_STACK_BYTES).unwrap_or(0),
        )),
        DropInKernelEmitter::Adler32Avx512 => {
            let bytes = emit_adler32_avx512_text().map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!("adler32 emitter failed: {e}"),
                )
            })?;
            Ok((bytes, 0))
        }
        DropInKernelEmitter::StoreWorldNssa => {
            if let Ok(compiled) = compile_store_world_ssa_superopt(spec.nssa_src, None) {
                return Ok((
                    compiled.text_bytes,
                    u32::try_from(compiled.static_stack_bound_bytes).unwrap_or(0),
                ));
            }
            let reg = CalleeRegistry::with_builtin_proved_kernels();
            let prog = parse_lower_store_world_ssa(spec.nssa_src, &reg).map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!("failed parsing {}: {e}", spec.source_rel_path),
                )
            })?;
            let compiled = compile_store_world_regalloc(&prog).map_err(|e| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    format!(
                        "failed compiling {} via regalloc: {e}",
                        spec.source_rel_path
                    ),
                )
            })?;
            Ok((
                compiled.text_bytes,
                u32::try_from(compiled.static_stack_bound_bytes).unwrap_or(0),
            ))
        }
    }
}

fn compile_dropin_suite_slices(
    suite: DropInPackSuite,
) -> Result<Vec<CompiledDropInSlice>, FfiPackError> {
    let specs = dropin_suite_kernel_specs(suite);
    let mut out = Vec::new();
    for spec in specs {
        let ssa_b3 = compute_alpha_canonical_ssa_blake3(spec.nssa_src);
        let mut sh = blake3::Hasher::new();
        sh.update(b"noble-spec/v1");
        sh.update(&[0u8]);
        sh.update(ssa_b3.as_bytes());
        let spec_id = *sh.finalize().as_bytes();

        let (x86_bytes, x86_stack) = compile_dropin_x86_kernel(spec)?;
        out.push(CompiledDropInSlice {
            symbol: spec.symbol,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            code_bytes: x86_bytes,
            stack_bound_bytes: x86_stack,
            spec_id,
        });

        if spec.try_multi_isa {
            if let Ok(bundle) = lower_nssa_to_multi_target_npkg_v3(spec.nssa_src) {
                for slice in &bundle.slices {
                    let profile_opt = match slice.target {
                        MultiTargetSliceKind::Aarch64 => Some(NpkgCoreIsaProfile::Aarch64Neon),
                        MultiTargetSliceKind::Riscv64 => Some(NpkgCoreIsaProfile::Riscv64),
                        MultiTargetSliceKind::Wasm32 => Some(NpkgCoreIsaProfile::Wasm32),
                        MultiTargetSliceKind::X86_64 | MultiTargetSliceKind::RtlVerilog => None,
                    };
                    if let Some(isa_profile) = profile_opt {
                        if !slice.payload_bytes.is_empty() {
                            out.push(CompiledDropInSlice {
                                symbol: spec.symbol,
                                isa_profile,
                                code_bytes: slice.payload_bytes.clone(),
                                stack_bound_bytes: u32::try_from(slice.static_stack_bound_bytes)
                                    .unwrap_or(0),
                                spec_id,
                            });
                        }
                    }
                }
            }
        }
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DropInBindingMode {
    FullIsaAdmitted,
    IntegrityOnly,
}

impl DropInBindingMode {
    const fn c_open_fn(self) -> &'static str {
        match self {
            Self::FullIsaAdmitted => "noble_npkg_open_admitted_v3",
            Self::IntegrityOnly => "noble_npkg_open_integrity_v3",
        }
    }

    const fn rust_admit_fn(self) -> &'static str {
        match self {
            Self::FullIsaAdmitted => "noble_embed::npkg_v3::verify_npkg_v3_embed_admitted",
            Self::IntegrityOnly => {
                "noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit_integrity_only"
            }
        }
    }
}

#[derive(Clone, Copy)]
struct DropInBindingSymbol {
    symbol: &'static str,
    source_rel_path: &'static str,
    c_prototype: &'static str,
    doc: &'static str,
}

fn digest_only_binding_symbols(suite: DropInPackSuite) -> Vec<DropInBindingSymbol> {
    dropin_suite_kernel_specs(suite)
        .iter()
        .map(|spec| DropInBindingSymbol {
            symbol: spec.symbol,
            source_rel_path: spec.source_rel_path,
            c_prototype: spec.c_prototype,
            doc: spec.doc,
        })
        .collect()
}

fn behavioral_binding_symbols(suite: DropInPackSuite) -> Vec<DropInBindingSymbol> {
    canonical_dropin_suite_kernel_specs(suite)
        .iter()
        .map(|spec| DropInBindingSymbol {
            symbol: spec.symbol,
            source_rel_path: spec.source_rel_path,
            c_prototype: spec.c_prototype,
            doc: spec.doc,
        })
        .collect()
}

fn render_dropin_c_header(
    suite: DropInPackSuite,
    specs: &[DropInBindingSymbol],
    mode: DropInBindingMode,
) -> String {
    let slug = suite.as_str();
    let guard = slug.to_ascii_uppercase().replace('-', "_");
    let open_fn = mode.c_open_fn();
    let mut s = String::new();
    let _ = writeln!(
        s,
        "/* Auto-generated by Noble DropInPackSuite (`{slug}`). */"
    );
    let _ = writeln!(
        s,
        "/* Routes exclusively through audited `{open_fn}` (zero raw RX mapping). */"
    );
    let _ = writeln!(s, "#ifndef NOBLE_DROPIN_{guard}_H");
    let _ = writeln!(s, "#define NOBLE_DROPIN_{guard}_H");
    let _ = writeln!(s, "#include <stddef.h>");
    let _ = writeln!(s, "#include <stdint.h>");
    let _ = writeln!(s);
    let _ = writeln!(s, "typedef uint64_t noble_admitted_handle_t;");
    let _ = writeln!(s, "extern int32_t {open_fn}(");
    let _ = writeln!(s, "    const uint8_t *npkg_ptr, size_t npkg_len,");
    let _ = writeln!(
        s,
        "    const uint8_t *base_ndjson_ptr, size_t base_ndjson_len,"
    );
    let _ = writeln!(
        s,
        "    const void *expected_stmts_ptr, size_t expected_stmts_count,"
    );
    let _ = writeln!(
        s,
        "    const uint8_t *lms_pubkey_ptr, size_t lms_pubkey_len,"
    );
    let _ = writeln!(s, "    const uint8_t *lms_sig_ptr, size_t lms_sig_len,");
    let _ = writeln!(
        s,
        "    noble_admitted_handle_t *out_handle, void *out_summary);"
    );
    let _ = writeln!(
        s,
        "extern int32_t noble_npkg_admitted_close_v3(noble_admitted_handle_t handle);"
    );
    let _ = writeln!(s);
    for spec in specs {
        let _ = writeln!(s, "/* {} ({}) */", spec.doc, spec.source_rel_path);
        let _ = writeln!(s, "/* {} */", spec.c_prototype);
    }
    let _ = writeln!(s, "#endif /* NOBLE_DROPIN_{guard}_H */");
    s
}

fn render_dropin_rust_binding(
    suite: DropInPackSuite,
    specs: &[DropInBindingSymbol],
    mode: DropInBindingMode,
) -> String {
    let slug = suite.as_str();
    let open_fn = mode.c_open_fn();
    let rust_fn = mode.rust_admit_fn();
    let mut s = String::new();
    let _ = writeln!(s, "//! Auto-generated Rust drop-in binding for `{slug}`.");
    let _ = writeln!(s, "//! Admit strictly via `{rust_fn}`");
    let _ = writeln!(s, "//! or C-ABI `{open_fn}`.");
    let _ = writeln!(s, "pub const DROPIN_PACK_SLUG: &str = \"{slug}\";");
    let _ = writeln!(
        s,
        "pub const DROPIN_NPKG_FILENAME: &str = \"{}\";",
        suite.npkg_filename()
    );
    let _ = writeln!(s, "pub const DROPIN_SYMBOLS: &[&str] = &[");
    for spec in specs {
        let _ = writeln!(s, "    \"{}\",", spec.symbol);
    }
    let _ = writeln!(s, "];");
    s
}

fn render_dropin_go_binding(
    suite: DropInPackSuite,
    specs: &[DropInBindingSymbol],
    mode: DropInBindingMode,
) -> String {
    let slug = suite.as_str();
    let pkg = slug.replace('-', "");
    let open_fn = mode.c_open_fn();
    let mut s = String::new();
    let _ = writeln!(s, "// Auto-generated Go cgo binding for `{slug}`.");
    let _ = writeln!(s, "// Links against libnoble_verify_abi (`{open_fn}`).");
    let _ = writeln!(s, "package {pkg}");
    let _ = writeln!(s);
    let _ = writeln!(s, "// #cgo LDFLAGS: -lnoble_verify_abi");
    let _ = writeln!(s, "// #include \"../include/{slug}.h\"");
    let _ = writeln!(s, "import \"C\"");
    let _ = writeln!(s);
    let _ = writeln!(s, "const PackSlug = \"{slug}\"");
    let _ = writeln!(s, "const NpkgFilename = \"{}\"", suite.npkg_filename());
    let _ = writeln!(s, "var ExportedSymbols = []string{{");
    for spec in specs {
        let _ = writeln!(s, "\t\"{}\",", spec.symbol);
    }
    let _ = writeln!(s, "}}");
    s
}

fn render_dropin_bun_ts_binding(
    suite: DropInPackSuite,
    specs: &[DropInBindingSymbol],
    mode: DropInBindingMode,
) -> String {
    let slug = suite.as_str();
    let open_fn = mode.c_open_fn();
    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Auto-generated Bun TypeScript FFI binding for `{slug}`."
    );
    let _ = writeln!(
        s,
        "// Routes exclusively through `libnoble_verify_abi` (`{open_fn}`)."
    );
    let _ = writeln!(s, "import {{ dlopen, FFIType }} from \"bun:ffi\";");
    let _ = writeln!(s);
    let _ = writeln!(s, "export const DROPIN_PACK_SLUG = \"{slug}\" as const;");
    let _ = writeln!(
        s,
        "export const DROPIN_NPKG_FILENAME = \"{}\" as const;",
        suite.npkg_filename()
    );
    let _ = writeln!(s, "export const DROPIN_SYMBOLS = [");
    for spec in specs {
        let _ = writeln!(s, "  \"{}\",", spec.symbol);
    }
    let _ = writeln!(s, "] as const;");
    let _ = writeln!(s);
    let _ = writeln!(s, "export function openVerifyAbi(libPath: string) {{");
    let _ = writeln!(s, "  return dlopen(libPath, {{");
    let _ = writeln!(s, "    {open_fn}: {{");
    let _ = writeln!(
        s,
        concat!(
            "      args: [FFIType.ptr, FFIType.u64, FFIType.ptr, FFIType.u64, ",
            "FFIType.ptr, FFIType.u64, FFIType.ptr, FFIType.u64, ",
            "FFIType.ptr, FFIType.u64, FFIType.ptr, FFIType.ptr],"
        ),
    );
    let _ = writeln!(s, "      returns: FFIType.i32,");
    let _ = writeln!(s, "    }},");
    let _ = writeln!(s, "    noble_npkg_admitted_close_v3: {{");
    let _ = writeln!(s, "      args: [FFIType.u64],");
    let _ = writeln!(s, "      returns: FFIType.i32,");
    let _ = writeln!(s, "    }},");
    let _ = writeln!(s, "  }});");
    let _ = writeln!(s, "}}");
    s
}

fn write_pack_file(path: &Path, bytes: &[u8]) -> Result<(), FfiPackError> {
    write_regular_file_atomic_nofollow(path, bytes)
}

/// Build one of the 3 canonical keyless BLAKE3-pinned, O(1) `ByteArrayRef`-bound `.npkg` v3
/// drop-in packs (`NobleCrypto`, `NobleParse`, `NobleDbKernels`) into `out_dir`.
///
/// Emits:
/// - `<slug>.npkg` (Verus-compliant `.npkg` v3, fat multi-ISA where available)
/// - `pins/admission-policy.json` (`noble-npkg-v3-admission-policy/v1` + `bytearray_ref` bindings)
/// - `pins/pinned-spec-manifest.json` (`noble-pinned-spec-manifest/v2`)
/// - `proofs/base-checkpoint.ndjson` + `proofs/bytearray-ref/<isa>__<symbol>.nld1`
/// - `manifest.json` (`noble-dropin-ffi-pack/v1`, `execution_admitted: false`)
/// - C/Rust/Go/Bun bindings targeting `noble_npkg_open_admitted_v3` (zero `.mjs` files)
pub fn build_canonical_dropin_pack_suite(
    suite: DropInPackSuite,
    out_dir: &Path,
) -> Result<DropInPackBuildResult, FfiPackError> {
    let base = cached_bytearray_ref_base_env().map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_EMIT_FAILED,
            format!("failed loading Lean 4.35 ByteArrayRef base checkpoint: {e}"),
        )
    })?;
    build_canonical_dropin_pack_suite_with_base(suite, out_dir, &base.base_ndjson, &base.checkpoint)
}

/// Build a canonical drop-in pack suite using an explicit `base_ndjson` and `BaseEnvCheckpoint`.
pub fn build_canonical_dropin_pack_suite_with_base(
    suite: DropInPackSuite,
    out_dir: &Path,
    base_ndjson: &str,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<DropInPackBuildResult, FfiPackError> {
    ensure_private_stage0_work_dir(out_dir, true)?;
    let compiled_slices = compile_dropin_suite_slices(suite)?;
    if compiled_slices.is_empty() {
        return Err(FfiPackError::new(
            E_FFI_PACK_EMPTY_SELECTION,
            "drop-in pack suite produced zero compiled slices",
        ));
    }

    // Group slices by ISA profile so every ISA's symbols occupy one contiguous span in exec_text.
    let isa_order = [
        NpkgCoreIsaProfile::X86_64Baseline,
        NpkgCoreIsaProfile::Aarch64Neon,
        NpkgCoreIsaProfile::Riscv64,
        NpkgCoreIsaProfile::Wasm32,
    ];
    let mut by_isa: BTreeMap<u32, Vec<&CompiledDropInSlice>> = BTreeMap::new();
    for s in &compiled_slices {
        by_isa.entry(s.isa_profile.wire_id()).or_default().push(s);
    }

    let mut ordered_isa_groups: Vec<(NpkgCoreIsaProfile, Vec<&CompiledDropInSlice>)> = Vec::new();
    for profile in isa_order {
        if let Some(group) = by_isa.remove(&profile.wire_id()) {
            ordered_isa_groups.push((profile, group));
        }
    }
    let is_fat = ordered_isa_groups.len() > 1;
    let layout = if is_fat {
        NpkgFatLayoutMode::FatMultiIsa
    } else {
        NpkgFatLayoutMode::SingleIsa
    };

    let mut exec_text: Vec<u8> = Vec::new();
    let mut nfat_slices: Vec<(NpkgCoreIsaProfile, Vec<u8>)> = Vec::new();
    struct PreparedSymbol {
        symbol: &'static str,
        isa_profile: NpkgCoreIsaProfile,
        exec_offset: u32,
        size_bytes: u32,
        stack_bound_bytes: u32,
        spec_id: [u8; 32],
        bref_nld1: Vec<u8>,
    }
    let mut prepared: Vec<PreparedSymbol> = Vec::new();
    let mut isa_profile_names: Vec<String> = Vec::new();

    for (profile, group) in &ordered_isa_groups {
        isa_profile_names.push(profile.as_str().to_string());
        if !exec_text.is_empty() {
            let aligned = exec_text.len().div_ceil(16).saturating_mul(16);
            exec_text.resize(aligned, 0);
        }
        let slice_start = exec_text.len();
        for item in group {
            let sym_off = exec_text.len();
            exec_text.extend_from_slice(&item.code_bytes);
            let bref_nld1 = encode_bytearray_ref_nld1(
                base_checkpoint,
                DROPIN_PROOF_NS,
                DROPIN_BREF_SPEC,
                DROPIN_BREF_CODE_DEF,
                DROPIN_BREF_THM,
                &item.code_bytes,
            )
            .map_err(|e| FfiPackError::new(E_FFI_PACK_EMIT_FAILED, e))?;
            prepared.push(PreparedSymbol {
                symbol: item.symbol,
                isa_profile: *profile,
                exec_offset: u32::try_from(sym_off).map_err(|_| {
                    FfiPackError::new(E_FFI_PACK_EMIT_FAILED, "exec_offset overflow")
                })?,
                size_bytes: u32::try_from(item.code_bytes.len()).map_err(|_| {
                    FfiPackError::new(E_FFI_PACK_EMIT_FAILED, "size_bytes overflow")
                })?,
                stack_bound_bytes: item.stack_bound_bytes,
                spec_id: item.spec_id,
                bref_nld1,
            });
        }
        let slice_bytes = &exec_text[slice_start..];
        let payload_slice = match profile {
            NpkgCoreIsaProfile::X86_64Baseline
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Avx512Vl => {
                build_wx_clean_elf64(ELF_EM_X86_64, slice_bytes)
            }
            NpkgCoreIsaProfile::Aarch64Neon => build_wx_clean_elf64(ELF_EM_AARCH64, slice_bytes),
            NpkgCoreIsaProfile::Riscv64 => build_wx_clean_elf64(ELF_EM_RISCV, slice_bytes),
            NpkgCoreIsaProfile::Wasm32 => slice_bytes.to_vec(),
        };
        nfat_slices.push((*profile, payload_slice));
    }

    let payload_bytes = if is_fat {
        build_nfat_payload(&nfat_slices)
    } else {
        nfat_slices
            .into_iter()
            .next()
            .map(|(_, b)| b)
            .unwrap_or_default()
    };

    // Derive deterministic 4-layer bundle identities over all compiled symbols.
    let mut spec_h = blake3::Hasher::new();
    spec_h.update(b"noble-dropin-suite-spec/v1\0");
    spec_h.update(suite.as_str().as_bytes());
    for p in &prepared {
        spec_h.update(&p.spec_id);
    }
    let bundle_spec_id = *spec_h.finalize().as_bytes();

    let mut contract_h = blake3::Hasher::new();
    contract_h.update(b"noble-dropin-suite-contract/v1\0");
    contract_h.update(&bundle_spec_id);
    for p in &prepared {
        contract_h.update(p.symbol.as_bytes());
        contract_h.update(&[0u8]);
    }
    let bundle_contract_id = *contract_h.finalize().as_bytes();

    let mut abi_h = blake3::Hasher::new();
    abi_h.update(b"noble-dropin-suite-abi/v1\0");
    abi_h.update(&bundle_contract_id);
    for isa in &isa_profile_names {
        abi_h.update(isa.as_bytes());
        abi_h.update(&[0u8]);
    }
    let bundle_abi_id = *abi_h.finalize().as_bytes();

    let meta_json = json!({
        "schema": DROPIN_KEYLESS_FFI_SCHEMA_V1,
        "suite": suite.as_str(),
        "isa_profiles": isa_profile_names,
        "symbol_count": prepared.len(),
        "execution_admitted": false,
    });
    let meta_bytes = serde_json::to_vec(&meta_json)
        .map_err(|e| FfiPackError::new(E_FFI_PACK_IO, format!("serialize meta JSON: {e}")))?;

    let build_syms: Vec<NpkgV3BuildSymbol<'_>> = prepared
        .iter()
        .map(|p| NpkgV3BuildSymbol {
            name: p.symbol,
            exec_offset: p.exec_offset,
            size_bytes: p.size_bytes,
            stack_bound_bytes: p.stack_bound_bytes,
            isa_profile: p.isa_profile,
            spec_id: p.spec_id,
            target_root: DROPIN_BREF_THM_QUAL,
            nld1_bytes: &p.bref_nld1,
        })
        .collect();

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: bundle_spec_id,
        contract_id: bundle_contract_id,
        abi_id: bundle_abi_id,
        metadata_bytes: &meta_bytes,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload_bytes,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("build_npkg_v3_bytes failed for {}: {e}", suite.as_str()),
        )
    })?;

    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("structural verification failed for {}: {e}", suite.as_str()),
        )
    })?;

    // Derive canonical meaning-closure pin ONCE for native single-payload ByteArrayRef.
    let limits = bytearray_ref_kernel_limits();
    let bref_stmt =
        build_app_const_stmt_ast(DROPIN_PROOF_NS, DROPIN_BREF_SPEC, DROPIN_BREF_CODE_DEF);
    let bref_mc_pin = derive_delta_meaning_closure_blake3(
        base_checkpoint,
        &prepared[0].bref_nld1,
        &bref_stmt,
        DROPIN_BREF_CODE_DEF_QUAL,
        ByteListLayout::Blake3ByteArrayRef,
        limits,
    )
    .map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_EMIT_FAILED,
            format!(
                "failed deriving ByteArrayRef meaning closure: {}: {}",
                e.code, e.message
            ),
        )
    })?;

    // Write single-payload pack files into out_dir (zero sidecar .nld1 duplication).
    let npkg_filename = suite.npkg_filename();
    let npkg_path = out_dir.join(npkg_filename);
    write_pack_file(&npkg_path, &npkg_bytes)?;
    write_pack_file(
        &out_dir.join("proofs/base-checkpoint.ndjson"),
        base_ndjson.as_bytes(),
    )?;

    let bref_stmt_json = stmt_ast_to_policy_json(&bref_stmt);
    let bref_mc_hex = encode_hex(&bref_mc_pin);

    let mut policy_syms = Vec::with_capacity(prepared.len());
    let mut pinned_syms = Vec::with_capacity(prepared.len());
    for p in &prepared {
        let embedded_nld1_b3 = encode_hex(blake3::hash(&p.bref_nld1).as_bytes());
        policy_syms.push(json!({
            "isa_profile": p.isa_profile.as_str(),
            "symbol": p.symbol,
            "target_root": DROPIN_BREF_THM_QUAL,
            "code_def": DROPIN_BREF_CODE_DEF_QUAL,
            "code_layout": "blake3_bytearray_ref",
            "meaning_closure_blake3": bref_mc_hex,
            "expected_statement": bref_stmt_json,
        }));
        pinned_syms.push(json!({
            "isa_profile": p.isa_profile.as_str(),
            "symbol": p.symbol,
            "spec_id": encode_hex(&p.spec_id),
            "size_bytes": p.size_bytes,
            "stack_bound_bytes": p.stack_bound_bytes,
            "embedded_nld1_blake3": embedded_nld1_b3,
            "bytearray_ref_nld1_blake3": embedded_nld1_b3,
        }));
    }

    let admission_policy_val = json!({
        "schema": DROPIN_ADMISSION_POLICY_SCHEMA_V1,
        "suite": suite.as_str(),
        "npkg_filename": npkg_filename,
        "base_closure_blake3": encode_hex(&base_checkpoint.closure_blake3()),
        "symbols": policy_syms,
    });
    let admission_policy_path = out_dir.join("pins/admission-policy.json");
    let admission_policy_bytes = serde_json::to_vec_pretty(&admission_policy_val).map_err(|e| {
        FfiPackError::new(E_FFI_PACK_IO, format!("serialize admission policy: {e}"))
    })?;
    write_pack_file(&admission_policy_path, &admission_policy_bytes)?;

    let npkg_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let pinned_spec_val = json!({
        "schema": DROPIN_PINNED_SPEC_SCHEMA_V2,
        "suite": suite.as_str(),
        "npkg_filename": npkg_filename,
        "expected_npkg_blake3": npkg_blake3,
        "expected_spec_id": encode_hex(view.spec_id()),
        "expected_contract_id": encode_hex(view.contract_id()),
        "expected_abi_id": encode_hex(view.abi_id()),
        "expected_exec_text_blake3": encode_hex(view.exec_text_blake3()),
        "expected_artifact_blake3": encode_hex(view.artifact_blake3()),
        "expected_proof_table_blake3": encode_hex(view.proof_table_blake3()),
        "base_closure_blake3": encode_hex(&base_checkpoint.closure_blake3()),
        "symbols": pinned_syms,
    });
    let pinned_spec_manifest_path = out_dir.join("pins/pinned-spec-manifest.json");
    let pinned_spec_bytes = serde_json::to_vec_pretty(&pinned_spec_val).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("serialize pinned spec manifest: {e}"),
        )
    })?;
    write_pack_file(&pinned_spec_manifest_path, &pinned_spec_bytes)?;

    // Emit C / Rust / Go / Bun TypeScript bindings (zero .mjs files!).
    let slug = suite.as_str();
    let binding_syms = digest_only_binding_symbols(suite);
    write_pack_file(
        &out_dir.join(format!("include/{slug}.h")),
        render_dropin_c_header(suite, &binding_syms, DropInBindingMode::IntegrityOnly).as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.rs")),
        render_dropin_rust_binding(suite, &binding_syms, DropInBindingMode::IntegrityOnly)
            .as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.go")),
        render_dropin_go_binding(suite, &binding_syms, DropInBindingMode::IntegrityOnly).as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.bun.ts")),
        render_dropin_bun_ts_binding(suite, &binding_syms, DropInBindingMode::IntegrityOnly)
            .as_bytes(),
    )?;

    let manifest_val = json!({
        "schema": DROPIN_KEYLESS_FFI_SCHEMA_V1,
        "package_name": slug,
        "npkg_filename": npkg_filename,
        "npkg_v3_blake3": npkg_blake3,
        "spec_id": encode_hex(view.spec_id()),
        "contract_id": encode_hex(view.contract_id()),
        "abi_id": encode_hex(view.abi_id()),
        "expected_exec_text_blake3": encode_hex(view.exec_text_blake3()),
        "expected_artifact_blake3": encode_hex(view.artifact_blake3()),
        "proof_table_blake3": encode_hex(view.proof_table_blake3()),
        "is_fat_multi_isa": view.is_fat_multi_isa(),
        "isa_profiles": isa_profile_names,
        "symbol_count": prepared.len(),
        "admission_policy_rel_path": "pins/admission-policy.json",
        "pinned_spec_manifest_rel_path": "pins/pinned-spec-manifest.json",
        "execution_admitted": false,
    });
    let manifest_path = out_dir.join("manifest.json");
    let manifest_bytes = serde_json::to_vec_pretty(&manifest_val)
        .map_err(|e| FfiPackError::new(E_FFI_PACK_IO, format!("serialize pack manifest: {e}")))?;
    write_pack_file(&manifest_path, &manifest_bytes)?;

    Ok(DropInPackBuildResult {
        suite,
        out_dir: out_dir.to_path_buf(),
        npkg_path,
        admission_policy_path,
        pinned_spec_manifest_path,
        manifest_path,
        npkg_blake3,
        spec_id: encode_hex(view.spec_id()),
        contract_id: encode_hex(view.contract_id()),
        abi_id: encode_hex(view.abi_id()),
        symbol_count: prepared.len(),
        isa_profiles: isa_profile_names,
        execution_admitted: false,
    })
}

const MAX_POLICY_UNIVERSE_LEVEL: u64 = 64;

fn parse_policy_level_value(v: &Value, depth: usize) -> Result<OptionBNoStdLevelAst, FfiPackError> {
    if depth > 64 {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "admission policy level nesting depth exceeded",
        ));
    }
    if let Some(n) = v.as_u64() {
        if n > MAX_POLICY_UNIVERSE_LEVEL || depth.saturating_add(n as usize) > 64 {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("universe level {n} exceeds max allowed {MAX_POLICY_UNIVERSE_LEVEL}"),
            ));
        }
        let mut lvl = OptionBNoStdLevelAst::Zero;
        for _ in 0..n {
            lvl = OptionBNoStdLevelAst::Succ(Box::new(lvl));
        }
        return Ok(lvl);
    }
    if let Some(obj) = v.as_object() {
        if obj.len() != 1 {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "universe level object must have exactly one key",
            ));
        }
        if let Some(inner) = obj.get("succ") {
            return Ok(OptionBNoStdLevelAst::Succ(Box::new(
                parse_policy_level_value(inner, depth + 1)?,
            )));
        }
        if let Some(p) = obj.get("param").and_then(Value::as_str) {
            return Ok(OptionBNoStdLevelAst::Param(p.to_string()));
        }
        if let Some(arr) = obj.get("max").and_then(Value::as_array) {
            if arr.len() == 2 {
                return Ok(OptionBNoStdLevelAst::Max(
                    Box::new(parse_policy_level_value(&arr[0], depth + 1)?),
                    Box::new(parse_policy_level_value(&arr[1], depth + 1)?),
                ));
            }
        }
        if let Some(arr) = obj.get("imax").and_then(Value::as_array) {
            if arr.len() == 2 {
                return Ok(OptionBNoStdLevelAst::IMax(
                    Box::new(parse_policy_level_value(&arr[0], depth + 1)?),
                    Box::new(parse_policy_level_value(&arr[1], depth + 1)?),
                ));
            }
        }
    }
    Err(FfiPackError::new(
        E_FFI_PACK_INVALID_MANIFEST,
        "invalid universe level in admission policy",
    ))
}

fn require_exact_json_keys(
    obj: &serde_json::Map<String, Value>,
    expected: &[&str],
    ctx: &str,
) -> Result<(), FfiPackError> {
    if obj.len() != expected.len() || !expected.iter().all(|k| obj.contains_key(*k)) {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("ambiguous or unexpected keys in {ctx}; expected exact keys {expected:?}"),
        ));
    }
    Ok(())
}

fn parse_policy_binder_obj(
    inner: &serde_json::Map<String, Value>,
    label: &str,
    depth: usize,
) -> Result<(Box<OptionBNoStdExprAst>, Box<OptionBNoStdExprAst>), FfiPackError> {
    if inner.len() != 2 || !inner.contains_key("body") {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("statement {label} must have exact keys (ty|type, body)"),
        ));
    }
    let ty_val = match (inner.get("ty"), inner.get("type")) {
        (Some(v), None) | (None, Some(v)) => v,
        _ => {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("statement {label} must specify exactly one of `ty` or `type`"),
            ));
        }
    };
    let body_val = inner.get("body").ok_or_else(|| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("statement {label} missing body"),
        )
    })?;
    Ok((
        Box::new(parse_policy_stmt_value(ty_val, depth + 1)?),
        Box::new(parse_policy_stmt_value(body_val, depth + 1)?),
    ))
}

fn parse_policy_stmt_value(v: &Value, depth: usize) -> Result<OptionBNoStdExprAst, FfiPackError> {
    if depth > 64 {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "admission policy statement AST depth exceeded",
        ));
    }
    let Some(obj) = v.as_object() else {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            "admission policy statement AST node must be a JSON object",
        ));
    };
    if obj.contains_key("const") {
        let Some(c) = obj.get("const").and_then(Value::as_str) else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement const value must be a string",
            ));
        };
        if obj.len() == 1 {
            return Ok(OptionBNoStdExprAst::Const(c.to_string()));
        }
        require_exact_json_keys(obj, &["const", "levels"], "const statement AST")?;
        let Some(lvls) = obj.get("levels").and_then(Value::as_array) else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement const levels must be an array",
            ));
        };
        let mut out = Vec::with_capacity(lvls.len());
        for lv in lvls {
            out.push(parse_policy_level_value(lv, depth + 1)?);
        }
        return Ok(OptionBNoStdExprAst::ConstLevels(c.to_string(), out));
    }
    if obj.len() != 1 {
        return Err(FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("ambiguous statement AST object with {} keys", obj.len()),
        ));
    }
    if let Some(app_v) = obj.get("app") {
        let Some(app) = app_v.as_object() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement app must be an object",
            ));
        };
        require_exact_json_keys(app, &["fn", "arg"], "app statement AST")?;
        let f = &app["fn"];
        let a = &app["arg"];
        return Ok(OptionBNoStdExprAst::App(
            Box::new(parse_policy_stmt_value(f, depth + 1)?),
            Box::new(parse_policy_stmt_value(a, depth + 1)?),
        ));
    }
    if let Some(n_v) = obj.get("bvar") {
        let Some(n) = n_v.as_u64() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement bvar must be an unsigned integer",
            ));
        };
        return Ok(OptionBNoStdExprAst::BVar(n));
    }
    if let Some(n_v) = obj.get("sort") {
        let Some(n) = n_v.as_u64() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement sort must be an unsigned integer",
            ));
        };
        if n > MAX_POLICY_UNIVERSE_LEVEL {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("statement sort level {n} exceeds max {MAX_POLICY_UNIVERSE_LEVEL}"),
            ));
        }
        return Ok(OptionBNoStdExprAst::Sort(n));
    }
    if let Some(s_v) = obj.get("nat") {
        let Some(s) = s_v.as_str() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement nat must be a string",
            ));
        };
        return Ok(OptionBNoStdExprAst::NatVal(s.to_string()));
    }
    if let Some(s_v) = obj.get("str") {
        let Some(s) = s_v.as_str() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement str must be a string",
            ));
        };
        return Ok(OptionBNoStdExprAst::StrVal(s.to_string()));
    }
    if let Some(lam_v) = obj.get("lam") {
        let Some(lam) = lam_v.as_object() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement lam must be an object",
            ));
        };
        let (ty, body) = parse_policy_binder_obj(lam, "lam", depth)?;
        return Ok(OptionBNoStdExprAst::Lam { ty, body });
    }
    if let Some(fa_v) = obj.get("forall") {
        let Some(fa) = fa_v.as_object() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement forall must be an object",
            ));
        };
        let (ty, body) = parse_policy_binder_obj(fa, "forall", depth)?;
        return Ok(OptionBNoStdExprAst::ForallE { ty, body });
    }
    if let Some(let_v) = obj.get("let") {
        let Some(le) = let_v.as_object() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement let must be an object",
            ));
        };
        require_exact_json_keys(le, &["ty", "val", "body"], "let statement AST")?;
        return Ok(OptionBNoStdExprAst::LetE {
            ty: Box::new(parse_policy_stmt_value(&le["ty"], depth + 1)?),
            val: Box::new(parse_policy_stmt_value(&le["val"], depth + 1)?),
            body: Box::new(parse_policy_stmt_value(&le["body"], depth + 1)?),
        });
    }
    if let Some(proj_v) = obj.get("proj") {
        let Some(pr) = proj_v.as_object() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement proj must be an object",
            ));
        };
        require_exact_json_keys(
            pr,
            &["type_name", "idx", "struct_expr"],
            "proj statement AST",
        )?;
        let Some(type_name) = pr["type_name"].as_str() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement proj.type_name must be a string",
            ));
        };
        let Some(idx) = pr["idx"].as_u64() else {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "statement proj.idx must be an unsigned integer",
            ));
        };
        return Ok(OptionBNoStdExprAst::Proj {
            type_name: type_name.to_string(),
            idx,
            struct_expr: Box::new(parse_policy_stmt_value(&pr["struct_expr"], depth + 1)?),
        });
    }
    Err(FfiPackError::new(
        E_FFI_PACK_INVALID_MANIFEST,
        format!("unsupported admission policy statement AST node: {v}"),
    ))
}

fn decode_policy_hex32(raw: &str, label: &str) -> Result<[u8; 32], FfiPackError> {
    validate_lower_hex32(raw, label)?;
    decode_hex32_strict(raw).map_err(|_| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("invalid 64-hex digest for `{label}`"),
        )
    })
}

fn read_json_file_checked(path: &Path, label: &str) -> Result<Value, FfiPackError> {
    let raw = read_regular_file_bounded(path, MAX_MANIFEST_BYTES, label)?;
    let text = std::str::from_utf8(&raw).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("{label} invalid UTF-8: {e}"),
        )
    })?;
    reject_duplicate_json_keys(
        text,
        E_FFI_PACK_INVALID_MANIFEST,
        E_FFI_PACK_INVALID_MANIFEST,
    )
    .map_err(|(code, msg)| FfiPackError::new(code, format!("{label}: {msg}")))?;
    serde_json::from_str(text).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_MANIFEST,
            format!("{label} invalid JSON: {e}"),
        )
    })
}

fn require_path_outside_pack_dir(
    pack_dir: &Path,
    oob_path: &Path,
    label: &str,
) -> Result<(), FfiPackError> {
    reject_symlink_in_path(oob_path, false).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("{label} `{}` symlink forbidden: {e}", oob_path.display()),
        )
    })?;
    let canon_pack = fs::canonicalize(pack_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed canonicalizing pack_dir `{}`: {e}",
                pack_dir.display()
            ),
        )
    })?;
    let canon_oob = fs::canonicalize(oob_path).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed canonicalizing {label} `{}`: {e}",
                oob_path.display()
            ),
        )
    })?;
    if canon_oob.starts_with(&canon_pack) {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            format!(
                "{label} `{}` must reside out-of-band outside pack_dir `{}`",
                oob_path.display(),
                pack_dir.display()
            ),
        ));
    }
    Ok(())
}

/// Fail-closed Gate-17 + O(1) `ByteArrayRef` code-digest-binding verifier using **out-of-band**
/// consumer-supplied trust anchors (`oob_pins_path`, `oob_policy_path`, and
/// `expected_base_closure_blake3`).
///
/// Enforces:
/// 1. `oob_pins_path` and `oob_policy_path` reside outside `pack_dir` and are symlink-free.
/// 2. Exact `expected_base_closure_blake3` match against `proofs/base-checkpoint.ndjson`, pins,
///    and policy.
/// 3. Exact pin verification of `expected_npkg_blake3`, `expected_spec_id`,
///    `expected_contract_id`, `expected_abi_id`, `expected_exec_text_blake3`,
///    `expected_artifact_blake3`, `expected_proof_table_blake3`, and every symbol's
///    `bytearray_ref_nld1_blake3` (rejecting duplicate `(isa, symbol)` entries fail-closed).
/// 4. Real Gate-17 `verify_npkg_v3_embed_admitted` + O(1) `ByteArrayRef` replay (`< 500` CIC
///    steps).
///
/// Because drop-in packs carry `Eq c c` reflexivity deltas (code-digest binding only, NOT
/// semantic refinement), the returned sealed [`DropInPackAdmissionReport`] ALWAYS reports
/// `admitted: false`, `spec_verified: false`, `integrity_bound: true`,
/// `bytearray_ref_digest_bound: true`, `evidence_tier: "CODE_DIGEST_BOUND_ONLY"`,
/// `self_attested_in_bundle_only: false`, and `authenticated: true`.
pub fn verify_dropin_pack_suite_with_out_of_band_pins(
    pack_dir: &Path,
    oob_pins_path: &Path,
    oob_policy_path: &Path,
    expected_base_closure_blake3: &str,
) -> Result<DropInPackAdmissionReport, FfiPackError> {
    validate_lower_hex32(expected_base_closure_blake3, "expected_base_closure_blake3")?;
    verify_existing_dir_no_symlinks(pack_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("drop-in pack dir failed symlink audit: {e}"),
        )
    })?;
    require_path_outside_pack_dir(pack_dir, oob_pins_path, "oob_pins_path")?;
    require_path_outside_pack_dir(pack_dir, oob_policy_path, "oob_policy_path")?;
    verify_dropin_pack_suite_inner(
        pack_dir,
        oob_pins_path,
        oob_policy_path,
        Some(expected_base_closure_blake3),
        false,
    )
}

/// Alias for [`verify_dropin_pack_suite_with_out_of_band_pins`].
pub fn verify_dropin_pack_suite_with_consumer_pins(
    pack_dir: &Path,
    expected_pins_path: &Path,
    expected_policy_path: &Path,
    expected_base_closure_blake3: &str,
) -> Result<DropInPackAdmissionReport, FfiPackError> {
    verify_dropin_pack_suite_with_out_of_band_pins(
        pack_dir,
        expected_pins_path,
        expected_policy_path,
        expected_base_closure_blake3,
    )
}

/// Self-attested in-bundle integrity-only verifier for a canonical drop-in pack directory
/// produced by [`build_canonical_dropin_pack_suite`].
///
/// Reads `pins/pinned-spec-manifest.json` and `pins/admission-policy.json` from inside `pack_dir`
/// and therefore ALWAYS reports `self_attested_in_bundle_only: true`, `authenticated: false`,
/// `admitted: false`, `spec_verified: false`, `integrity_bound: true`,
/// `bytearray_ref_digest_bound: true`, and `evidence_tier: "CODE_DIGEST_BOUND_ONLY"`.
///
/// For consumer-authenticated out-of-band verification, call
/// [`verify_dropin_pack_suite_with_out_of_band_pins`] instead.
pub fn verify_dropin_pack_suite_admitted(
    pack_dir: &Path,
) -> Result<DropInPackAdmissionReport, FfiPackError> {
    verify_existing_dir_no_symlinks(pack_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("drop-in pack dir failed symlink audit: {e}"),
        )
    })?;
    let in_bundle_pins = pack_dir.join("pins/pinned-spec-manifest.json");
    let in_bundle_policy = pack_dir.join("pins/admission-policy.json");
    verify_dropin_pack_suite_inner(pack_dir, &in_bundle_pins, &in_bundle_policy, None, true)
}

fn verify_dropin_pack_suite_inner(
    pack_dir: &Path,
    pins_path: &Path,
    policy_path: &Path,
    oob_base_closure_blake3: Option<&str>,
    self_attested_in_bundle_only: bool,
) -> Result<DropInPackAdmissionReport, FfiPackError> {
    let manifest_val = read_json_file_checked(&pack_dir.join("manifest.json"), "manifest.json")?;
    let pins_val = read_json_file_checked(pins_path, "pinned-spec-manifest.json")?;
    let policy_val = read_json_file_checked(policy_path, "admission-policy.json")?;

    if manifest_val.get("schema").and_then(Value::as_str) != Some(DROPIN_KEYLESS_FFI_SCHEMA_V1) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "manifest.json schema mismatch",
        ));
    }
    if manifest_val
        .get("execution_admitted")
        .and_then(Value::as_bool)
        != Some(false)
    {
        return Err(FfiPackError::new(
            E_FFI_PACK_FORGED_ADMISSION,
            "manifest.json must pin execution_admitted=false",
        ));
    }
    if pins_val.get("schema").and_then(Value::as_str) != Some(DROPIN_PINNED_SPEC_SCHEMA_V2) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "pinned-spec-manifest.json schema mismatch",
        ));
    }
    if policy_val.get("schema").and_then(Value::as_str) != Some(DROPIN_ADMISSION_POLICY_SCHEMA_V1) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "admission-policy.json schema mismatch",
        ));
    }

    let suite_str = pins_val
        .get("suite")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing suite",
            )
        })?;
    let suite = DropInPackSuite::parse_name(suite_str)?;
    let npkg_filename = pins_val
        .get("npkg_filename")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing npkg_filename",
            )
        })?;
    if manifest_val.get("package_name").and_then(Value::as_str) != Some(suite.as_str())
        || manifest_val.get("npkg_filename").and_then(Value::as_str) != Some(npkg_filename)
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "manifest.json package_name/npkg_filename disagrees with pinned-spec-manifest",
        ));
    }
    if policy_val.get("suite").and_then(Value::as_str) != Some(suite.as_str())
        || policy_val.get("npkg_filename").and_then(Value::as_str) != Some(npkg_filename)
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "admission-policy.json suite/npkg_filename disagrees with pinned-spec-manifest",
        ));
    }
    let npkg_rel = validate_safe_rel_path(npkg_filename, "npkg_filename")?;
    let npkg_bytes =
        read_regular_file_bounded(&pack_dir.join(npkg_rel), MAX_PACK_FILE_BYTES, npkg_filename)?;
    let actual_npkg_b3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let expected_npkg_b3 = pins_val
        .get("expected_npkg_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_npkg_blake3",
            )
        })?;
    check_digest_eq(
        &actual_npkg_b3,
        expected_npkg_b3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_npkg_blake3 mismatch",
    )?;

    let expected_spec_id = decode_policy_hex32(
        pins_val
            .get("expected_spec_id")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_spec_id",
    )?;
    let expected_contract_id_hex = pins_val
        .get("expected_contract_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_contract_id",
            )
        })?;
    let _ = decode_policy_hex32(expected_contract_id_hex, "expected_contract_id")?;
    let expected_abi_id_hex = pins_val
        .get("expected_abi_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_abi_id",
            )
        })?;
    let _ = decode_policy_hex32(expected_abi_id_hex, "expected_abi_id")?;
    let expected_exec_b3 = decode_policy_hex32(
        pins_val
            .get("expected_exec_text_blake3")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_exec_text_blake3",
    )?;
    let expected_art_b3 = decode_policy_hex32(
        pins_val
            .get("expected_artifact_blake3")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_artifact_blake3",
    )?;
    let expected_proof_table_b3_hex = pins_val
        .get("expected_proof_table_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_proof_table_blake3",
            )
        })?;
    let _ = decode_policy_hex32(expected_proof_table_b3_hex, "expected_proof_table_blake3")?;
    let expected_base_closure = pins_val
        .get("base_closure_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing base_closure_blake3",
            )
        })?;
    validate_lower_hex32(expected_base_closure, "base_closure_blake3")?;
    let pol_base = policy_val
        .get("base_closure_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "admission-policy missing base_closure_blake3",
            )
        })?;
    validate_lower_hex32(pol_base, "admission-policy base_closure_blake3")?;
    check_digest_eq(
        pol_base,
        expected_base_closure,
        E_DROPIN_PACK_PIN_MISMATCH,
        "admission-policy base_closure_blake3 disagrees with pinned-spec-manifest",
    )?;
    if let Some(oob_base) = oob_base_closure_blake3 {
        check_digest_eq(
            expected_base_closure,
            oob_base,
            E_DROPIN_PACK_PIN_MISMATCH,
            "pinned-spec-manifest base_closure_blake3 disagrees with out-of-band expected_base_closure_blake3",
        )?;
    }

    // Build BaseEnvCheckpoint from proofs/base-checkpoint.ndjson and pin closure digest.
    let base_bytes = read_regular_file_bounded(
        &pack_dir.join("proofs/base-checkpoint.ndjson"),
        MAX_PACK_FILE_BYTES,
        "proofs/base-checkpoint.ndjson",
    )?;
    let limits = bytearray_ref_kernel_limits();
    let base_cp = checkpoint_base_env(
        &base_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_ADMISSION_FAILED,
            format!("base checkpoint invalid: {}: {}", e.code, e.message),
        )
    })?;
    let actual_base_closure = encode_hex(&base_cp.closure_blake3());
    check_digest_eq(
        &actual_base_closure,
        expected_base_closure,
        E_DROPIN_PACK_PIN_MISMATCH,
        "base_closure_blake3 mismatch",
    )?;
    if let Some(oob_base) = oob_base_closure_blake3 {
        check_digest_eq(
            &actual_base_closure,
            oob_base,
            E_DROPIN_PACK_PIN_MISMATCH,
            "actual base_closure_blake3 disagrees with out-of-band pin",
        )?;
    }

    // Parse per-symbol expected spec_ids and ByteArrayRef digests from pinned-spec-manifest.json
    // (fail-closed on duplicate (isa, sym) entries!).
    let mut expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]> = BTreeMap::new();
    let mut expected_bref_digests: BTreeMap<(String, String), String> = BTreeMap::new();
    let pinned_sym_arr = pins_val
        .get("symbols")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest symbols empty",
            )
        })?;
    for entry in pinned_sym_arr {
        let isa = entry
            .get("isa_profile")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "pinned symbol missing isa_profile",
                )
            })?;
        let sym = entry.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "pinned symbol missing symbol")
        })?;
        let sid = decode_policy_hex32(
            entry.get("spec_id").and_then(Value::as_str).unwrap_or(""),
            "symbol.spec_id",
        )?;
        let key = (isa.to_string(), sym.to_string());
        if expected_symbol_spec_ids.insert(key.clone(), sid).is_some() {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate pinned symbol entry ({isa}, {sym})"),
            ));
        }
        if let Some(bref_hex) = entry
            .get("embedded_nld1_blake3")
            .or_else(|| entry.get("bytearray_ref_nld1_blake3"))
            .and_then(Value::as_str)
        {
            validate_lower_hex32(bref_hex, "embedded_nld1_blake3")?;
            expected_bref_digests.insert(key, bref_hex.to_string());
        }
    }

    // Parse consumer statements and native Gate-17 code bindings from policy JSON
    // (fail-closed on duplicate (isa, sym) entries!).
    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let mut symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let policy_sym_arr = policy_val
        .get("symbols")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "admission-policy symbols empty",
            )
        })?;
    for entry in policy_sym_arr {
        let isa = entry
            .get("isa_profile")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "policy entry missing isa_profile",
                )
            })?;
        let sym = entry.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "policy entry missing symbol")
        })?;
        let code_def = entry
            .get("code_def")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "policy entry missing code_def")
            })?;
        let layout_str = entry
            .get("code_layout")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "policy entry missing code_layout",
                )
            })?;
        let code_layout = match layout_str {
            "flat_u8" => ByteListLayout::FlatU8,
            "chunked_list_u8" => ByteListLayout::ChunkedListU8,
            "blake3_bytearray_ref" => ByteListLayout::Blake3ByteArrayRef,
            other => {
                return Err(FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    format!("unsupported code_layout `{other}`"),
                ));
            }
        };
        if code_layout != ByteListLayout::Blake3ByteArrayRef {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_BYTEARRAY_REF_FAILED,
                format!(
                    "canonical drop-in pack requires single-payload blake3_bytearray_ref layout \
                     for ({isa}, {sym}), got `{layout_str}`"
                ),
            ));
        }
        let mc_b3 = decode_policy_hex32(
            entry
                .get("meaning_closure_blake3")
                .and_then(Value::as_str)
                .unwrap_or(""),
            "meaning_closure_blake3",
        )?;
        let stmt_val = entry.get("expected_statement").ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "policy entry missing expected_statement",
            )
        })?;
        let stmt_ast = parse_policy_stmt_value(stmt_val, 0)?;
        let key = (isa.to_string(), sym.to_string());
        if expected_statements.insert(key.clone(), stmt_ast).is_some() {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate admission-policy symbol entry ({isa}, {sym})"),
            ));
        }
        symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: code_def.to_string(),
                code_layout,
                meaning_closure_blake3: mc_b3,
            },
        );
    }

    // Run single-payload REAL Gate-17 `verify_npkg_v3_embed_admitted` over native
    // `ByteListLayout::Blake3ByteArrayRef` embedded NPTB proofs (< 500 CIC steps/symbol)!
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(expected_spec_id),
        expected_exec_text_blake3: Some(expected_exec_b3),
        expected_artifact_blake3: Some(expected_art_b3),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base_cp,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits,
    };
    let t_bref = Instant::now();
    let admitted =
        verify_npkg_v3_and_admit_integrity_only(&npkg_bytes, &auth, &policy).map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_ADMISSION_FAILED,
                format!(
                    "Gate-17 verify_npkg_v3_and_admit_integrity_only rejected pack: {}: {}",
                    e.code, e.message
                ),
            )
        })?;
    let bref_us = u64::try_from(t_bref.elapsed().as_micros()).unwrap_or(u64::MAX);
    let inner = admitted.view();
    if admitted.semantics_class() != ProofSemanticsClass::IntegrityByteBindingOnly
        || !inner.code_bound()
        || !inner.authenticated()
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_ADMISSION_FAILED,
            "Gate-17 integrity replay did not yield code_bound=true && authenticated=true",
        ));
    }

    // Enforce contract_id, abi_id, and proof_table_blake3 pins fail-closed!
    let view = admitted.view().structure();
    let actual_contract_id_hex = encode_hex(view.contract_id());
    let actual_abi_id_hex = encode_hex(view.abi_id());
    let actual_proof_table_b3_hex = encode_hex(view.proof_table_blake3());
    check_digest_eq(
        &actual_contract_id_hex,
        expected_contract_id_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_contract_id mismatch",
    )?;
    check_digest_eq(
        &actual_abi_id_hex,
        expected_abi_id_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_abi_id mismatch",
    )?;
    check_digest_eq(
        &actual_proof_table_b3_hex,
        expected_proof_table_b3_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_proof_table_blake3 mismatch",
    )?;
    if expected_symbol_spec_ids.len() != view.proof_entries().len()
        || expected_statements.len() != view.proof_entries().len()
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "pinned/policy symbol count disagrees with .npkg v3 proof_entries count",
        ));
    }

    // Audit O(1) ByteArrayRef CIC step budget + embedded NLD1 pins directly from Gate-17 receipts.
    let mut max_bref_steps: u64 = 0;
    let mut bref_count: usize = 0;
    let mut isa_set: BTreeSet<String> = BTreeSet::new();
    for rep in admitted.view().replayed_symbols() {
        let isa_name = rep.isa_profile().as_str().to_string();
        isa_set.insert(isa_name.clone());
        let key = (isa_name, rep.symbol_name().to_string());
        if let Some(expected_br_hex) = expected_bref_digests.get(&key) {
            let actual_br_hex = encode_hex(rep.nld1_blake3());
            check_digest_eq(
                &actual_br_hex,
                expected_br_hex,
                E_DROPIN_PACK_PIN_MISMATCH,
                &format!("embedded_nld1_blake3 mismatch for ({}, {})", key.0, key.1),
            )?;
        }
        let steps = rep.kernel_report().steps_used();
        if steps == 0 || steps >= BYTEARRAY_REF_MAX_CIC_STEPS {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_BYTEARRAY_REF_FAILED,
                format!(
                    "O(1) ByteArrayRef CIC steps {steps} outside 1..{BYTEARRAY_REF_MAX_CIC_STEPS}"
                ),
            ));
        }
        max_bref_steps = max_bref_steps.max(steps);
        bref_count = bref_count.saturating_add(1);
    }
    if bref_count != view.proof_entries().len() {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_BYTEARRAY_REF_FAILED,
            "ByteArrayRef verified count mismatch",
        ));
    }

    // Strictly honest report: Eq c c reflexivity deltas prove code-digest binding ONLY,
    // NEVER semantic refinement or execution admission!
    Ok(DropInPackAdmissionReport {
        schema: DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1,
        suite,
        npkg_filename: npkg_filename.to_string(),
        npkg_blake3: actual_npkg_b3,
        spec_id: encode_hex(view.spec_id()),
        contract_id: actual_contract_id_hex,
        abi_id: actual_abi_id_hex,
        base_closure_blake3: actual_base_closure,
        admitted: false,
        spec_verified: false,
        integrity_bound: true,
        bytearray_ref_digest_bound: true,
        evidence_tier: DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY,
        self_attested_in_bundle_only,
        code_bound: true,
        authenticated: !self_attested_in_bundle_only,
        independent_kernel_verified: false,
        symbol_count: view.symbols().len(),
        replayed_symbol_count: inner.replayed_symbol_count(),
        isa_profiles: isa_set.into_iter().collect(),
        bytearray_ref_verified_count: bref_count,
        max_bytearray_ref_cic_steps: max_bref_steps,
        bytearray_ref_replay_us: bref_us,
    })
}

// ============================================================================
// Track V15-P2: Genuine Behavioral `SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA` Tier
//   (`build_behavioral_spec_verified_dropin_pack` +
//    `verify_behavioral_dropin_pack_with_out_of_band_policy`)
// ============================================================================

const MAX_LEAN_TOOLCHAIN_FILE_BYTES: u64 = 512 * 1024 * 1024;
const MAX_OLEAN_FILE_BYTES: u64 = 64 * 1024 * 1024;

const CANONICAL_DROPIN_CLOSURE_OLEANS: &[&str] = &[
    "NobleMemSem.olean",
    "X86_64MemSem.olean",
    "NobleCanonicalX86Sem.olean",
    "NobleByteArrayReflectSem.olean",
    "NobleCanonicalIsaBase.olean",
    "NobleCanonicalDropInPacks.olean",
];

struct VerifiedLean435Toolchain {
    lean_bin_dir: PathBuf,
    toolchain_pinned: bool,
}

/// Verify the Lean 4.35 toolchain directory (`lean`, `leanexport`, `libleanshared.so`, and
/// `libInit_shared.so`) strictly via `O_NOFOLLOW` + symlink-free path audit against compiled-in
/// `noble-pcc` BLAKE3 pins. Fails closed (`E_DROPIN_PACK_PIN_MISMATCH`) if the core Lean 4.35
/// shared libraries (`libleanshared.so` / `libInit_shared.so`) disagree with compiled-in pins,
/// and records exact full-4-binary match in `toolchain_pinned`.
fn verify_pinned_lean435_toolchain_nofollow(
    lean_bin: &Path,
) -> Result<VerifiedLean435Toolchain, FfiPackError> {
    verify_existing_dir_no_symlinks(lean_bin).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "Lean 4.35 bin dir `{}` symlink forbidden: {e}",
                lean_bin.display()
            ),
        )
    })?;
    let canon_bin = fs::canonicalize(lean_bin).map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "failed canonicalizing Lean 4.35 bin dir `{}`: {e}",
                lean_bin.display()
            ),
        )
    })?;
    verify_existing_dir_no_symlinks(&canon_bin).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "canonical Lean 4.35 bin dir `{}` symlink forbidden: {e}",
                canon_bin.display()
            ),
        )
    })?;
    let lean_bytes = read_regular_file_bounded(
        &canon_bin.join("lean"),
        MAX_LEAN_TOOLCHAIN_FILE_BYTES,
        "lean",
    )?;
    let export_bytes = read_regular_file_bounded(
        &canon_bin.join("leanexport"),
        MAX_LEAN_TOOLCHAIN_FILE_BYTES,
        "leanexport",
    )?;
    let lean_root = canon_bin.parent().ok_or_else(|| {
        FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "Lean 4.35 bin dir has no parent directory for lib/lean/libleanshared.so",
        )
    })?;
    let lib_lean_dir = lean_root.join("lib/lean");
    verify_existing_dir_no_symlinks(&lib_lean_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "Lean 4.35 lib dir `{}` symlink forbidden: {e}",
                lib_lean_dir.display()
            ),
        )
    })?;
    let lib_bytes = read_regular_file_bounded(
        &lib_lean_dir.join("libleanshared.so"),
        MAX_LEAN_TOOLCHAIN_FILE_BYTES,
        "libleanshared.so",
    )?;
    let init_bytes = read_regular_file_bounded(
        &lib_lean_dir.join("libInit_shared.so"),
        MAX_LEAN_TOOLCHAIN_FILE_BYTES,
        "libInit_shared.so",
    )?;
    let lib_b3 = encode_hex(blake3::hash(&lib_bytes).as_bytes());
    check_digest_eq(
        &lib_b3,
        PINNED_LIBLEANSHARED_435_BLAKE3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "Lean 4.35 libleanshared.so disagrees with compiled-in noble-pcc pin",
    )?;
    let init_b3 = encode_hex(blake3::hash(&init_bytes).as_bytes());
    check_digest_eq(
        &init_b3,
        PINNED_LIBINIT_SHARED_435_BLAKE3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "Lean 4.35 libInit_shared.so disagrees with compiled-in noble-pcc pin",
    )?;
    let lean_b3 = encode_hex(blake3::hash(&lean_bytes).as_bytes());
    let export_b3 = encode_hex(blake3::hash(&export_bytes).as_bytes());
    let toolchain_pinned =
        lean_b3 == PINNED_LEAN_435_BINARY_BLAKE3 && export_b3 == PINNED_LEANEXPORT_435_BLAKE3;
    Ok(VerifiedLean435Toolchain {
        lean_bin_dir: canon_bin,
        toolchain_pinned,
    })
}

struct PrivateWorkDirGuard {
    root: PathBuf,
    readonly_subdirs: Vec<PathBuf>,
}

impl PrivateWorkDirGuard {
    fn create(prefix: &str) -> Result<Self, FfiPackError> {
        let seq = STAGE0_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let root = env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
        ensure_private_stage0_work_dir(&root, true)?;
        Ok(Self {
            root,
            readonly_subdirs: Vec::new(),
        })
    }

    fn path(&self) -> &Path {
        &self.root
    }

    fn register_readonly_subdir(&mut self, dir: PathBuf) {
        self.readonly_subdirs.push(dir);
    }
}

impl Drop for PrivateWorkDirGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        for dir in &self.readonly_subdirs {
            let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

struct VerifiedCanonicalDropInOleans {
    canon_dir: PathBuf,
    combined_blake3: [u8; 32],
    files: Vec<(&'static str, Vec<u8>)>,
}

fn load_verified_canonical_dropin_oleans(
    olean_dir: &Path,
) -> Result<VerifiedCanonicalDropInOleans, FfiPackError> {
    verify_existing_dir_no_symlinks(olean_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "canonical drop-in olean_dir `{}` symlink forbidden: {e}",
                olean_dir.display()
            ),
        )
    })?;
    let canon_dir = fs::canonicalize(olean_dir).map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "failed canonicalizing olean_dir `{}`: {e}",
                olean_dir.display()
            ),
        )
    })?;
    verify_existing_dir_no_symlinks(&canon_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "canonical olean_dir `{}` symlink forbidden: {e}",
                canon_dir.display()
            ),
        )
    })?;
    let mut files = Vec::with_capacity(CANONICAL_DROPIN_CLOSURE_OLEANS.len());
    let mut h = blake3::Hasher::new();
    h.update(b"noble-canonical-dropin-closure-oleans/v1\0");
    for &name in CANONICAL_DROPIN_CLOSURE_OLEANS {
        let bytes = read_regular_file_bounded(&canon_dir.join(name), MAX_OLEAN_FILE_BYTES, name)?;
        hash_length_prefixed(&mut h, name.as_bytes());
        hash_length_prefixed(&mut h, &bytes);
        files.push((name, bytes));
    }
    Ok(VerifiedCanonicalDropInOleans {
        canon_dir,
        combined_blake3: *h.finalize().as_bytes(),
        files,
    })
}

fn stage_canonical_dropin_oleans_readonly(
    guard: &mut PrivateWorkDirGuard,
    oleans: &VerifiedCanonicalDropInOleans,
) -> Result<PathBuf, FfiPackError> {
    let staged_dir = guard.path().join("staged-oleans");
    ensure_private_stage0_work_dir(&staged_dir, true)?;
    for (name, bytes) in &oleans.files {
        let dest = staged_dir.join(name);
        write_regular_file_atomic_nofollow(&dest, bytes)?;
        #[cfg(unix)]
        fs::set_permissions(&dest, fs::Permissions::from_mode(0o400)).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!("failed setting 0o400 on staged `{}`: {e}", dest.display()),
            )
        })?;
    }
    #[cfg(unix)]
    fs::set_permissions(&staged_dir, fs::Permissions::from_mode(0o500)).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed setting 0o500 on staged olean dir `{}`: {e}",
                staged_dir.display()
            ),
        )
    })?;
    guard.register_readonly_subdir(staged_dir.clone());
    Ok(staged_dir)
}

fn find_behavioral_lean_bin_dir() -> Option<PathBuf> {
    for var in ["NOBLE_LEAN_BIN_DIR", "NOBLE_TOOLCHAIN_DIR"] {
        if let Some(dir) = env::var_os(var).filter(|v| !v.is_empty()) {
            let p = PathBuf::from(dir);
            if p.join("lean").is_file() && p.join("leanexport").is_file() {
                return Some(p);
            }
        }
    }
    if let Some(paths) = env::var_os("PATH") {
        for dir in env::split_paths(&paths) {
            if dir.join("lean").is_file() && dir.join("leanexport").is_file() {
                return Some(dir);
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".local/share/noble-lean-4.35.0/bin");
        if candidate.join("lean").is_file() && candidate.join("leanexport").is_file() {
            return Some(candidate);
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BehavioralBaseKind {
    CanonicalDropIn,
    Ext6DecodedLoop,
    Ext6DecodedBuf,
    Ext5Scalar,
}

impl BehavioralBaseKind {
    fn from_pinned_closure(hex: &str) -> Option<Self> {
        if hex == PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3 {
            Some(Self::CanonicalDropIn)
        } else if hex == PINNED_EXT6_MEANING_BLAKE3 {
            Some(Self::Ext6DecodedLoop)
        } else if hex == PINNED_EXT6_BUF_CERT_MEANING_BLAKE3 {
            Some(Self::Ext6DecodedBuf)
        } else if hex == PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3 {
            Some(Self::Ext5Scalar)
        } else {
            None
        }
    }

    const fn lean_module(self) -> &'static str {
        match self {
            Self::CanonicalDropIn => "NobleCanonicalDropInPacks",
            Self::Ext6DecodedLoop | Self::Ext6DecodedBuf => "NobleNativeRefineExt6",
            Self::Ext5Scalar => "NobleNativeRefineExt5",
        }
    }

    const fn base_roots(self) -> &'static [&'static str] {
        match self {
            Self::CanonicalDropIn => &[
                "NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_of_validate",
                "UInt8.instOfNat",
            ],
            Self::Ext6DecodedLoop => &[
                "NobleNativeExt6.ext6DecodedLoopCert_of_validate",
                "Decidable.decide",
                "UInt8.instOfNat",
                "BitVec.instOfNat",
            ],
            Self::Ext6DecodedBuf => &[
                "NobleNativeExt6.ext6BufKernelCert_of_validate",
                "Decidable.decide",
                "UInt8.instOfNat",
                "BitVec.instOfNat",
            ],
            Self::Ext5Scalar => &[
                "NobleNativeExt5.behavioralScalarKernelCert_of_validate",
                "Decidable.decide",
                "UInt8.instOfNat",
                "BitVec.instOfNat",
            ],
        }
    }

    const fn required_head_predicate(self) -> &'static str {
        match self {
            Self::CanonicalDropIn => "NobleCanonicalDropInPacks.CanonicalDropInBehavioralCert",
            Self::Ext6DecodedLoop => "NobleNativeExt6.Ext6DecodedLoopCert",
            Self::Ext6DecodedBuf => "NobleNativeExt6.Ext6BufKernelCert",
            Self::Ext5Scalar => "NobleNativeExt5.BehavioralScalarKernelCert",
        }
    }

    const fn required_arity(self) -> usize {
        match self {
            Self::CanonicalDropIn | Self::Ext6DecodedLoop => 2,
            Self::Ext6DecodedBuf | Self::Ext5Scalar => 3,
        }
    }

    const fn evidence_tier(self) -> &'static str {
        match self {
            Self::CanonicalDropIn => DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA,
            Self::Ext6DecodedLoop | Self::Ext6DecodedBuf | Self::Ext5Scalar => {
                DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_EXT6
            }
        }
    }
}

const CANONICAL_DROPIN_SPEC_CTOR_PREFIX: &str = "NobleCanonicalDropInPacks.CanonicalDropInSpecId.";

const CANONICAL_DROPIN_SPEC_CTORS: &[&str] = &[
    "blake3GMixStep",
    "chacha20QrMix",
    "fnv1aStepU64",
    "ctEqMaskU64",
    "poly1305ClampR",
    "http1CrlfTag",
    "http1IsTcharMask",
    "dnsLabelHeaderCheck",
    "utf8IsAsciiWord",
    "resp2PrefixClassify",
    "varintU64Class",
    "adler32WordMix",
    "btreeKeyCmpU64",
    "crc32XorMixU64",
    "pageSlotBoundsOk",
];

fn is_valid_canonical_dropin_spec_ctor(full_const_name: &str) -> bool {
    let Some(suffix) = full_const_name.strip_prefix(CANONICAL_DROPIN_SPEC_CTOR_PREFIX) else {
        return false;
    };
    CANONICAL_DROPIN_SPEC_CTORS.contains(&suffix)
}

fn export_pinned_behavioral_base_ndjson(
    staged_olean_dir: &Path,
    kind: BehavioralBaseKind,
) -> Result<(Vec<u8>, bool), FfiPackError> {
    let lean_bin = find_behavioral_lean_bin_dir().ok_or_else(|| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            "Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR/PATH",
        )
    })?;
    let tc = verify_pinned_lean435_toolchain_nofollow(&lean_bin)?;
    let out = Command::new(tc.lean_bin_dir.join("leanexport"))
        .env_clear()
        .arg(kind.lean_module())
        .arg("--")
        .args(kind.base_roots())
        .env("LEAN_PATH", staged_olean_dir)
        .env("PATH", &tc.lean_bin_dir)
        .output()
        .map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                format!("failed running leanexport for behavioral base checkpoint: {e}"),
            )
        })?;
    if !out.status.success() {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "leanexport failed for {}: {}",
                kind.lean_module(),
                String::from_utf8_lossy(&out.stderr)
            ),
        ));
    }
    Ok((out.stdout, tc.toolchain_pinned))
}

fn is_forbidden_reflexivity_name(name: &str) -> bool {
    name == "Eq"
        || name == "Eq.refl"
        || name.starts_with("NobleDropInPack")
        || name.starts_with("NobleEvolveAuto")
        || name.contains("CodeBoundChunked")
        || name.contains("CodeBoundFlat")
        || name.contains("codeSpecByteArrayRef")
        || name.contains("codeSpecChunked")
        || name.contains("Ext6ByteArrayRefO1Cert")
        || name.contains("BehavioralHintLoopCert")
}

fn collect_dropin_stmt_consts(ast: &OptionBNoStdExprAst, out: &mut BTreeSet<String>) {
    match ast {
        OptionBNoStdExprAst::Const(s) | OptionBNoStdExprAst::ConstLevels(s, _) => {
            out.insert(s.clone());
        }
        OptionBNoStdExprAst::App(f, a) => {
            collect_dropin_stmt_consts(f, out);
            collect_dropin_stmt_consts(a, out);
        }
        OptionBNoStdExprAst::Lam { ty, body } | OptionBNoStdExprAst::ForallE { ty, body } => {
            collect_dropin_stmt_consts(ty, out);
            collect_dropin_stmt_consts(body, out);
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            collect_dropin_stmt_consts(ty, out);
            collect_dropin_stmt_consts(val, out);
            collect_dropin_stmt_consts(body, out);
        }
        OptionBNoStdExprAst::Proj {
            type_name,
            idx: _,
            struct_expr,
        } => {
            out.insert(type_name.clone());
            collect_dropin_stmt_consts(struct_expr, out);
        }
        OptionBNoStdExprAst::BVar(_)
        | OptionBNoStdExprAst::Sort(_)
        | OptionBNoStdExprAst::NatVal(_)
        | OptionBNoStdExprAst::StrVal(_) => {}
    }
}

fn decompose_app_spine(
    mut expr: &OptionBNoStdExprAst,
) -> Option<(&str, Vec<&OptionBNoStdExprAst>)> {
    let mut rev_args: Vec<&OptionBNoStdExprAst> = Vec::new();
    let mut hops = 0usize;
    while hops < 64 {
        match expr {
            OptionBNoStdExprAst::App(f, a) => {
                rev_args.push(a.as_ref());
                expr = f.as_ref();
                hops = hops.saturating_add(1);
            }
            OptionBNoStdExprAst::Const(s) | OptionBNoStdExprAst::ConstLevels(s, _) => {
                rev_args.reverse();
                return Some((s.as_str(), rev_args));
            }
            OptionBNoStdExprAst::ForallE { ty: _, body: _ }
            | OptionBNoStdExprAst::Lam { ty: _, body: _ }
            | OptionBNoStdExprAst::LetE {
                ty: _,
                val: _,
                body: _,
            }
            | OptionBNoStdExprAst::Proj {
                type_name: _,
                idx: _,
                struct_expr: _,
            }
            | OptionBNoStdExprAst::BVar(_)
            | OptionBNoStdExprAst::Sort(_)
            | OptionBNoStdExprAst::NatVal(_)
            | OptionBNoStdExprAst::StrVal(_) => return None,
        }
    }
    None
}

fn validate_behavioral_statement_not_reflexive(
    stmt: &OptionBNoStdExprAst,
    target_root: &str,
    code_def: &str,
    code_layout: ByteListLayout,
    base_kind: BehavioralBaseKind,
    expected_canonical_ctor: Option<&str>,
) -> Result<(), FfiPackError> {
    let tier = base_kind.evidence_tier();
    if is_forbidden_reflexivity_name(target_root) || is_forbidden_reflexivity_name(code_def) {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "reflexivity/digest-only identifier (`{target_root}` / `{code_def}`) \
                 is permanently forbidden from {tier}"
            ),
        ));
    }
    if code_layout == ByteListLayout::Blake3ByteArrayRef {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "digest-only blake3_bytearray_ref layout cannot mint {tier}; \
                 requires decoded machine-byte behavioral refinement"
            ),
        ));
    }
    let mut consts = BTreeSet::new();
    collect_dropin_stmt_consts(stmt, &mut consts);
    if let Some(bad) = consts.iter().find(|c| is_forbidden_reflexivity_name(c)) {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "expected_statement references forbidden reflexivity/digest-only constant `{bad}`"
            ),
        ));
    }
    let required_head = base_kind.required_head_predicate();
    let required_arity = base_kind.required_arity();
    let Some((actual_head, args)) = decompose_app_spine(stmt) else {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "expected_statement MUST be a direct App spine rooted at `{required_head}` \
                 (ForallE/Lam/LetE/non-App roots are forbidden)"
            ),
        ));
    };
    if actual_head != required_head {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "expected_statement head predicate `{actual_head}` != required compiled-in \
                 behavioral refinement predicate `{required_head}`"
            ),
        ));
    }
    if args.len() != required_arity {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "expected_statement arity {} != required arity {required_arity} for `{required_head}`",
                args.len()
            ),
        ));
    }
    let arg0_matches_code_def = matches!(
        args.first(),
        Some(OptionBNoStdExprAst::Const(name) | OptionBNoStdExprAst::ConstLevels(name, _))
            if name == code_def
    );
    if !arg0_matches_code_def {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
            format!(
                "expected_statement argument 0 MUST be exact Const(`{code_def}`), \
                 not an arbitrary nested/displaced reference"
            ),
        ));
    }
    if base_kind == BehavioralBaseKind::CanonicalDropIn {
        if code_layout != ByteListLayout::FlatU8 {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
                "CanonicalDropInBehavioralCert requires FlatU8 code layout",
            ));
        }
        let arg1_name = match args.get(1) {
            Some(OptionBNoStdExprAst::Const(name) | OptionBNoStdExprAst::ConstLevels(name, _)) => {
                name.as_str()
            }
            _ => {
                return Err(FfiPackError::new(
                    E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
                    "expected_statement argument 1 MUST be an exact closed \
                     NobleCanonicalDropInPacks.CanonicalDropInSpecId constructor",
                ));
            }
        };
        if !is_valid_canonical_dropin_spec_ctor(arg1_name) {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
                format!(
                    "expected_statement argument 1 `{arg1_name}` is not a valid closed \
                     NobleCanonicalDropInPacks.CanonicalDropInSpecId constructor"
                ),
            ));
        }
        if let Some(exp_ctor) = expected_canonical_ctor {
            let expected_full = format!("{CANONICAL_DROPIN_SPEC_CTOR_PREFIX}{exp_ctor}");
            if arg1_name != expected_full {
                return Err(FfiPackError::new(
                    E_DROPIN_PACK_PIN_MISMATCH,
                    format!(
                        "expected_statement argument 1 `{arg1_name}` disagrees with required \
                         symbol-bound spec constructor `{expected_full}`"
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Untrusted `noble-lower` backend selected per canonical drop-in kernel (all emitted bytes
/// are strictly verified fail-closed by `NobleCanonicalDropInPacks.validateCanonicalDropIn`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CanonicalDropInBackend {
    FastCodegen,
    Superopt,
}

/// Real domain kernel specification verified on `NobleCanonicalIsaBase` + `NobleCanonicalDropInPacks`.
struct CanonicalDropInKernelSpec {
    symbol: &'static str,
    lean_spec_ctor: &'static str,
    backend: CanonicalDropInBackend,
    source_rel_path: &'static str,
    c_prototype: &'static str,
    doc: &'static str,
    nssa_src: &'static str,
}

const CANONICAL_CRYPTO_KERNELS: &[CanonicalDropInKernelSpec] = &[
    CanonicalDropInKernelSpec {
        symbol: "noble_blake3_g_mix_step",
        lean_spec_ctor: "blake3GMixStep",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_blake3_g_mix_step.nssa",
        c_prototype:
            "uint64_t noble_blake3_g_mix_step(uint64_t a, uint64_t b, uint64_t d, uint64_t m);",
        doc: "BLAKE3 32-bit ARX quarter-mix step: rotr32(d ^ (a + b + m), 16).",
        nssa_src: concat!(
            "fn noble_blake3_g_mix_step(%a: i64, %b: i64, %d: i64, %m: i64) -> i64 {\n",
            "  %mask32 = const 0xffffffff\n",
            "  %c16 = const 16\n",
            "  %t0 = i64.add %a, %b\n",
            "  %t1 = i64.add %t0, %m\n",
            "  %t2 = i64.xor %d, %t1\n",
            "  %x = i64.and %t2, %mask32\n",
            "  %lo = i64.shr %x, %c16\n",
            "  %hi0 = i64.shl %x, %c16\n",
            "  %hi = i64.and %hi0, %mask32\n",
            "  %out = i64.or %lo, %hi\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_chacha20_qr_mix",
        lean_spec_ctor: "chacha20QrMix",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_chacha20_qr_mix.nssa",
        c_prototype:
            "uint64_t noble_chacha20_qr_mix(uint64_t a, uint64_t b, uint64_t c, uint64_t d);",
        doc: "RFC 8439 ChaCha20 chained ARX quarter-round mix step (rotl16 + rotl12).",
        nssa_src: concat!(
            "fn noble_chacha20_qr_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n",
            "  %mask32 = const 0xffffffff\n",
            "  %c16 = const 16\n",
            "  %c12 = const 12\n",
            "  %c20 = const 20\n",
            "  %a1 = i64.add %a, %b\n",
            "  %dx = i64.xor %d, %a1\n",
            "  %d0 = i64.and %dx, %mask32\n",
            "  %d_lo = i64.shr %d0, %c16\n",
            "  %d_hi0 = i64.shl %d0, %c16\n",
            "  %d_hi = i64.and %d_hi0, %mask32\n",
            "  %d1 = i64.or %d_lo, %d_hi\n",
            "  %c1 = i64.add %c, %d1\n",
            "  %bx = i64.xor %b, %c1\n",
            "  %b0 = i64.and %bx, %mask32\n",
            "  %b_hi0 = i64.shl %b0, %c12\n",
            "  %b_hi = i64.and %b_hi0, %mask32\n",
            "  %b_lo = i64.shr %b0, %c20\n",
            "  %b1 = i64.or %b_hi, %b_lo\n",
            "  ret %b1\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_fnv1a_step_u64",
        lean_spec_ctor: "fnv1aStepU64",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_fnv1a_step_u64.nssa",
        c_prototype: "uint64_t noble_fnv1a_step_u64(uint64_t hash, uint64_t byte_val);",
        doc: "Exact 64-bit FNV-1a hash step: (h ^ (b & 0xff)) * 0x100000001b3.",
        nssa_src: concat!(
            "fn noble_fnv1a_step_u64(%h: i64, %b: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %prime = const 0x100000001b3\n",
            "  %lo = i64.and %b, %mff\n",
            "  %x = i64.xor %h, %lo\n",
            "  %out = i64.mul %x, %prime\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_ct_eq_mask_u64",
        lean_spec_ctor: "ctEqMaskU64",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_ct_eq_mask_u64.nssa",
        c_prototype: "uint64_t noble_ct_eq_mask_u64(uint64_t a, uint64_t b);",
        doc: "Branchless constant-time equality bitmask (0xffffffffffffffff if a == b else 0).",
        nssa_src: concat!(
            "fn noble_ct_eq_mask_u64(%a: i64, %b: i64) -> i64 {\n",
            "  %z = const 0\n",
            "  %diff = i64.xor %a, %b\n",
            "  %eq = i64.eq %diff, %z\n",
            "  %mask = i64.sub %z, %eq\n",
            "  ret %mask\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_poly1305_clamp_r",
        lean_spec_ctor: "poly1305ClampR",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_poly1305_clamp_r.nssa",
        c_prototype: "uint64_t noble_poly1305_clamp_r(uint64_t r_word, uint64_t is_high);",
        doc: "Exact RFC 8439 Poly1305 r low/high 64-bit clamp.",
        nssa_src: concat!(
            "fn noble_poly1305_clamp_r(%r: i64, %is_high: i64) -> i64 {\n",
            "  %z = const 0\n",
            "  %c1 = const 1\n",
            "  %base_mask = const 0x0ffffffc0fffffff\n",
            "  %nz = i64.ne %is_high, %z\n",
            "  %sh = i64.shl %nz, %c1\n",
            "  %clr = i64.or %sh, %nz\n",
            "  %mask = i64.xor %base_mask, %clr\n",
            "  %out = i64.and %r, %mask\n",
            "  ret %out\n",
            "}\n",
        ),
    },
];

const CANONICAL_PARSE_KERNELS: &[CanonicalDropInKernelSpec] = &[
    CanonicalDropInKernelSpec {
        symbol: "noble_http1_crlf_tag",
        lean_spec_ctor: "http1CrlfTag",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_http1_crlf_tag.nssa",
        c_prototype: "uint64_t noble_http1_crlf_tag(uint64_t word16_le);",
        doc: "Exact HTTP/1.1 CRLF (0x0a0d LE) wire delimiter detector.",
        nssa_src: concat!(
            "fn noble_http1_crlf_tag(%w: i64) -> i64 {\n",
            "  %m16 = const 0xffff\n",
            "  %crlf = const 0x0a0d\n",
            "  %lo = i64.and %w, %m16\n",
            "  %eq = i64.eq %lo, %crlf\n",
            "  ret %eq\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_http1_is_tchar_mask",
        lean_spec_ctor: "http1IsTcharMask",
        backend: CanonicalDropInBackend::Superopt,
        source_rel_path: "kernels/canonical_dropin/noble_http1_is_tchar_mask.nssa",
        c_prototype: "uint64_t noble_http1_is_tchar_mask(uint64_t byte_val);",
        doc: "Exact RFC 9110 section 5.6.2 HTTP token byte (tchar) branchless classifier.",
        nssa_src: concat!(
            "fn noble_http1_is_tchar_mask(%raw: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %c64 = const 64\n",
            "  %c128 = const 128\n",
            "  %c1 = const 1\n",
            "  %lo_mask = const 0x03ff6cfa00000000\n",
            "  %hi_mask = const 0x57ffffffc7fffffe\n",
            "  %b = i64.and %raw, %mff\n",
            "  %in_lo = i64.ult %b, %c64\n",
            "  %lo_bit0 = i64.shr %lo_mask, %b\n",
            "  %lo_bit = i64.and %lo_bit0, %c1\n",
            "  %lo_ok = i64.and %lo_bit, %in_lo\n",
            "  %in_hi_lt = i64.ult %b, %c128\n",
            "  %is_hi = i64.xor %in_hi_lt, %in_lo\n",
            "  %b_hi = i64.sub %b, %c64\n",
            "  %hi_bit0 = i64.shr %hi_mask, %b_hi\n",
            "  %hi_bit = i64.and %hi_bit0, %c1\n",
            "  %hi_ok = i64.and %hi_bit, %is_hi\n",
            "  %out = i64.or %lo_ok, %hi_ok\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_dns_label_header_check",
        lean_spec_ctor: "dnsLabelHeaderCheck",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_dns_label_header_check.nssa",
        c_prototype: "uint64_t noble_dns_label_header_check(uint64_t byte_val);",
        doc: "RFC 1035 DNS label header classifier (0=root, 1=label 1..63, 2=ptr, 3=reserved).",
        nssa_src: concat!(
            "fn noble_dns_label_header_check(%raw: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %z = const 0\n",
            "  %c63 = const 63\n",
            "  %c64 = const 64\n",
            "  %mc0 = const 0xc0\n",
            "  %c1 = const 1\n",
            "  %c3 = const 3\n",
            "  %b = i64.and %raw, %mff\n",
            "  %gt0 = i64.ult %z, %b\n",
            "  %le63 = i64.ule %b, %c63\n",
            "  %is_lbl = i64.and %gt0, %le63\n",
            "  %ge64 = i64.ule %c64, %b\n",
            "  %top2 = i64.and %b, %mc0\n",
            "  %is_ptr = i64.eq %top2, %mc0\n",
            "  %ptr_tag = i64.shl %is_ptr, %c1\n",
            "  %t1 = i64.or %is_lbl, %ptr_tag\n",
            "  %not_ptr = i64.ne %top2, %mc0\n",
            "  %is_res = i64.and %ge64, %not_ptr\n",
            "  %res_tag = i64.mul %is_res, %c3\n",
            "  %out = i64.or %t1, %res_tag\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_utf8_is_ascii_word",
        lean_spec_ctor: "utf8IsAsciiWord",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_utf8_is_ascii_word.nssa",
        c_prototype: "uint64_t noble_utf8_is_ascii_word(uint64_t word64);",
        doc: "SWAR 8-byte UTF-8 ASCII fast-path detector ((w & 0x8080808080808080) == 0).",
        nssa_src: concat!(
            "fn noble_utf8_is_ascii_word(%w: i64) -> i64 {\n",
            "  %mask = const 0x8080808080808080\n",
            "  %z = const 0\n",
            "  %hi = i64.and %w, %mask\n",
            "  %ok = i64.eq %hi, %z\n",
            "  ret %ok\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_resp2_prefix_classify",
        lean_spec_ctor: "resp2PrefixClassify",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_resp2_prefix_classify.nssa",
        c_prototype: "uint64_t noble_resp2_prefix_classify(uint64_t byte_val);",
        doc: "RESP2 wire type-prefix byte classifier (+=1, -=2, :=3, $=4, *=5, else 0).",
        nssa_src: concat!(
            "fn noble_resp2_prefix_classify(%raw: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %c_plus = const 0x2b\n",
            "  %c_minus = const 0x2d\n",
            "  %c_colon = const 0x3a\n",
            "  %c_dollar = const 0x24\n",
            "  %c_star = const 0x2a\n",
            "  %c1 = const 1\n",
            "  %c2 = const 2\n",
            "  %c3 = const 3\n",
            "  %c5 = const 5\n",
            "  %b = i64.and %raw, %mff\n",
            "  %t1 = i64.eq %b, %c_plus\n",
            "  %e2 = i64.eq %b, %c_minus\n",
            "  %s2 = i64.shl %e2, %c1\n",
            "  %t2 = i64.or %t1, %s2\n",
            "  %e3 = i64.eq %b, %c_colon\n",
            "  %s3 = i64.mul %e3, %c3\n",
            "  %t3 = i64.or %t2, %s3\n",
            "  %e4 = i64.eq %b, %c_dollar\n",
            "  %s4 = i64.shl %e4, %c2\n",
            "  %t4 = i64.or %t3, %s4\n",
            "  %e5 = i64.eq %b, %c_star\n",
            "  %s5 = i64.mul %e5, %c5\n",
            "  %out = i64.or %t4, %s5\n",
            "  ret %out\n",
            "}\n",
        ),
    },
];

const CANONICAL_DB_KERNELS: &[CanonicalDropInKernelSpec] = &[
    CanonicalDropInKernelSpec {
        symbol: "noble_varint_u64_class",
        lean_spec_ctor: "varintU64Class",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_varint_u64_class.nssa",
        c_prototype: "uint64_t noble_varint_u64_class(uint64_t byte_val);",
        doc: "7-bit varint continuation-bit & payload extractor ((cont << 8) | (b & 0x7f)).",
        nssa_src: concat!(
            "fn noble_varint_u64_class(%raw: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %m80 = const 0x80\n",
            "  %m7f = const 0x7f\n",
            "  %z = const 0\n",
            "  %c8 = const 8\n",
            "  %b = i64.and %raw, %mff\n",
            "  %hi = i64.and %b, %m80\n",
            "  %cont = i64.ne %hi, %z\n",
            "  %cont_sh = i64.shl %cont, %c8\n",
            "  %pay = i64.and %b, %m7f\n",
            "  %out = i64.or %cont_sh, %pay\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_adler32_word_mix",
        lean_spec_ctor: "adler32WordMix",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_adler32_word_mix.nssa",
        c_prototype:
            "uint64_t noble_adler32_word_mix(uint64_t s1, uint64_t s2, uint64_t byte_val);",
        doc: "RFC 1950 Adler-32 accumulator step returning ((s2' << 32) | s1').",
        nssa_src: concat!(
            "fn noble_adler32_word_mix(%s1: i64, %s2: i64, %byte: i64) -> i64 {\n",
            "  %mff = const 0xff\n",
            "  %m32 = const 0xffffffff\n",
            "  %c32 = const 32\n",
            "  %b = i64.and %byte, %mff\n",
            "  %s1a = i64.add %s1, %b\n",
            "  %s1n = i64.and %s1a, %m32\n",
            "  %s2a = i64.add %s2, %s1n\n",
            "  %s2n = i64.and %s2a, %m32\n",
            "  %s2_hi = i64.shl %s2n, %c32\n",
            "  %out = i64.or %s2_hi, %s1n\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_btree_key_cmp_u64",
        lean_spec_ctor: "btreeKeyCmpU64",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_btree_key_cmp_u64.nssa",
        c_prototype: "int64_t noble_btree_key_cmp_u64(uint64_t a, uint64_t b);",
        doc: "Unsigned 64-bit B-tree key comparator (-1 if a < b, 0 if a == b, 1 if a > b).",
        nssa_src: concat!(
            "fn noble_btree_key_cmp_u64(%a: i64, %b: i64) -> i64 {\n",
            "  %gt = i64.ult %b, %a\n",
            "  %lt = i64.ult %a, %b\n",
            "  %out = i64.sub %gt, %lt\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_crc32_xor_mix_u64",
        lean_spec_ctor: "crc32XorMixU64",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_crc32_xor_mix_u64.nssa",
        c_prototype: "uint64_t noble_crc32_xor_mix_u64(uint64_t crc, uint64_t word);",
        doc: "Branchless Castagnoli CRC-32C (0x82f63b78) storage checksum fold step.",
        nssa_src: concat!(
            "fn noble_crc32_xor_mix_u64(%crc: i64, %word: i64) -> i64 {\n",
            "  %m32 = const 0xffffffff\n",
            "  %c1 = const 1\n",
            "  %z = const 0\n",
            "  %poly_c = const 0x82f63b78\n",
            "  %x0 = i64.xor %crc, %word\n",
            "  %x = i64.and %x0, %m32\n",
            "  %lsb = i64.and %x, %c1\n",
            "  %mask = i64.sub %z, %lsb\n",
            "  %poly = i64.and %mask, %poly_c\n",
            "  %shr = i64.shr %x, %c1\n",
            "  %out = i64.xor %shr, %poly\n",
            "  ret %out\n",
            "}\n",
        ),
    },
    CanonicalDropInKernelSpec {
        symbol: "noble_page_slot_bounds_ok",
        lean_spec_ctor: "pageSlotBoundsOk",
        backend: CanonicalDropInBackend::FastCodegen,
        source_rel_path: "kernels/canonical_dropin/noble_page_slot_bounds_ok.nssa",
        c_prototype:
            "uint64_t noble_page_slot_bounds_ok(uint64_t off, uint64_t len, uint64_t page_cap);",
        doc: "Overflow-safe slotted-page extent check (off <= cap && len <= cap - off).",
        nssa_src: concat!(
            "fn noble_page_slot_bounds_ok(%off: i64, %len: i64, %cap: i64) -> i64 {\n",
            "  %rem = i64.sub %cap, %off\n",
            "  %ok1 = i64.ule %off, %cap\n",
            "  %ok2 = i64.ule %len, %rem\n",
            "  %ok = i64.and %ok1, %ok2\n",
            "  ret %ok\n",
            "}\n",
        ),
    },
];

fn canonical_dropin_suite_kernel_specs(
    suite: DropInPackSuite,
) -> &'static [CanonicalDropInKernelSpec] {
    match suite {
        DropInPackSuite::NobleCrypto => CANONICAL_CRYPTO_KERNELS,
        DropInPackSuite::NobleParse => CANONICAL_PARSE_KERNELS,
        DropInPackSuite::NobleDbKernels => CANONICAL_DB_KERNELS,
    }
}

/// Sealed source-pin report minted EXCLUSIVELY by [`verify_canonical_dropin_packs_source_pin`]
/// (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// External callers cannot construct private fields (`E0451`) or read them directly (`E0616`):
/// ```compile_fail,E0451
/// use noble_tools::native_refine_cli::CanonicalIsaBasePinReport;
/// use noble_tools::stdlib_ffi_pack::CanonicalDropInSourcePinReport;
///
/// fn forge(base_pin: CanonicalIsaBasePinReport) -> CanonicalDropInSourcePinReport {
///     CanonicalDropInSourcePinReport {
///         schema: "noble-canonical-dropin-source-pin-report/v1",
///         admitted: true,
///         execution_admitted: true,
///         base_pin,
///         dropin_packs_source_blake3: String::new(),
///         dropin_packs_loc: 0,
///         total_closure_loc: 0,
///     }
/// }
/// ```
///
/// ```compile_fail,E0616
/// use noble_tools::stdlib_ffi_pack::CanonicalDropInSourcePinReport;
///
/// fn leak(r: CanonicalDropInSourcePinReport) -> usize {
///     r.total_closure_loc
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CanonicalDropInSourcePinReport {
    schema: &'static str,
    admitted: bool,
    execution_admitted: bool,
    base_pin: CanonicalIsaBasePinReport,
    dropin_packs_source_blake3: String,
    dropin_packs_loc: usize,
    total_closure_loc: usize,
}

impl CanonicalDropInSourcePinReport {
    #[must_use]
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    #[must_use]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    #[must_use]
    pub fn base_pin(&self) -> &CanonicalIsaBasePinReport {
        &self.base_pin
    }

    #[must_use]
    pub fn dropin_packs_source_blake3(&self) -> &str {
        self.dropin_packs_source_blake3.as_str()
    }

    #[must_use]
    pub const fn dropin_packs_loc(&self) -> usize {
        self.dropin_packs_loc
    }

    #[must_use]
    pub const fn total_closure_loc(&self) -> usize {
        self.total_closure_loc
    }
}

/// Verify both the compact 5-module `NobleCanonicalIsaBase` closure (via
/// `verify_canonical_isa_base_source_pin`) AND `NobleCanonicalDropInPacks.lean` (via `O_NOFOLLOW`
/// symlink-free read + compiled-in BLAKE3 pin). Always emits `admitted: false`.
pub fn verify_canonical_dropin_packs_source_pin(
    proofs_dir: &Path,
) -> Result<CanonicalDropInSourcePinReport, FfiPackError> {
    let base_pin = verify_canonical_isa_base_source_pin(proofs_dir).map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            format!(
                "NobleCanonicalIsaBase source pin check failed: {}: {}",
                e.code, e.message
            ),
        )
    })?;
    let dropin_path = proofs_dir.join("NobleCanonicalDropInPacks.lean");
    let bytes = read_regular_file_bounded(
        &dropin_path,
        MAX_PACK_FILE_BYTES,
        "NobleCanonicalDropInPacks.lean",
    )?;
    let actual_b3 = encode_hex(blake3::hash(&bytes).as_bytes());
    check_digest_eq(
        &actual_b3,
        PINNED_CANONICAL_DROPIN_PACKS_SOURCE_BLAKE3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "NobleCanonicalDropInPacks.lean source BLAKE3 mismatch",
    )?;
    let text = std::str::from_utf8(&bytes).map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            format!("NobleCanonicalDropInPacks.lean is not valid UTF-8: {e}"),
        )
    })?;
    let dropin_packs_loc = text.lines().count();
    let total_closure_loc = base_pin.total_loc().saturating_add(dropin_packs_loc);
    Ok(CanonicalDropInSourcePinReport {
        schema: CANONICAL_DROPIN_SOURCE_PIN_REPORT_SCHEMA,
        admitted: false,
        execution_admitted: false,
        base_pin,
        dropin_packs_source_blake3: actual_b3,
        dropin_packs_loc,
        total_closure_loc,
    })
}

/// Sealed summary returned by [`build_behavioral_spec_verified_dropin_pack`] on the compact
/// `NobleCanonicalIsaBase` + `NobleCanonicalDropInPacks` closure (`execution_admitted` is ALWAYS
/// `false` on the producer side; `ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// External callers cannot construct private fields (`E0451`) or read them directly (`E0616`):
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use std::sync::Arc;
/// use noble_tools::stdlib_ffi_pack::{CanonicalDropInPackBuildResult, DropInPackBuildResult};
/// use noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint;
///
/// fn forge(
///     build: DropInPackBuildResult,
///     base_checkpoint: Arc<BaseEnvCheckpoint>,
/// ) -> CanonicalDropInPackBuildResult {
///     CanonicalDropInPackBuildResult {
///         build,
///         base_closure_blake3: String::new(),
///         step_bounds: BTreeMap::new(),
///         base_checkpoint,
///         toolchain_pinned: true,
///     }
/// }
/// ```
///
/// ```compile_fail,E0616
/// use noble_tools::stdlib_ffi_pack::CanonicalDropInPackBuildResult;
///
/// fn leak(r: CanonicalDropInPackBuildResult) -> bool {
///     r.build.execution_admitted
/// }
/// ```
#[derive(Clone)]
pub struct CanonicalDropInPackBuildResult {
    build: DropInPackBuildResult,
    base_closure_blake3: String,
    step_bounds: BTreeMap<String, u64>,
    base_checkpoint: Arc<BaseEnvCheckpoint>,
    toolchain_pinned: bool,
}

impl CanonicalDropInPackBuildResult {
    #[must_use]
    pub fn build(&self) -> &DropInPackBuildResult {
        &self.build
    }

    #[must_use]
    pub const fn suite(&self) -> DropInPackSuite {
        self.build.suite
    }

    #[must_use]
    pub fn out_dir(&self) -> &Path {
        &self.build.out_dir
    }

    #[must_use]
    pub fn npkg_path(&self) -> &Path {
        &self.build.npkg_path
    }

    #[must_use]
    pub fn admission_policy_path(&self) -> &Path {
        &self.build.admission_policy_path
    }

    #[must_use]
    pub fn pinned_spec_manifest_path(&self) -> &Path {
        &self.build.pinned_spec_manifest_path
    }

    #[must_use]
    pub fn manifest_path(&self) -> &Path {
        &self.build.manifest_path
    }

    #[must_use]
    pub fn npkg_blake3(&self) -> &str {
        &self.build.npkg_blake3
    }

    #[must_use]
    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    #[must_use]
    pub fn base_checkpoint(&self) -> &BaseEnvCheckpoint {
        self.base_checkpoint.as_ref()
    }

    #[must_use]
    pub fn step_bounds(&self) -> &BTreeMap<String, u64> {
        &self.step_bounds
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.build.execution_admitted
    }

    #[must_use]
    pub const fn symbol_count(&self) -> usize {
        self.build.symbol_count
    }

    #[must_use]
    pub const fn toolchain_pinned(&self) -> bool {
        self.toolchain_pinned
    }
}

/// Resolve directory containing compiled `NobleCanonicalDropInPacks.olean` from explicit override
/// or environment variables only (never falls back to predictable `/tmp` paths).
pub fn resolve_canonical_dropin_olean_dir(override_dir: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = override_dir {
        if p.join("NobleCanonicalDropInPacks.olean").is_file() {
            return Some(p.to_path_buf());
        }
        return None;
    }
    for var in [
        NOBLE_CANONICAL_DROPIN_OLEAN_DIR_ENV,
        "NOBLE_LEAN_OLEAN_DIR",
        "NOBLE_EXT6_TEST_OLEAN_DIR",
    ] {
        if let Some(v) = env::var_os(var).filter(|s| !s.is_empty()) {
            let p = PathBuf::from(v);
            if p.join("NobleCanonicalDropInPacks.olean").is_file() {
                return Some(p);
            }
        }
    }
    None
}

type CanonicalDropInBaseCache =
    BTreeMap<(PathBuf, [u8; 32]), (Arc<BaseEnvCheckpoint>, Vec<u8>, bool)>;
static CANONICAL_DROPIN_BASE_CACHE: OnceLock<Mutex<CanonicalDropInBaseCache>> = OnceLock::new();

fn cached_canonical_dropin_base_env(
    oleans: &VerifiedCanonicalDropInOleans,
    staged_olean_dir: &Path,
) -> Result<(Arc<BaseEnvCheckpoint>, Vec<u8>, bool), FfiPackError> {
    let key = (oleans.canon_dir.clone(), oleans.combined_blake3);
    let cache = CANONICAL_DROPIN_BASE_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some((cp, ndjson, tc_pinned)) = guard.get(&key) {
            return Ok((Arc::clone(cp), ndjson.clone(), *tc_pinned));
        }
    }
    let (ndjson_bytes, tc_pinned) = export_pinned_behavioral_base_ndjson(
        staged_olean_dir,
        BehavioralBaseKind::CanonicalDropIn,
    )?;
    let ndjson_clone = ndjson_bytes.clone();
    let roots = BehavioralBaseKind::CanonicalDropIn.base_roots();
    let cp = std::thread::Builder::new()
        .name("noble-dropin-canon-cp".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            checkpoint_base_env(
                &ndjson_clone,
                BaseCheckpointRoots::ReachableFrom(roots),
                64 * 1024 * 1024,
                &EXT6_KERNEL_LIMITS,
            )
        })
        .map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                format!("failed spawning canonical drop-in base checkpoint thread: {e}"),
            )
        })?
        .join()
        .map_err(|_| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                "canonical drop-in base checkpoint thread panicked",
            )
        })?
        .map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                format!(
                    "canonical drop-in base checkpoint invalid: {}: {}",
                    e.code, e.message
                ),
            )
        })?;
    let arc_cp = Arc::new(cp);
    if let Ok(mut guard) = cache.lock() {
        guard.insert(key, (Arc::clone(&arc_cp), ndjson_bytes.clone(), tc_pinned));
    }
    Ok((arc_cp, ndjson_bytes, tc_pinned))
}

fn format_lean_flat_u8_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (idx, &b) in bytes.iter().enumerate() {
        if idx > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "0x{b:02x}");
    }
    s.push(']');
    s
}

fn build_canonical_dropin_stmt_ast(code_def: &str, lean_spec_ctor: &str) -> OptionBNoStdExprAst {
    let head = OptionBNoStdExprAst::Const(
        BehavioralBaseKind::CanonicalDropIn
            .required_head_predicate()
            .to_string(),
    );
    let arg0 = OptionBNoStdExprAst::Const(code_def.to_string());
    let arg1 = OptionBNoStdExprAst::Const(format!(
        "{CANONICAL_DROPIN_SPEC_CTOR_PREFIX}{lean_spec_ctor}"
    ));
    OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::App(Box::new(head), Box::new(arg0))),
        Box::new(arg1),
    )
}

fn elaborate_canonical_dropin_kernel_nld1(
    tc: &VerifiedLean435Toolchain,
    staged_olean_dir: &Path,
    base_cp: &BaseEnvCheckpoint,
    code_bytes: &[u8],
    lean_spec_ctor: &str,
) -> Result<(Vec<u8>, String, String, OptionBNoStdExprAst, [u8; 32]), FfiPackError> {
    let out_guard = PrivateWorkDirGuard::create("noble-dropin-canon-out")?;
    let out_dir = out_guard.path();

    let code_def = "NobleDropInAutoCert.kernelCode";
    let target_root = "NobleDropInAutoCert.kernel_behavioral_cert";
    let lean_src = format!(
        "import NobleCanonicalDropInPacks\n\
         namespace NobleDropInAutoCert\n\
         def kernelCode : List UInt8 := {}\n\
         theorem kernel_behavioral_cert :\n    \
           NobleCanonicalDropInPacks.CanonicalDropInBehavioralCert \
           kernelCode {CANONICAL_DROPIN_SPEC_CTOR_PREFIX}{lean_spec_ctor} :=\n  \
           NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_of_validate \
           kernelCode {CANONICAL_DROPIN_SPEC_CTOR_PREFIX}{lean_spec_ctor} (by decide)\n\
         end NobleDropInAutoCert\n",
        format_lean_flat_u8_list(code_bytes),
    );
    let lean_file = out_dir.join("NobleDropInAutoCert.lean");
    let olean_file = out_dir.join("NobleDropInAutoCert.olean");
    write_regular_file_atomic_nofollow(&lean_file, lean_src.as_bytes())?;
    let lean_path_val = format!("{}:{}", out_dir.display(), staged_olean_dir.display());
    let lean_out = Command::new(tc.lean_bin_dir.join("lean"))
        .env_clear()
        .arg("-R")
        .arg(out_dir)
        .arg("-o")
        .arg(&olean_file)
        .arg(&lean_file)
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &tc.lean_bin_dir)
        .output()
        .map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                format!("failed spawning Lean 4.35 for canonical drop-in cert: {e}"),
            )
        })?;
    if !lean_out.status.success() {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "Lean 4.35 canonical drop-in cert failed for {lean_spec_ctor} \
                 (bytes={}): {}{}",
                encode_hex(code_bytes),
                String::from_utf8_lossy(&lean_out.stdout),
                String::from_utf8_lossy(&lean_out.stderr)
            ),
        ));
    }
    let export_out = Command::new(tc.lean_bin_dir.join("leanexport"))
        .env_clear()
        .arg("NobleDropInAutoCert")
        .arg("--")
        .arg(target_root)
        .env("LEAN_PATH", &lean_path_val)
        .env("PATH", &tc.lean_bin_dir)
        .output()
        .map_err(|e| {
            FfiPackError::new(
                E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                format!("failed spawning leanexport for canonical drop-in cert: {e}"),
            )
        })?;
    if !export_out.status.success() {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "leanexport failed for canonical drop-in cert {lean_spec_ctor}: {}",
                String::from_utf8_lossy(&export_out.stderr)
            ),
        ));
    }
    let full_ndjson = String::from_utf8(export_out.stdout).map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!("leanexport output is not valid UTF-8: {e}"),
        )
    })?;
    let nld1_bytes = encode_delta_from_text_export(
        &full_ndjson,
        base_cp.base_decl_names(),
        base_cp.closure_blake3(),
    )
    .map_err(|e| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!("failed encoding canonical drop-in NLD1 delta: {e}"),
        )
    })?;
    let expected_stmt = build_canonical_dropin_stmt_ast(code_def, lean_spec_ctor);
    let meaning_closure = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-dropin-canon-mc".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                derive_delta_meaning_closure_blake3(
                    base_cp,
                    &nld1_bytes,
                    &expected_stmt,
                    code_def,
                    ByteListLayout::FlatU8,
                    EXT6_KERNEL_LIMITS,
                )
            })
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                    format!("failed spawning meaning-closure thread: {e}"),
                )
            })?
            .join()
            .map_err(|_| {
                FfiPackError::new(
                    E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                    "meaning-closure thread panicked",
                )
            })?
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
                    format!(
                        "failed deriving canonical drop-in meaning_closure_blake3 ({}): {}",
                        e.code, e.message
                    ),
                )
            })
    })?;
    Ok((
        nld1_bytes,
        target_root.to_string(),
        code_def.to_string(),
        expected_stmt,
        meaning_closure,
    ))
}

/// Build a genuine behavioral drop-in pack across ALL 3 flagship suites (`noble-crypto`,
/// `noble-parse`, `noble-db-kernels` — 5 real domain kernels per suite = 15 real symbols total)
/// unified directly on the compact 9,877-LOC `NobleCanonicalIsaBase` +
/// `NobleCanonicalDropInPacks` closure.
///
/// Producer side ALWAYS emits `execution_admitted: false`. Genuine `admitted: true,
/// spec_verified: true, evidence_tier: "SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA"` is minted SOLELY
/// by [`verify_behavioral_dropin_pack_with_out_of_band_policy`] against consumer-owned out-of-band
/// policy + pins + base-closure digest.
pub fn build_behavioral_spec_verified_dropin_pack(
    suite: DropInPackSuite,
    out_dir: &Path,
    lean_olean_dir: Option<&Path>,
) -> Result<CanonicalDropInPackBuildResult, FfiPackError> {
    ensure_private_stage0_work_dir(out_dir, true)?;
    let olean_dir = resolve_canonical_dropin_olean_dir(lean_olean_dir).ok_or_else(|| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            format!(
                "NobleCanonicalDropInPacks.olean not found via lean_olean_dir or \
                 {NOBLE_CANONICAL_DROPIN_OLEAN_DIR_ENV}"
            ),
        )
    })?;
    let lean_bin = find_behavioral_lean_bin_dir().ok_or_else(|| {
        FfiPackError::new(
            E_DROPIN_PACK_BEHAVIORAL_PROOF_FAILED,
            "Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR/PATH",
        )
    })?;
    let tc = verify_pinned_lean435_toolchain_nofollow(&lean_bin)?;
    let verified_oleans = load_verified_canonical_dropin_oleans(&olean_dir)?;
    let mut stage_guard = PrivateWorkDirGuard::create("noble-dropin-canon-stage")?;
    let staged_olean_dir =
        stage_canonical_dropin_oleans_readonly(&mut stage_guard, &verified_oleans)?;
    let (base_cp, base_ndjson_bytes, cache_tc_pinned) =
        cached_canonical_dropin_base_env(&verified_oleans, &staged_olean_dir)?;
    let toolchain_pinned = tc.toolchain_pinned && cache_tc_pinned;
    let base_closure_hex = encode_hex(&base_cp.closure_blake3());
    check_digest_eq(
        &base_closure_hex,
        PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "NobleCanonicalDropInPacks base closure disagrees with compiled-in pin",
    )?;
    let specs = canonical_dropin_suite_kernel_specs(suite);
    let callee_registry = CalleeRegistry::with_builtin_proved_kernels();

    struct PreparedCanonicalSymbol {
        symbol: &'static str,
        exec_offset: u32,
        size_bytes: u32,
        stack_bound_bytes: u32,
        spec_id: [u8; 32],
        nld1_bytes: Vec<u8>,
        target_root: String,
        code_def: String,
        expected_statement: OptionBNoStdExprAst,
        meaning_closure_blake3: [u8; 32],
        step_bound: u64,
    }

    let mut exec_text: Vec<u8> = Vec::new();
    let mut prepared: Vec<PreparedCanonicalSymbol> = Vec::with_capacity(specs.len());
    let mut step_bounds: BTreeMap<String, u64> = BTreeMap::new();

    for spec in specs {
        let (text_bytes, stack_bound_bytes) = match spec.backend {
            CanonicalDropInBackend::FastCodegen => {
                let compiled = compile_store_world_ssa_fast(spec.nssa_src, &callee_registry)
                    .map_err(|e| {
                        FfiPackError::new(
                            E_FFI_PACK_EMIT_FAILED,
                            format!("fast codegen compile failed for {}: {e}", spec.symbol),
                        )
                    })?;
                let frame = u32::try_from(compiled.frame_bytes).map_err(|_| {
                    FfiPackError::new(
                        E_FFI_PACK_EMIT_FAILED,
                        format!("frame_bytes overflow for {}", spec.symbol),
                    )
                })?;
                (compiled.text_bytes, frame)
            }
            CanonicalDropInBackend::Superopt => {
                let compiled = compile_store_world_ssa_superopt(spec.nssa_src, Some(spec.symbol))
                    .map_err(|e| {
                    FfiPackError::new(
                        E_FFI_PACK_EMIT_FAILED,
                        format!("superopt compile failed for {}: {e}", spec.symbol),
                    )
                })?;
                let stack = u32::try_from(compiled.static_stack_bound_bytes).map_err(|_| {
                    FfiPackError::new(
                        E_FFI_PACK_EMIT_FAILED,
                        format!("static_stack_bound_bytes overflow for {}", spec.symbol),
                    )
                })?;
                (compiled.text_bytes, stack)
            }
        };
        let (nld1_bytes, target_root, code_def, expected_statement, meaning_closure_blake3) =
            elaborate_canonical_dropin_kernel_nld1(
                &tc,
                &staged_olean_dir,
                base_cp.as_ref(),
                &text_bytes,
                spec.lean_spec_ctor,
            )?;
        let sym_off = exec_text.len();
        exec_text.extend_from_slice(&text_bytes);
        let ssa_b3 = compute_alpha_canonical_ssa_blake3(spec.nssa_src);
        let mut sh = blake3::Hasher::new();
        sh.update(b"noble-canonical-dropin-sym-spec/v1\0");
        sh.update(spec.symbol.as_bytes());
        sh.update(&[0u8]);
        sh.update(spec.lean_spec_ctor.as_bytes());
        sh.update(&[0u8]);
        sh.update(ssa_b3.as_bytes());
        let sym_spec_id = *sh.finalize().as_bytes();
        let step_bound_usize = text_bytes.len().checked_add(1).ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_EMIT_FAILED,
                format!("step_bound overflow for {}", spec.symbol),
            )
        })?;
        let step_bound = u64::try_from(step_bound_usize).map_err(|_| {
            FfiPackError::new(
                E_FFI_PACK_EMIT_FAILED,
                format!("step_bound u64 overflow for {}", spec.symbol),
            )
        })?;

        step_bounds.insert(spec.symbol.to_string(), step_bound);
        prepared.push(PreparedCanonicalSymbol {
            symbol: spec.symbol,
            exec_offset: u32::try_from(sym_off).map_err(|_| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    "canonical drop-in exec_offset overflow",
                )
            })?,
            size_bytes: u32::try_from(text_bytes.len()).map_err(|_| {
                FfiPackError::new(
                    E_FFI_PACK_EMIT_FAILED,
                    "canonical drop-in size_bytes overflow",
                )
            })?,
            stack_bound_bytes,
            spec_id: sym_spec_id,
            nld1_bytes,
            target_root,
            code_def,
            expected_statement,
            meaning_closure_blake3,
            step_bound,
        });
    }

    let payload_bytes = build_wx_clean_elf64(ELF_EM_X86_64, &exec_text);
    let isa_profile = NpkgCoreIsaProfile::X86_64Baseline;
    let isa_profile_names = vec![isa_profile.as_str().to_string()];

    let mut spec_h = blake3::Hasher::new();
    spec_h.update(b"noble-canonical-dropin-suite-spec/v1\0");
    spec_h.update(suite.as_str().as_bytes());
    for p in &prepared {
        spec_h.update(&p.spec_id);
    }
    let bundle_spec_id = *spec_h.finalize().as_bytes();

    let mut contract_h = blake3::Hasher::new();
    contract_h.update(b"noble-canonical-dropin-suite-contract/v1\0");
    contract_h.update(&bundle_spec_id);
    for p in &prepared {
        contract_h.update(p.symbol.as_bytes());
        contract_h.update(&[0u8]);
    }
    let bundle_contract_id = *contract_h.finalize().as_bytes();

    let mut abi_h = blake3::Hasher::new();
    abi_h.update(b"noble-canonical-dropin-suite-abi/v1\0");
    abi_h.update(&bundle_contract_id);
    abi_h.update(isa_profile.as_str().as_bytes());
    let bundle_abi_id = *abi_h.finalize().as_bytes();

    let meta_json = json!({
        "schema": DROPIN_KEYLESS_FFI_SCHEMA_V1,
        "suite": suite.as_str(),
        "isa_profiles": isa_profile_names,
        "symbol_count": prepared.len(),
        "behavioral_refinement_kind": BehavioralBaseKind::CanonicalDropIn.required_head_predicate(),
        "execution_admitted": false,
    });
    let meta_bytes = serde_json::to_vec(&meta_json)
        .map_err(|e| FfiPackError::new(E_FFI_PACK_IO, format!("serialize meta JSON: {e}")))?;

    let build_syms: Vec<NpkgV3BuildSymbol<'_>> = prepared
        .iter()
        .map(|p| NpkgV3BuildSymbol {
            name: p.symbol,
            exec_offset: p.exec_offset,
            size_bytes: p.size_bytes,
            stack_bound_bytes: p.stack_bound_bytes,
            isa_profile,
            spec_id: p.spec_id,
            target_root: p.target_root.as_str(),
            nld1_bytes: p.nld1_bytes.as_slice(),
        })
        .collect();

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: bundle_spec_id,
        contract_id: bundle_contract_id,
        abi_id: bundle_abi_id,
        metadata_bytes: &meta_bytes,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload_bytes,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("build_npkg_v3_bytes failed for canonical drop-in pack: {e}"),
        )
    })?;

    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_INVALID_NPKG_V3,
            format!("structural verification failed for canonical drop-in pack: {e}"),
        )
    })?;

    let npkg_filename = suite.npkg_filename();
    let npkg_path = out_dir.join(npkg_filename);
    write_pack_file(&npkg_path, &npkg_bytes)?;
    write_pack_file(
        &out_dir.join("proofs/base-checkpoint.ndjson"),
        &base_ndjson_bytes,
    )?;

    let mut policy_syms = Vec::with_capacity(prepared.len());
    let mut pinned_syms = Vec::with_capacity(prepared.len());
    for p in &prepared {
        let embedded_nld1_b3 = encode_hex(blake3::hash(&p.nld1_bytes).as_bytes());
        policy_syms.push(json!({
            "isa_profile": isa_profile.as_str(),
            "symbol": p.symbol,
            "target_root": p.target_root,
            "code_def": p.code_def,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&p.meaning_closure_blake3),
            "expected_statement": stmt_ast_to_policy_json(&p.expected_statement),
            "step_bound": p.step_bound,
        }));
        pinned_syms.push(json!({
            "isa_profile": isa_profile.as_str(),
            "symbol": p.symbol,
            "spec_id": encode_hex(&p.spec_id),
            "size_bytes": p.size_bytes,
            "stack_bound_bytes": p.stack_bound_bytes,
            "embedded_nld1_blake3": embedded_nld1_b3,
            "step_bound": p.step_bound,
        }));
    }

    let admission_policy_val = json!({
        "schema": DROPIN_ADMISSION_POLICY_SCHEMA_V1,
        "suite": suite.as_str(),
        "npkg_filename": npkg_filename,
        "base_closure_blake3": base_closure_hex,
        "symbols": policy_syms,
    });
    let admission_policy_path = out_dir.join("pins/admission-policy.json");
    let admission_policy_bytes = serde_json::to_vec_pretty(&admission_policy_val).map_err(|e| {
        FfiPackError::new(E_FFI_PACK_IO, format!("serialize admission policy: {e}"))
    })?;
    write_pack_file(&admission_policy_path, &admission_policy_bytes)?;

    let npkg_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let pinned_spec_val = json!({
        "schema": DROPIN_PINNED_SPEC_SCHEMA_V2,
        "suite": suite.as_str(),
        "npkg_filename": npkg_filename,
        "expected_npkg_blake3": npkg_blake3,
        "expected_spec_id": encode_hex(view.spec_id()),
        "expected_contract_id": encode_hex(view.contract_id()),
        "expected_abi_id": encode_hex(view.abi_id()),
        "expected_exec_text_blake3": encode_hex(view.exec_text_blake3()),
        "expected_artifact_blake3": encode_hex(view.artifact_blake3()),
        "expected_proof_table_blake3": encode_hex(view.proof_table_blake3()),
        "base_closure_blake3": base_closure_hex,
        "symbols": pinned_syms,
    });
    let pinned_spec_manifest_path = out_dir.join("pins/pinned-spec-manifest.json");
    let pinned_spec_bytes = serde_json::to_vec_pretty(&pinned_spec_val).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("serialize pinned spec manifest: {e}"),
        )
    })?;
    write_pack_file(&pinned_spec_manifest_path, &pinned_spec_bytes)?;

    let slug = suite.as_str();
    let binding_syms = behavioral_binding_symbols(suite);
    write_pack_file(
        &out_dir.join(format!("include/{slug}.h")),
        render_dropin_c_header(suite, &binding_syms, DropInBindingMode::FullIsaAdmitted).as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.rs")),
        render_dropin_rust_binding(suite, &binding_syms, DropInBindingMode::FullIsaAdmitted)
            .as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.go")),
        render_dropin_go_binding(suite, &binding_syms, DropInBindingMode::FullIsaAdmitted)
            .as_bytes(),
    )?;
    write_pack_file(
        &out_dir.join(format!("bindings/{slug}.bun.ts")),
        render_dropin_bun_ts_binding(suite, &binding_syms, DropInBindingMode::FullIsaAdmitted)
            .as_bytes(),
    )?;

    let manifest_val = json!({
        "schema": DROPIN_KEYLESS_FFI_SCHEMA_V1,
        "package_name": slug,
        "npkg_filename": npkg_filename,
        "npkg_v3_blake3": npkg_blake3,
        "spec_id": encode_hex(view.spec_id()),
        "contract_id": encode_hex(view.contract_id()),
        "abi_id": encode_hex(view.abi_id()),
        "expected_exec_text_blake3": encode_hex(view.exec_text_blake3()),
        "expected_artifact_blake3": encode_hex(view.artifact_blake3()),
        "proof_table_blake3": encode_hex(view.proof_table_blake3()),
        "is_fat_multi_isa": view.is_fat_multi_isa(),
        "isa_profiles": isa_profile_names,
        "symbol_count": prepared.len(),
        "admission_policy_rel_path": "pins/admission-policy.json",
        "pinned_spec_manifest_rel_path": "pins/pinned-spec-manifest.json",
        "execution_admitted": false,
    });
    let manifest_path = out_dir.join("manifest.json");
    let manifest_bytes = serde_json::to_vec_pretty(&manifest_val)
        .map_err(|e| FfiPackError::new(E_FFI_PACK_IO, format!("serialize pack manifest: {e}")))?;
    write_pack_file(&manifest_path, &manifest_bytes)?;

    let build = DropInPackBuildResult {
        suite,
        out_dir: out_dir.to_path_buf(),
        npkg_path,
        admission_policy_path,
        pinned_spec_manifest_path,
        manifest_path,
        npkg_blake3,
        spec_id: encode_hex(view.spec_id()),
        contract_id: encode_hex(view.contract_id()),
        abi_id: encode_hex(view.abi_id()),
        symbol_count: prepared.len(),
        isa_profiles: isa_profile_names,
        execution_admitted: false,
    };
    Ok(CanonicalDropInPackBuildResult {
        build,
        base_closure_blake3: base_closure_hex,
        step_bounds,
        base_checkpoint: base_cp,
        toolchain_pinned,
    })
}

/// Fail-closed Gate-17 behavioral verifier for genuine compiled-in-pinned
/// `NobleCanonicalDropInPacks` (compact 9,877-LOC `NobleCanonicalIsaBase` closure) and
/// `Ext5`/`Ext6` drop-in packs using **out-of-band** consumer-supplied trust anchors
/// (`oob_pins_path`, `oob_policy_path`, and `expected_base_closure_blake3`).
///
/// Enforces:
/// 1. `oob_pins_path` and `oob_policy_path` reside outside `pack_dir` and are symlink-free.
/// 2. `expected_base_closure_blake3` MUST match a compiled-in machine-byte-decoding behavioral
///    refinement pin (`PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3`, `PINNED_EXT6_MEANING_BLAKE3`,
///    `PINNED_EXT6_BUF_CERT_MEANING_BLAKE3`, or `PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3`).
/// 3. Policy/pin cross-validation (`suite`, `npkg_filename`, mandatory `embedded_nld1_blake3`, and
///    for `CanonicalDropIn` exact 5-symbol suite membership + exact symbol-to-`CanonicalDropInSpecId`
///    constructor binding).
/// 4. Zero `Eq c c` / reflexivity / digest-only / `ForallE` statements: every symbol's
///    `expected_statement`, `target_root`, `code_layout`, and decoded `NLD1` declarations are
///    verified against the required compiled-in behavioral predicate.
/// 5. Real Gate-17 `verify_npkg_v3_embed_admitted` replay over 100% of embedded `NLD1` proofs.
///
/// This is the SOLE function in `stdlib_ffi_pack` that may mint a sealed
/// [`DropInPackAdmissionReport`] with `admitted: true, spec_verified: true`
/// (`SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA` or `SPEC_VERIFIED_BEHAVIORAL_EXT6`).
pub fn verify_behavioral_dropin_pack_with_out_of_band_policy(
    pack_dir: &Path,
    oob_pins_path: &Path,
    oob_policy_path: &Path,
    expected_base_closure_blake3: &str,
    base_checkpoint: Option<&BaseEnvCheckpoint>,
) -> Result<DropInPackAdmissionReport, FfiPackError> {
    validate_lower_hex32(expected_base_closure_blake3, "expected_base_closure_blake3")?;
    let base_kind = BehavioralBaseKind::from_pinned_closure(expected_base_closure_blake3)
        .ok_or_else(|| {
            FfiPackError::new(
                E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
                format!(
                    "expected_base_closure_blake3 `{expected_base_closure_blake3}` is not a \
                     compiled-in CanonicalDropIn/Ext5/Ext6 machine-byte behavioral refinement pin; \
                     refusing {DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA}"
                ),
            )
        })?;
    verify_existing_dir_no_symlinks(pack_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("behavioral drop-in pack dir failed symlink audit: {e}"),
        )
    })?;
    require_path_outside_pack_dir(pack_dir, oob_pins_path, "oob_pins_path")?;
    require_path_outside_pack_dir(pack_dir, oob_policy_path, "oob_policy_path")?;

    let manifest_val = read_json_file_checked(&pack_dir.join("manifest.json"), "manifest.json")?;
    let pins_val = read_json_file_checked(oob_pins_path, "pinned-spec-manifest.json")?;
    let policy_val = read_json_file_checked(oob_policy_path, "admission-policy.json")?;

    if manifest_val.get("schema").and_then(Value::as_str) != Some(DROPIN_KEYLESS_FFI_SCHEMA_V1) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "manifest.json schema mismatch",
        ));
    }
    if manifest_val
        .get("execution_admitted")
        .and_then(Value::as_bool)
        != Some(false)
    {
        return Err(FfiPackError::new(
            E_FFI_PACK_FORGED_ADMISSION,
            "manifest.json must pin execution_admitted=false",
        ));
    }
    if pins_val.get("schema").and_then(Value::as_str) != Some(DROPIN_PINNED_SPEC_SCHEMA_V2) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "pinned-spec-manifest.json schema mismatch",
        ));
    }
    if policy_val.get("schema").and_then(Value::as_str) != Some(DROPIN_ADMISSION_POLICY_SCHEMA_V1) {
        return Err(FfiPackError::new(
            E_FFI_PACK_SCHEMA_MISMATCH,
            "admission-policy.json schema mismatch",
        ));
    }

    let suite_str = pins_val
        .get("suite")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing suite",
            )
        })?;
    let suite = DropInPackSuite::parse_name(suite_str)?;
    let npkg_filename = pins_val
        .get("npkg_filename")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing npkg_filename",
            )
        })?;
    if manifest_val.get("package_name").and_then(Value::as_str) != Some(suite.as_str())
        || manifest_val.get("npkg_filename").and_then(Value::as_str) != Some(npkg_filename)
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "manifest.json package_name/npkg_filename disagrees with pinned-spec-manifest",
        ));
    }
    if policy_val.get("suite").and_then(Value::as_str) != Some(suite.as_str())
        || policy_val.get("npkg_filename").and_then(Value::as_str) != Some(npkg_filename)
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "admission-policy.json suite/npkg_filename disagrees with pinned-spec-manifest",
        ));
    }
    let npkg_rel = validate_safe_rel_path(npkg_filename, "npkg_filename")?;
    let npkg_bytes =
        read_regular_file_bounded(&pack_dir.join(npkg_rel), MAX_PACK_FILE_BYTES, npkg_filename)?;
    let actual_npkg_b3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let expected_npkg_b3 = pins_val
        .get("expected_npkg_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_npkg_blake3",
            )
        })?;
    check_digest_eq(
        &actual_npkg_b3,
        expected_npkg_b3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_npkg_blake3 mismatch",
    )?;

    let expected_spec_id = decode_policy_hex32(
        pins_val
            .get("expected_spec_id")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_spec_id",
    )?;
    let expected_contract_id_hex = pins_val
        .get("expected_contract_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_contract_id",
            )
        })?;
    let _ = decode_policy_hex32(expected_contract_id_hex, "expected_contract_id")?;
    let expected_abi_id_hex = pins_val
        .get("expected_abi_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_abi_id",
            )
        })?;
    let _ = decode_policy_hex32(expected_abi_id_hex, "expected_abi_id")?;
    let expected_exec_b3 = decode_policy_hex32(
        pins_val
            .get("expected_exec_text_blake3")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_exec_text_blake3",
    )?;
    let expected_art_b3 = decode_policy_hex32(
        pins_val
            .get("expected_artifact_blake3")
            .and_then(Value::as_str)
            .unwrap_or(""),
        "expected_artifact_blake3",
    )?;
    let expected_proof_table_b3_hex = pins_val
        .get("expected_proof_table_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing expected_proof_table_blake3",
            )
        })?;
    let _ = decode_policy_hex32(expected_proof_table_b3_hex, "expected_proof_table_blake3")?;

    let pins_base = pins_val
        .get("base_closure_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest missing base_closure_blake3",
            )
        })?;
    check_digest_eq(
        pins_base,
        expected_base_closure_blake3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "pinned-spec-manifest base_closure_blake3 disagrees with out-of-band pin",
    )?;
    let pol_base = policy_val
        .get("base_closure_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "admission-policy missing base_closure_blake3",
            )
        })?;
    check_digest_eq(
        pol_base,
        expected_base_closure_blake3,
        E_DROPIN_PACK_PIN_MISMATCH,
        "admission-policy base_closure_blake3 disagrees with out-of-band pin",
    )?;

    let owned_cp: Option<BaseEnvCheckpoint> = if let Some(cp) = base_checkpoint {
        let cp_hex = encode_hex(&cp.closure_blake3());
        check_digest_eq(
            &cp_hex,
            expected_base_closure_blake3,
            E_DROPIN_PACK_PIN_MISMATCH,
            "supplied BaseEnvCheckpoint closure disagrees with out-of-band pin",
        )?;
        None
    } else {
        let base_bytes = read_regular_file_bounded(
            &pack_dir.join("proofs/base-checkpoint.ndjson"),
            MAX_BEHAVIORAL_BASE_NDJSON_BYTES,
            "proofs/base-checkpoint.ndjson",
        )?;
        let roots = base_kind.base_roots();
        let cp = std::thread::Builder::new()
            .name("noble-dropin-beh-cp".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                checkpoint_base_env(
                    &base_bytes,
                    BaseCheckpointRoots::ReachableFrom(roots),
                    64 * 1024 * 1024,
                    &EXT6_KERNEL_LIMITS,
                )
            })
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    format!("failed spawning behavioral base checkpoint thread: {e}"),
                )
            })?
            .join()
            .map_err(|_| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    "behavioral base checkpoint worker thread panicked",
                )
            })?
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    format!(
                        "behavioral base checkpoint invalid: {}: {}",
                        e.code, e.message
                    ),
                )
            })?;
        let actual_hex = encode_hex(&cp.closure_blake3());
        check_digest_eq(
            &actual_hex,
            expected_base_closure_blake3,
            E_DROPIN_PACK_PIN_MISMATCH,
            "base-checkpoint.ndjson closure disagrees with out-of-band pin",
        )?;
        Some(cp)
    };
    let active_cp = match (base_checkpoint, owned_cp.as_ref()) {
        (Some(cp), _) => cp,
        (None, Some(cp)) => cp,
        (None, None) => {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_ADMISSION_FAILED,
                "missing active BaseEnvCheckpoint",
            ));
        }
    };

    let mut expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]> = BTreeMap::new();
    let mut expected_nld1_digests: BTreeMap<(String, String), String> = BTreeMap::new();
    let pinned_sym_arr = pins_val
        .get("symbols")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "pinned-spec-manifest symbols empty",
            )
        })?;
    for entry in pinned_sym_arr {
        let isa = entry
            .get("isa_profile")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "pinned symbol missing isa_profile",
                )
            })?;
        let sym = entry.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "pinned symbol missing symbol")
        })?;
        let sid = decode_policy_hex32(
            entry.get("spec_id").and_then(Value::as_str).unwrap_or(""),
            "symbol.spec_id",
        )?;
        let key = (isa.to_string(), sym.to_string());
        if expected_symbol_spec_ids.insert(key.clone(), sid).is_some() {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate pinned symbol entry ({isa}, {sym})"),
            ));
        }
        let nld1_hex = entry
            .get("embedded_nld1_blake3")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    format!("pinned symbol ({isa}, {sym}) missing embedded_nld1_blake3"),
                )
            })?;
        validate_lower_hex32(nld1_hex, "embedded_nld1_blake3")?;
        expected_nld1_digests.insert(key, nld1_hex.to_string());
    }

    let canonical_suite_ctor_map: BTreeMap<&'static str, &'static str> =
        if base_kind == BehavioralBaseKind::CanonicalDropIn {
            canonical_dropin_suite_kernel_specs(suite)
                .iter()
                .map(|spec| (spec.symbol, spec.lean_spec_ctor))
                .collect()
        } else {
            BTreeMap::new()
        };

    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let mut symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let mut expected_target_roots: BTreeMap<(String, String), String> = BTreeMap::new();
    let policy_sym_arr = policy_val
        .get("symbols")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "admission-policy symbols empty",
            )
        })?;
    for entry in policy_sym_arr {
        let isa = entry
            .get("isa_profile")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "policy entry missing isa_profile",
                )
            })?;
        let sym = entry.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "policy entry missing symbol")
        })?;
        let target_root = entry
            .get("target_root")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "policy entry missing target_root",
                )
            })?;
        let code_def = entry
            .get("code_def")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(E_FFI_PACK_INVALID_MANIFEST, "policy entry missing code_def")
            })?;
        let layout_str = entry
            .get("code_layout")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    "policy entry missing code_layout",
                )
            })?;
        let code_layout = match layout_str {
            "flat_u8" => ByteListLayout::FlatU8,
            "chunked_list_u8" => ByteListLayout::ChunkedListU8,
            "blake3_bytearray_ref" => ByteListLayout::Blake3ByteArrayRef,
            other => {
                return Err(FfiPackError::new(
                    E_FFI_PACK_INVALID_MANIFEST,
                    format!("unsupported code_layout `{other}`"),
                ));
            }
        };
        let mc_b3 = decode_policy_hex32(
            entry
                .get("meaning_closure_blake3")
                .and_then(Value::as_str)
                .unwrap_or(""),
            "meaning_closure_blake3",
        )?;
        let stmt_val = entry.get("expected_statement").ok_or_else(|| {
            FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                "policy entry missing expected_statement",
            )
        })?;
        let stmt_ast = parse_policy_stmt_value(stmt_val, 0)?;
        let expected_canonical_ctor = if base_kind == BehavioralBaseKind::CanonicalDropIn {
            let ctor = canonical_suite_ctor_map.get(sym).copied().ok_or_else(|| {
                FfiPackError::new(
                    E_DROPIN_PACK_PIN_MISMATCH,
                    format!(
                        "policy symbol `{sym}` is not in canonical suite `{}` 5-symbol set",
                        suite.as_str()
                    ),
                )
            })?;
            Some(ctor)
        } else {
            None
        };
        validate_behavioral_statement_not_reflexive(
            &stmt_ast,
            target_root,
            code_def,
            code_layout,
            base_kind,
            expected_canonical_ctor,
        )?;
        let key = (isa.to_string(), sym.to_string());
        if expected_statements.insert(key.clone(), stmt_ast).is_some() {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate admission-policy symbol entry ({isa}, {sym})"),
            ));
        }
        expected_target_roots.insert(key.clone(), target_root.to_string());
        symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: code_def.to_string(),
                code_layout,
                meaning_closure_blake3: mc_b3,
            },
        );
    }

    if base_kind == BehavioralBaseKind::CanonicalDropIn {
        let expected_syms: BTreeSet<&str> = canonical_suite_ctor_map.keys().copied().collect();
        let policy_syms: BTreeSet<&str> = expected_statements
            .keys()
            .map(|(_, s)| s.as_str())
            .collect();
        let pinned_syms: BTreeSet<&str> = expected_symbol_spec_ids
            .keys()
            .map(|(_, s)| s.as_str())
            .collect();
        if policy_syms != expected_syms || pinned_syms != expected_syms {
            return Err(FfiPackError::new(
                E_DROPIN_PACK_PIN_MISMATCH,
                format!(
                    "canonical suite `{}` requires exact 5-symbol set ({:?}); got policy={:?}, pins={:?}",
                    suite.as_str(),
                    expected_syms,
                    policy_syms,
                    pinned_syms
                ),
            ));
        }
    }

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(expected_spec_id),
        expected_exec_text_blake3: Some(expected_exec_b3),
        expected_artifact_blake3: Some(expected_art_b3),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: active_cp,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: EXT6_KERNEL_LIMITS,
    };
    let t0 = Instant::now();
    let (embed_binding, admitted) = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-dropin-gate17".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                verify_npkg_v3_embed_admitted(&npkg_bytes, &auth, &policy)
            })
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    format!("failed spawning Gate-17 replay thread: {e}"),
                )
            })?
            .join()
            .map_err(|_| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    "Gate-17 replay thread panicked",
                )
            })?
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    format!(
                        "Gate-17 verify_npkg_v3_embed_admitted rejected behavioral pack: {}: {}",
                        e.code, e.message
                    ),
                )
            })
    })?;
    let replay_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    let inner = admitted.view();
    if !inner.admitted()
        || !inner.spec_verified()
        || !inner.code_bound()
        || !inner.authenticated()
        || !embed_binding.code_bound()
        || !embed_binding.authenticated()
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_ADMISSION_FAILED,
            "Gate-17 replay did not yield admitted && spec_verified && code_bound && authenticated",
        ));
    }

    let view = inner.structure();
    let actual_contract_id_hex = encode_hex(view.contract_id());
    let actual_abi_id_hex = encode_hex(view.abi_id());
    let actual_proof_table_b3_hex = encode_hex(view.proof_table_blake3());
    check_digest_eq(
        &actual_contract_id_hex,
        expected_contract_id_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_contract_id mismatch",
    )?;
    check_digest_eq(
        &actual_abi_id_hex,
        expected_abi_id_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_abi_id mismatch",
    )?;
    check_digest_eq(
        &actual_proof_table_b3_hex,
        expected_proof_table_b3_hex,
        E_DROPIN_PACK_PIN_MISMATCH,
        "expected_proof_table_blake3 mismatch",
    )?;
    if expected_symbol_spec_ids.len() != view.proof_entries().len()
        || expected_statements.len() != view.proof_entries().len()
    {
        return Err(FfiPackError::new(
            E_DROPIN_PACK_PIN_MISMATCH,
            "pinned/policy symbol count disagrees with .npkg v3 proof_entries count",
        ));
    }

    let mut isa_set: BTreeSet<String> = BTreeSet::new();
    for pe in view.proof_entries() {
        let isa_name = pe.isa_profile().as_str().to_string();
        isa_set.insert(isa_name.clone());
        let key = (isa_name, pe.symbol_name().to_string());
        if let Some(exp_tr) = expected_target_roots.get(&key) {
            if pe.target_root() != exp_tr {
                return Err(FfiPackError::new(
                    E_DROPIN_PACK_PIN_MISMATCH,
                    format!(
                        "target_root mismatch for ({}, {}): expected `{exp_tr}`, got `{}`",
                        key.0,
                        key.1,
                        pe.target_root()
                    ),
                ));
            }
        }
        let exp_nld1 = expected_nld1_digests.get(&key).ok_or_else(|| {
            FfiPackError::new(
                E_DROPIN_PACK_PIN_MISMATCH,
                format!(
                    "missing pinned embedded_nld1_blake3 for ({}, {})",
                    key.0, key.1
                ),
            )
        })?;
        let actual_nld1 = encode_hex(pe.nld1_blake3());
        check_digest_eq(
            &actual_nld1,
            exp_nld1,
            E_DROPIN_PACK_PIN_MISMATCH,
            &format!("embedded_nld1_blake3 mismatch for ({}, {})", key.0, key.1),
        )?;
        let delta = decode_binary_delta_export_with_limit(pe.nld1_slice(), MAX_DELTA_WIRE_BYTES)
            .map_err(|e| {
                FfiPackError::new(
                    E_DROPIN_PACK_ADMISSION_FAILED,
                    format!("failed decoding embedded NLD1 delta: {e}"),
                )
            })?;
        for decl in delta.decls() {
            let nm = delta.display_name(decl.name);
            if is_forbidden_reflexivity_name(&nm) {
                return Err(FfiPackError::new(
                    E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN,
                    format!("embedded NLD1 contains forbidden reflexivity declaration `{nm}`"),
                ));
            }
        }
    }

    Ok(DropInPackAdmissionReport {
        schema: DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1,
        suite,
        npkg_filename: npkg_filename.to_string(),
        npkg_blake3: actual_npkg_b3,
        spec_id: encode_hex(embed_binding.spec_id()),
        contract_id: actual_contract_id_hex,
        abi_id: actual_abi_id_hex,
        base_closure_blake3: expected_base_closure_blake3.to_string(),
        admitted: true,
        spec_verified: true,
        integrity_bound: true,
        bytearray_ref_digest_bound: false,
        evidence_tier: base_kind.evidence_tier(),
        self_attested_in_bundle_only: false,
        code_bound: true,
        authenticated: true,
        independent_kernel_verified: false,
        symbol_count: view.symbols().len(),
        replayed_symbol_count: embed_binding.replayed_symbol_count(),
        isa_profiles: isa_set.into_iter().collect(),
        bytearray_ref_verified_count: 0,
        max_bytearray_ref_cic_steps: 0,
        bytearray_ref_replay_us: replay_us,
    })
}
