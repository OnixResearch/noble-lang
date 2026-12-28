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

use std::collections::BTreeSet;
use std::env;
use std::fmt::{self, Write as _};
use std::fs;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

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
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::recipe::compute_alpha_canonical_ssa_blake3;
use serde::{Deserialize, Serialize};

use crate::valence_bridge::hash_length_prefixed;

/// Frozen manifest schema identifier for the drop-in stdlib FFI pack.
pub const FFI_PACK_SCHEMA_V1: &str = "noble-stdlib-ffi-pack/v1";

/// Domain separator for deterministic manifest self-digesting.
const MANIFEST_DIGEST_DOMAIN: &[u8] = b"noble-stdlib-ffi-pack-manifest/v1\0";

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
                    "unknown stdlib FFI kernel `{other}`; expected one of: adler32, blake3, levenshtein, literal_find, utf8_validate, lz4_decompress, sha256_compress, json_scan_validate"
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
        if !seen.insert(id) {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate kernel `{}` in --kernels selection", id.name()),
            ));
        }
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

/// Summary returned by fail-closed `verify_ffi_pack`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiPackVerifyReport {
    pub schema: String,
    pub integrity_verified: bool,
    pub independent_kernel_verified: bool,
    pub admitted: bool,
    pub kernel_count: usize,
    pub so_byte_len: u64,
    pub so_blake3: String,
    pub manifest_content_blake3: String,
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
/// (`clang`, `cc`, `gcc`). NEVER embeds hardcoded store paths.
pub fn probe_c_compiler() -> Result<String, FfiPackError> {
    for var in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                let path = Path::new(trimmed);
                if path.is_file() {
                    return Ok(trimmed.to_string());
                }
                if Command::new(trimmed)
                    .arg("--version")
                    .output()
                    .is_ok_and(|o| o.status.success())
                {
                    return Ok(trimmed.to_string());
                }
            }
        }
    }
    for candidate in ["clang", "cc", "gcc"] {
        if Command::new(candidate)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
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
            asm.push_str("  .byte ");
            for (idx, b) in chunk.iter().enumerate() {
                if idx > 0 {
                    asm.push_str(", ");
                }
                let _ = write!(asm, "0x{b:02x}");
            }
            asm.push('\n');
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
    let tmp_asm = out_dir.join(format!(".noble_ffi_pack_{}.S", std::process::id()));
    let so_path = out_dir.join(FFI_PACK_SO_FILENAME);

    fs::write(&tmp_asm, asm_src.as_bytes()).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed writing temporary assembly `{}`: {e}",
                tmp_asm.display()
            ),
        )
    })?;

    let link_out = Command::new(compiler)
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
        .arg(&so_path)
        .arg(&tmp_asm)
        .output();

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
    validate_elf64_shared_object(&so_bytes)?;
    for k in emitted {
        if !contains_subslice(&so_bytes, &k.text_bytes) {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!(
                    "linked `{FFI_PACK_SO_FILENAME}` does not contain verbatim machine-code bytes for `{}`",
                    k.id.symbol()
                ),
            ));
        }
    }
    Ok((so_path, so_bytes))
}

fn validate_elf64_shared_object(bytes: &[u8]) -> Result<(), FfiPackError> {
    if bytes.len() < 64 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!("shared library too small ({} bytes < 64)", bytes.len()),
        ));
    }
    if &bytes[0..4] != b"\x7fELF" {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "shared library missing ELF magic header",
        ));
    }
    if bytes[4] != 2 || bytes[5] != 1 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            "shared library is not 64-bit little-endian ELF",
        ));
    }
    let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
    let e_machine = u16::from_le_bytes([bytes[18], bytes[19]]);
    if e_type != 3 || e_machine != 62 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_INVALID_ELF,
            format!(
                "expected ELF64 ET_DYN (3) x86_64 (62), got e_type={e_type} e_machine={e_machine}"
            ),
        ));
    }
    Ok(())
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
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
    let path = out_dir.join(filename);
    let bytes = contents.as_bytes();
    fs::write(&path, bytes).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed writing binding `{}`: {e}", path.display()),
        )
    })?;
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
        if !seen.insert(k) {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate kernel `{}` in FfiPackConfig", k.name()),
            ));
        }
    }

    let compiler = probe_c_compiler()?;

    fs::create_dir_all(out_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed creating out_dir `{}`: {e}", out_dir.display()),
        )
    })?;
    let kernels_dir = out_dir.join("kernels");
    fs::create_dir_all(&kernels_dir).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed creating kernels dir `{}`: {e}",
                kernels_dir.display()
            ),
        )
    })?;

    let mut emitted = Vec::with_capacity(kernels.len());
    let mut records = Vec::with_capacity(kernels.len());

    for &id in kernels {
        let k = emit_kernel_bytes(id)?;
        let bin_rel_path = format!("kernels/{}.bin", id.name());
        let bin_abs_path = out_dir.join(&bin_rel_path);
        fs::write(&bin_abs_path, &k.text_bytes).map_err(|e| {
            FfiPackError::new(
                E_FFI_PACK_IO,
                format!(
                    "failed writing kernel blob `{}`: {e}",
                    bin_abs_path.display()
                ),
            )
        })?;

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
        notice: "Drop-in FFI bundle emitted by untrusted noble-tools. T1_NATIVE_BYTES leaves have pure Lean 4.35 byte proofs in verification/gpu-lower/proofs/; COMPILED_STDLIB_UNPROVED kernels are compiled from pure .nssa without standalone Lean byte proofs. Packaging does NOT replay proofs or admit execution.".to_string(),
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
    fs::write(&manifest_path, format!("{manifest_json}\n").as_bytes()).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed writing `{}`: {e}", manifest_path.display()),
        )
    })?;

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

fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, FfiPackError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!(
                "failed reading metadata for {label} `{}`: {e}",
                path.display()
            ),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!("{label} `{}` must not be a symlink", path.display()),
        ));
    }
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
    let file = fs::File::open(path).map_err(|e| {
        FfiPackError::new(
            E_FFI_PACK_IO,
            format!("failed opening {label} `{}`: {e}", path.display()),
        )
    })?;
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
    if raw.len() != 64 || !raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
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
    if (bytes.len() as u64) != *byte_len {
        return Err(FfiPackError::new(
            E_FFI_PACK_BINDING_DIGEST_MISMATCH,
            format!(
                "binding `{filename}` byte length mismatch: expected {byte_len}, got {}",
                bytes.len()
            ),
        ));
    }
    let actual = encode_hex(blake3::hash(&bytes).as_bytes());
    if actual != *blake3 {
        return Err(FfiPackError::new(
            E_FFI_PACK_BINDING_DIGEST_MISMATCH,
            format!("binding `{filename}` BLAKE3 mismatch: expected {blake3}, got {actual}"),
        ));
    }
    Ok(())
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
    if dir_meta.file_type().is_symlink() {
        return Err(FfiPackError::new(
            E_FFI_PACK_SYMLINK_FORBIDDEN,
            format!(
                "FFI pack directory `{}` must not be a symlink",
                dir.display()
            ),
        ));
    }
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
    if manifest_content_blake3 != expected_manifest_b3 {
        return Err(FfiPackError::new(
            E_FFI_PACK_MANIFEST_DIGEST_MISMATCH,
            format!(
                "manifest_content_blake3 mismatch: expected {expected_manifest_b3}, got {manifest_content_blake3}"
            ),
        ));
    }

    validate_lower_hex32(&so_blake3, "so_blake3")?;
    let so_rel = validate_safe_rel_path(&so_filename, "so_filename")?;
    let so_bytes = read_regular_file_bounded(&dir.join(so_rel), MAX_PACK_FILE_BYTES, &so_filename)?;
    validate_elf64_shared_object(&so_bytes)?;
    if (so_bytes.len() as u64) != so_byte_len {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_DIGEST_MISMATCH,
            format!(
                "`{so_filename}` length mismatch: expected {so_byte_len}, got {}",
                so_bytes.len()
            ),
        ));
    }
    let actual_so_b3 = encode_hex(blake3::hash(&so_bytes).as_bytes());
    if actual_so_b3 != so_blake3 {
        return Err(FfiPackError::new(
            E_FFI_PACK_SO_DIGEST_MISMATCH,
            format!("`{so_filename}` BLAKE3 mismatch: expected {so_blake3}, got {actual_so_b3}"),
        ));
    }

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
        if !seen_ids.insert(id) {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate kernel `{name}` in manifest"),
            ));
        }
        if symbol != id.symbol() {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!(
                    "kernel `{name}` symbol mismatch: expected `{}`, got `{symbol}`",
                    id.symbol()
                ),
            ));
        }
        if !seen_symbols.insert(symbol.clone()) {
            return Err(FfiPackError::new(
                E_FFI_PACK_DUPLICATE_KERNEL,
                format!("duplicate symbol `{symbol}` in manifest"),
            ));
        }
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
        if (blob_bytes.len() as u64) != *byte_len || blob_bytes.is_empty() {
            return Err(FfiPackError::new(
                E_FFI_PACK_BLOB_DIGEST_MISMATCH,
                format!(
                    "kernel blob `{bin_rel_path}` byte_len mismatch: expected {byte_len}, got {}",
                    blob_bytes.len()
                ),
            ));
        }
        let actual_blob_b3 = encode_hex(blake3::hash(&blob_bytes).as_bytes());
        if actual_blob_b3 != *artifact_blake3 {
            return Err(FfiPackError::new(
                E_FFI_PACK_BLOB_DIGEST_MISMATCH,
                format!(
                    "kernel blob `{bin_rel_path}` BLAKE3 mismatch: expected {artifact_blake3}, got {actual_blob_b3}"
                ),
            ));
        }

        let (exp_spec_id, exp_contract_id, exp_abi_id, _) =
            compute_kernel_four_layer_ids(id, isa_required, *stack_bound_bytes, &blob_bytes);
        if *spec_id != exp_spec_id || *contract_id != exp_contract_id || *abi_id != exp_abi_id {
            return Err(FfiPackError::new(
                E_FFI_PACK_INVALID_MANIFEST,
                format!("kernel `{name}` 4-layer identity binding mismatch"),
            ));
        }

        if !contains_subslice(&so_bytes, &blob_bytes) {
            return Err(FfiPackError::new(
                E_FFI_PACK_SO_BYTES_MISSING,
                format!(
                    "`{so_filename}` does not contain verbatim machine-code bytes of `{bin_rel_path}`"
                ),
            ));
        }
    }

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

        fn skip_ws(&mut self) {
            while let Some(&b) = self.bytes.get(self.pos) {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }

        fn parse_string(&mut self) -> Result<String, (&'static str, String)> {
            if self.bytes.get(self.pos) != Some(&b'"') {
                return Err(self.invalid("expected JSON string"));
            }
            self.pos += 1;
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
                    if self.bytes.get(self.pos) == Some(&b'}') {
                        self.pos += 1;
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
                        if self.bytes.get(self.pos) != Some(&b':') {
                            return Err(self.invalid("expected `:` after JSON key"));
                        }
                        self.pos += 1;
                        self.scan_value(depth + 1)?;
                        self.skip_ws();
                        match self.bytes.get(self.pos) {
                            Some(&b',') => {
                                self.pos += 1;
                            }
                            Some(&b'}') => {
                                self.pos += 1;
                                return Ok(());
                            }
                            _ => return Err(self.invalid("expected `,` or `}` in JSON object")),
                        }
                    }
                }
                b'[' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&b']') {
                        self.pos += 1;
                        return Ok(());
                    }
                    loop {
                        self.scan_value(depth + 1)?;
                        self.skip_ws();
                        match self.bytes.get(self.pos) {
                            Some(&b',') => {
                                self.pos += 1;
                            }
                            Some(&b']') => {
                                self.pos += 1;
                                return Ok(());
                            }
                            _ => return Err(self.invalid("expected `,` or `]` in JSON array")),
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
                    while let Some(&nb) = self.bytes.get(self.pos) {
                        if matches!(nb, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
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
