//! Hardened Tier-A Proof-Carrying ELF64 + Zero-Trust Loader-View Consumer (`#![forbid(unsafe_code)]`).
//!
//! FCIS split:
//! - [`elf_view`]: Pure zero-I/O ELF64 parser & zero-trust loader-view symbol/relocation verifier
//!   backed by Verus + Zero-Z3 Vermilion-verified `noble_pcc_elf_core::elf64_loader`.
//! - [`toolchain`]: BLAKE3-primary (+ legacy SHA-256 compat) Lean 4.35 / triple-kernel binary &
//!   shared-library pinning, scrubbed child process env, and exclusive `0o700` sandbox creation.

pub use noble_ssa_ast::pcc_types::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name,
    validate_carrier_ssa_ident, PccElfError, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN,
};

macro_rules! bail_elf {
    ($code:expr, $($arg:tt)+) => {
        return Err(crate::pcc_elf::PccElfError::new($code, format!($($arg)+)))
    };
}

macro_rules! ensure_elf {
    ($cond:expr, $code:expr, $($arg:tt)+) => {
        if !($cond) {
            return Err(crate::pcc_elf::PccElfError::new($code, format!($($arg)+)));
        }
    };
}

pub(super) fn elf_err(code: &str, msg: impl Into<String>) -> PccElfError {
    PccElfError::new(code, msg)
}

pub mod elf_view;
pub mod toolchain;

pub use elf_view::{
    align_up, extract_elf_dynamic_symbol_text_loader_view_only, extract_elf_symbol_text,
    extract_elf_symbol_text_with_max_bytes, parse_elf64_full, read_u16_le, read_u32_le,
    read_u64_le, Elf64Parsed, Elf64Phdr, Elf64ShdrFull, ExtractedSymbolText, ELF64_EHDR_SIZE,
    ELF64_SHDR_MIN_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, MAX_PCC_LINKED_TEXT_BYTES,
    MAX_PCC_NOTE_BYTES, MAX_PCC_TEXT_BYTES, SHN_LORESERVE, SHN_XINDEX, SHT_NOTE,
};

pub use toolchain::{
    apply_scrubbed_lean_env, apply_scrubbed_lean_env_with_paths,
    create_exclusive_private_sandbox_dir, create_unique_private_sandbox_root,
    current_effective_uid, emit_lean_byte_list, hash_file_blake3_hex, hash_file_sha256_hex,
    normalize_hash_64_hex, parse_expected_olean_blake3_csv, resolve_and_verify_independent_kernel_tools,
    resolve_and_verify_independent_kernel_tools_with_env, resolve_and_verify_lean_toolchain,
    resolve_and_verify_lean_toolchain_with_env, resolve_default_lean_bin,
    resolve_portable_tool_path, set_mode_checked, sha256_bytes, sha256_hex,
    verify_nix_store_anchored_path, LeanTrustOptions, ToolchainSearchEnv,
    VerifiedIndependentKernelTools, VerifiedLeanToolchain, DEFAULT_LEAN_BIN,
    DEFAULT_LEAN_TIMEOUT_MS, DEFAULT_PROOF_DIR, NOBLE_TOOLCHAIN_DIR_ENV,
    PINNED_CON_RON_435_BLAKE3, PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_BLAKE3,
    PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_PATH,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LEAN_435_STORE_PREFIX,
    PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_BLAKE3,
    PINNED_NANODA_435_SHA256,
};

#[cfg(test)]
mod tests;
