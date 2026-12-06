//! GPU-HW-45D: Hardened Tier-A Proof-Carrying ELF + Zero-Trust Loader-View BTV Consumer.
//!
//! Zero-trust PCC architecture (`#![forbid(unsafe_code)]`):
//! - **Data-only `.note.noble.proof` (`noble-pcc-btv/v2`)**: ZERO tactic / Lean code fields.
//!   Legacy v1 notes or any note smuggling `lean_proof_tactic` / unknown keys fail closed with
//!   `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
//! - **Loader-view ELF64 binding**: Parses `PT_LOAD` + `PT_DYNAMIC` + `.dynsym`, enforces
//!   `EI_VERSION == EV_CURRENT (1)` and `e_version == EV_CURRENT (1)` (`E_PCC_ELF_BAD_VERSION`),
//!   unconditionally rejects `e_phnum == PN_XNUM` on `ET_DYN`/`ET_EXEC` (`E_PCC_ELF_PN_XNUM_FORBIDDEN`), enforces a
//!   strict closed program-header allowlist (`PT_NULL`, `PT_LOAD`, `PT_DYNAMIC`, and exactly one
//!   non-exec `PT_GNU_STACK` on dynamic carriers -> `E_PCC_MISSING_NONEXEC_STACK` /
//!   `E_PCC_DUPLICATE_GNU_STACK` / `E_PCC_EXEC_STACK_FORBIDDEN`; rejecting `PT_INTERP` ->
//!   `E_PCC_ELF_INTERP_FORBIDDEN`, `PT_TLS` -> `E_PCC_TLS_FORBIDDEN`, `PT_PHDR`/`PT_NOTE`/
//!   `PT_GNU_EH_FRAME`/`PT_GNU_PROPERTY`/`PT_GNU_RELRO` and unknown `p_type` ->
//!   `E_PCC_ELF_UNSUPPORTED_PHDR`), reconciles `PT_DYNAMIC.p_flags` with its single containing
//!   `PT_LOAD.p_flags` (`E_PCC_ELF_DYNAMIC_PERMS_MISMATCH`), rejects `W+X` segments (`E_PCC_WX_SEGMENT`),
//!   zero-length `PT_LOAD` segments (`E_PCC_ELF_EMPTY_PT_LOAD`), out-of-order `PT_LOAD` segments in
//!   original program-header order (`E_PCC_ELF_PT_LOAD_UNORDERED`), overlapping `PT_LOAD` byte/4 KiB
//!   page ranges (`E_PCC_OVERLAPPING_PT_LOAD`, `E_PCC_ELF_PAGE_OVERLAP`), `PT_LOAD` page/alignment
//!   incongruence (`E_PCC_ELF_PAGE_CONGRUENCE`), multiple executable `PT_LOAD` segments
//!   (`E_PCC_MULTIPLE_EXEC_SEGMENTS`), multiple `PT_DYNAMIC` program headers
//!   (`E_PCC_ELF_MULTIPLE_PT_DYNAMIC`), `PT_DYNAMIC` overlapping any other loader-consumed metadata
//!   or function code (`E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA`), `DT_NEEDED` (`E_PCC_DT_NEEDED_FORBIDDEN`),
//!   `DT_FILTER`/`DT_AUXILIARY`/`DT_AUDIT`/`DT_DEPAUDIT` (`E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP`),
//!   `DT_TEXTREL`/`DF_TEXTREL` (`E_PCC_TEXTREL_FORBIDDEN`), `.init_array`/`DT_INIT`/
//!   `DT_INIT_ARRAY`/`DT_PREINIT_ARRAY` (`E_PCC_UNVERIFIED_INIT_ARRAY`, unconditional on tag
//!   presence even when `d_val == 0`), `.fini_array`/`.fini`/`DT_FINI`/`DT_FINI_ARRAY`
//!   (`E_PCC_UNVERIFIED_FINI_ARRAY`, unconditional on tag presence even when `d_val == 0`),
//!   `DT_RELR`/`SHT_RELR` (`E_PCC_RELR_FORBIDDEN`), PLT/GOT dynamic tags
//!   (`DT_PLTGOT`/`DT_JMPREL`/`DT_PLTRELSZ`/`DT_PLTREL`/`DT_BIND_NOW` ->
//!   `E_PCC_ELF_FORBIDDEN_PLT_GOT`), GNU symbol versioning tags/sections
//!   (`DT_VERSYM`/`DT_VERDEF*`/`DT_VERNEED*`/`SHT_GNU_versym`/`SHT_GNU_verdef`/`SHT_GNU_verneed`
//!   -> `E_PCC_ELF_UNSUPPORTED_VERSION_META`), non-allowlisted or duplicate dynamic tags
//!   (`E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG`, `E_PCC_ELF_DUPLICATE_DYNAMIC_TAG`), incomplete
//!   `DT_RELA`/`DT_REL` tag groups (`E_PCC_ELF_INCOMPLETE_RELOC_GROUP`), invalid
//!   `DT_RELACOUNT`/`DT_RELCOUNT` relative-relocation prefixes (`E_PCC_ELF_BAD_RELACOUNT`,
//!   `E_PCC_ELF_BAD_RELCOUNT`), `STT_GNU_IFUNC` (`E_PCC_IFUNC_FORBIDDEN`), `STB_WEAK`
//!   (`E_PCC_WEAK_SYMBOL_FORBIDDEN`), non-exported/non-function/non-default-visibility targets
//!   (`E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC`), zero-vaddr loaded symbols (`E_PCC_ELF_SYMBOL_ZERO_VADDR`),
//!   duplicate symbols (`E_PCC_DUPLICATE_SYMBOL`), `DT_STRTAB`/`DT_STRSZ`/`.dynstr` mismatches,
//!   physical-span deduplicated (`(sh_offset, sh_size)`) & cumulative file-size-budgeted
//!   (`E_PCC_ELF_STRTAB_BUDGET_EXCEEDED`) linear `O(elf_len)` string-table indexing across
//!   `.shstrtab`, `.strtab`, and `.dynstr`, cumulative physical-capacity-bounded symbol-row
//!   scanning (`E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`) with pre-indexed `SHT_SYMTAB_SHNDX`, and
//!   cumulative relocation-byte scan budgeting (`E_PCC_ELF_RELOC_BUDGET_EXCEEDED`, capped at
//!   `2 * elf_len` across `DT_RELA`/`DT_REL` and `SHT_RELA`/`SHT_REL`)
//!   (`E_PCC_ELF_DYNSTR_EXTENT_MISMATCH`, `E_PCC_ELF_INVALID_DYNSTR_NAME`),
//!   runtime-readable (`PF_R`) `PT_LOAD` containment for all loader-dereferenced metadata
//!   (`PT_DYNAMIC`, `DT_SYMTAB`, `DT_STRTAB`, `DT_HASH`, `DT_GNU_HASH`, `DT_RELA`, `DT_REL`,
//!   and any loader-mapped program-header table `[e_phoff, e_phoff + e_phnum * 56)` ->
//!   `E_PCC_ELF_METADATA_NOT_READABLE`),
//!   `DT_SYMTAB`/`DT_STRTAB`/`.symtab`/`.dynsym`/`.text`/`PT_LOAD`
//!   splits (`E_PCC_LOADER_VIEW_MISMATCH`), missing/mismatched/cyclic `DT_HASH`/`DT_GNU_HASH` tables
//!   (with exact glibc power-of-two `bloom_size`, `bloom_shift < 32`, and shared `st_value != 0`
//!   exportable predicate) and loader-lookup mismatches (`E_PCC_ELF_MISSING_DYNSYM_HASH`,
//!   `E_PCC_ELF_BAD_DYNSYM_HASH`, `E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`,
//!   `E_PCC_ELF_SYSV_HASH_CYCLE`, `E_PCC_ELF_HASH_LOOKUP_MISMATCH`), relocations overlapping function
//!   code (`E_PCC_RELOC_IN_FUNC`), externally resolved or non-zero-`r_sym` relocations in dynamic
//!   carriers (`E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`), targeting non-writable/executable destinations
//!   or crossing adjacent `PT_LOAD` seams (`E_PCC_ELF_RELOC_NONWRITABLE_DEST`), or overwriting
//!   loader-consumed metadata (`E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`, O(log n) binary-search
//!   interval policy).
//! - **Consumer-owned Lean 4.35 theorem + programmatic environment audit**: Interpolates ONLY
//!   typed hex bytes and parsed `NobleSsaSem.Program` constructors into the fixed consumer-owned
//!   System V ABI theorem (`X86_64Sem.abiRefines`), executes Lean in an isolated read-only
//!   working dir with sanitized env and hard 30s timeout (`E_PCC_LEAN_TIMEOUT`), audits
//!   `ConstantInfo.type` + `Lean.collectAxioms` programmatically inside Lean (`CommandElabM`),
//!   and requires exit code 0 plus exact `NOBLE_PCC_AUDIT_OK:[...]` sentinel
//!   (`E_PCC_MISSING_AUDIT_SENTINEL`).
//! - **Direct W^X execution handoff**: Returns `verified_text_bytes_hex` in `verify-elf-pcc`
//!   JSON output so callers can map and execute the exact verified byte slice directly in a
//!   private `PROT_READ|PROT_EXEC` page with zero `dlopen` TOCTOU.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::{
    elf_gnu_hash as core_elf_gnu_hash, elf_sysv_hash as core_elf_sysv_hash,
    find_containing_pt_load as core_find_containing_pt_load,
    parse_elf64_header as core_parse_elf64_header, read_u16_le as core_read_u16_le,
    read_u32_le as core_read_u32_le, read_u64_le as core_read_u64_le,
    validate_pt_load_geometry as core_validate_pt_load_geometry, ElfCoreError, PtLoadEntry,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{parse_strict_json_object, StrictJsonError};

pub const PCC_NOTE_SECTION: &str = ".note.noble.proof";
pub const PCC_NOTE_OWNER: &str = "NOBLE";
pub const PCC_NOTE_TYPE_PROOF: u32 = 0x4e42_4c50; // "NBLP"
pub const PCC_PROOF_SCHEMA: &str = "noble-pcc-btv/v2";
pub const PCC_SEMANTICS_DOMAIN: &str = "noble-pcc-semantics/v2";
pub const PCC_CACHE_KEY_DOMAIN: &str = "noble-pcc-cache-key/v2";
pub const PCC_THEOREM_NAME: &str = "noble_btv_sound";
pub const PCC_AUDIT_MARKER_PREFIX: &str = "NOBLE_PCC_AUDIT_OK:[";
pub const PCC_AUDIT_NONCE_PREFIX: &str = "NOBLE_PCC_AUDIT_OK:";
pub const PCC_OLEAN_MANIFEST_SCHEMA: &str = "noble-pcc-olean-manifest/v1";
pub const PCC_TCB_DISCLOSURE_SCHEMA: &str = "noble-pcc-tcb-disclosure/v1";
pub const PCC_ASSURANCE_TIER: &str = "Tier A (4-arg scalar leaf, System V ABI + poison flags, translation revalidation via Lean 4.35 ofReduceBool)";
pub const PCC_ASSURANCE_TIER_UNPINNED_DIAG: &str = "Diagnostic (unpinned-dev: unauthenticated base .oleans or unpinned Lean/semantics — NOT production-admissible)";
/// Compiled-in BLAKE3 anchor for the scalar semantics source closure
/// (`NobleSsaSem.lean` + `X86_64Sem.lean` under `PCC_SEMANTICS_DOMAIN`).
/// Enforced pre-elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`) unless `--expected-source-closure`
/// or `--allow-unpinned-semantics` is explicitly passed.
pub const PINNED_SCALAR_SEMANTICS_BLAKE3: &str =
    "3746916619e75ed22b1d4b7cd77ed275f6f631d311fabd5aca3ebdb896529f59";
pub const DEFAULT_LEAN_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";
/// Immutable read-only Nix store prefix anchoring the pinned Lean 4.35.0 release toolchain closure.
/// Any relocated copy (even with identical SHA-256!) outside this prefix is rejected fail-closed
/// with `E_PCC_LEAN_UNANCHORED_PATH` unless `--allow-unpinned-lean` is explicitly specified.
pub const PINNED_LEAN_435_STORE_PREFIX: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/";
/// Cryptographic SHA-256 of the pinned Lean 4.35.0 release executable bytes on disk.
/// Verifiers fail closed with `E_PCC_LEAN_BINARY_MISMATCH` before spawning any `lean` binary
/// whose SHA-256 does not match this anchor (unless explicitly overridden via
/// `--expected-lean-sha256` or explicitly opted out via `--allow-unpinned-lean`).
pub const PINNED_LEAN_435_BINARY_SHA256: &str =
    "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
/// Cryptographic SHA-256 of the pinned Lean 4.35.0 runtime shared library
/// (`../lib/lean/libleanshared.so` sibling to `lean`).
/// Verifiers fail closed with `E_PCC_LIBLEANSHARED_MISMATCH` before spawning any `lean` binary
/// whose sibling `libleanshared.so` is missing or whose SHA-256 differs (unless explicitly
/// overridden via `--expected-libleanshared-sha256` or opted out via `--allow-unpinned-lean`).
pub const PINNED_LIBLEANSHARED_435_SHA256: &str =
    "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
/// Cryptographic SHA-256 of the pinned Lean 4.35.0 `libInit_shared.so` sibling shared library
/// (`../lib/lean/libInit_shared.so`).
pub const PINNED_LIBINIT_SHARED_435_SHA256: &str =
    "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
/// Cryptographic SHA-256 of the pinned Lean 4.35.0 `leanexport` executable.
pub const PINNED_LEANEXPORT_435_SHA256: &str =
    "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
/// Cryptographic SHA-256 of the pinned independent Rust Lean 4 kernel (`nanoda_bin`).
pub const PINNED_NANODA_435_SHA256: &str =
    "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
/// Cryptographic SHA-256 of the pinned Aeneas-verified independent Rust Lean 4 kernel (`con-ron`).
pub const PINNED_CON_RON_435_SHA256: &str =
    "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
/// Cryptographic SHA-256 of the pinned `leanchecker-paranoid` executable.
pub const PINNED_LEANCHECKER_PARANOID_435_SHA256: &str =
    "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
pub const DEFAULT_PROOF_DIR: &str = "verification/gpu-lower/proofs";

/// Strict DoS bounds enforced fail-closed by both producer and zero-trust consumer.
pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
/// Maximum executable `.text` image size allowed for linked compositional PCC binaries (256 KiB).
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;
const OLEAN_COMPILE_TIMEOUT_MS: u64 = 90_000;
const LEAN_VERSION_TIMEOUT_MS: u64 = 10_000;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_MIN_SIZE: usize = 56;
const ELF64_SHDR_MIN_SIZE: usize = 64;
const ELF64_SYM_SIZE: usize = 24;
const ELF64_RELA_SIZE: usize = 24;
const ELF64_REL_SIZE: usize = 16;
const ELF64_DYN_SIZE: usize = 16;
const ELF_PAGE_SIZE: u64 = 4096;
const ELF_PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;

const PT_NULL: u32 = 0;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
const PT_TLS: u32 = 7;
const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PT_GNU_PROPERTY: u32 = 0x6474_e553;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;
const PF_R: u32 = 0x4;
const PN_XNUM: u16 = 0xffff;

const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;
const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_RELR: u32 = 19;
const SHT_GNU_VERDEF: u32 = 0x6fff_fffd;
const SHT_GNU_VERNEED: u32 = 0x6fff_fffe;
const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;
const SHN_XINDEX: u16 = 0xffff;

#[cfg(test)]
const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
#[cfg(test)]
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;
#[cfg(test)]
const STV_INTERNAL: u8 = 1;
#[cfg(test)]
const STV_HIDDEN: u8 = 2;
const STV_PROTECTED: u8 = 3;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTGOT: i64 = 3;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_INIT: i64 = 12;
const DT_FINI: i64 = 13;
const DT_REL: i64 = 17;
const DT_RELSZ: i64 = 18;
const DT_RELENT: i64 = 19;
const DT_PLTREL: i64 = 20;
const DT_TEXTREL: i64 = 22;
const DT_JMPREL: i64 = 23;
const DT_BIND_NOW: i64 = 24;
const DT_INIT_ARRAY: i64 = 25;
const DT_FINI_ARRAY: i64 = 26;
const DT_INIT_ARRAYSZ: i64 = 27;
const DT_FINI_ARRAYSZ: i64 = 28;
const DT_FLAGS: i64 = 30;
const DT_PREINIT_ARRAY: i64 = 32;
const DT_PREINIT_ARRAYSZ: i64 = 33;
const DT_RELRSZ: i64 = 35;
const DT_RELR: i64 = 36;
const DT_RELRENT: i64 = 37;
const DT_GNU_HASH: i64 = 0x6fff_fef5;
const DT_DEPAUDIT: i64 = 0x6fff_fefb;
const DT_AUDIT: i64 = 0x6fff_fefc;
const DT_VERSYM: i64 = 0x6fff_fff0;
const DT_RELACOUNT: i64 = 0x6fff_fff9;
const DT_RELCOUNT: i64 = 0x6fff_fffa;
const DT_FLAGS_1: i64 = 0x6fff_fffb;
const DT_VERDEF: i64 = 0x6fff_fffc;
const DT_VERDEFNUM: i64 = 0x6fff_fffd;
const DT_VERNEED: i64 = 0x6fff_fffe;
const DT_VERNEEDNUM: i64 = 0x6fff_ffff;
const DT_AUXILIARY: i64 = 0x7fff_fffd;
const DT_FILTER: i64 = 0x7fff_ffff;
const DF_TEXTREL: u64 = 0x4;

// Standard non-resolver x86_64 relocation types permitted strictly outside the certified function.
const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_GOT32: u32 = 3;
const R_X86_64_PLT32: u32 = 4;
/// Forbidden relocation with symbol-size-dependent write width (rejected fail-closed with
/// `E_PCC_ELF_UNSUPPORTED_RELOCATION`).
#[cfg(test)]
const R_X86_64_COPY: u32 = 5;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_PC64: u32 = 24;
/// Indirect resolver-bearing relocation: executes arbitrary resolver code at load time -> FORBIDDEN!
const R_X86_64_IRELATIVE: u32 = 37;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub use noble_ssa::pcc_ssa::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name,
    validate_carrier_ssa_ident, PccElfError, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN,
};

/// Strictly data-only ELF `.note.noble.proof` JSON payload (`noble-pcc-btv/v2`).
///
/// Carries ZERO proof tactics or Lean source code. Any unknown field or legacy schema
/// is rejected fail-closed with `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NoblePccProofNote {
    pub schema: String,
    pub fn_name: String,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_source: String,
    pub ssa_blake3: String,
    pub lean_version: String,
    pub verified_axioms: Vec<String>,
    #[serde(default)]
    pub proof_cache_key: String,
    #[serde(default)]
    pub assurance_tier: String,
    pub btv_proved: bool,
}

/// Receipt returned by `prove-elf-btv`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct ProveElfBtvReceipt {
    pub status: String,
    pub proved: bool,
    pub schema: String,
    pub fn_name: String,
    pub elf_path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub out_elf_path: Option<String>,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub semantics_blake3: String,
    pub proof_cache_key: String,
    pub assurance_tier: String,
    pub lean_version: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub btv_proved: bool,
}

/// Receipt returned by `verify-elf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfPccReceipt {
    pub status: String,
    pub verified: bool,
    pub schema: String,
    pub error_code: Option<String>,
    pub error: Option<String>,
    pub fn_name: String,
    pub elf_path: String,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub verified_text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub semantics_blake3: String,
    pub proof_cache_key: String,
    pub assurance_tier: String,
    pub lean_version: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    #[serde(default)]
    pub base_oleans_authenticated: bool,
    pub trust_model: String,
}

/// Cryptographic trust-root options enforced before spawning Lean or trusting cached `.olean`s.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanTrustOptions {
    /// Optional override for the expected 64-hex SHA-256 of the `lean` executable bytes.
    /// When `None` and `allow_unpinned_lean == false`, defaults to `PINNED_LEAN_435_BINARY_SHA256`.
    pub expected_lean_sha256: Option<String>,
    /// Optional override for the expected 64-hex SHA-256 of sibling `../lib/lean/libleanshared.so`.
    /// When `None` and `allow_unpinned_lean == false` (and using the pinned `lean` binary),
    /// defaults to `PINNED_LIBLEANSHARED_435_SHA256` (`E_PCC_LIBLEANSHARED_MISMATCH`).
    pub expected_libleanshared_sha256: Option<String>,
    /// Explicit opt-in to bypass default `PINNED_LEAN_435_BINARY_SHA256` /
    /// `PINNED_LIBLEANSHARED_435_SHA256` pinning (default: `false`, strict fail-closed).
    pub allow_unpinned_lean: bool,
    /// Explicit opt-in to bypass compiled-in semantics closure pinning (e.g.
    /// `PINNED_CALL_LINK_SEMANTICS_BLAKE3`); marks `trust_model = "unpinned-dev"` (default: `false`).
    pub allow_unpinned_semantics: bool,
    /// Optional expected 64-hex BLAKE3 digest of the Lean semantics source closure.
    /// Fails closed with `E_PCC_SOURCE_CLOSURE_MISMATCH` if the proof library sources differ.
    pub expected_source_closure: Option<String>,
    /// Optional explicit per-module `.olean` BLAKE3 pins (`mod_name -> 64-hex`).
    /// Defeats same-UID cache co-editing of `.olean` + `manifest.json` fail-closed with
    /// `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED` / `E_PCC_OLEAN_CACHE_TAMPERED`.
    pub expected_olean_blake3: BTreeMap<String, String>,
    /// When `true`, refuses any cached `.olean` entry unless every module has an explicit
    /// external/compiled-in BLAKE3 pin (`E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`).
    pub require_pinned_oleans: bool,
    /// Explicit diagnostic opt-in to reuse an unpinned warm `--olean-dir` without complete
    /// external `--require-pinned-oleans --expected-olean-blake3` pins. Downgrades `trust_model`
    /// to `"unpinned-dev"`, suppresses `authenticated_base_olean_pins`, and is ALWAYS forbidden
    /// on `--register-store` (default: `false`, fail-closed `E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN`).
    pub allow_unpinned_base_cache: bool,
}

#[derive(Clone, Debug)]
pub struct ProveElfBtvArgs {
    pub elf_path: PathBuf,
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub out_elf_path: Option<PathBuf>,
    pub cold_verify: bool,
    pub trust: LeanTrustOptions,
}

#[derive(Clone, Debug)]
pub struct VerifyElfPccArgs {
    pub elf_path: PathBuf,
    pub expected_ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub cold_verify: bool,
    pub trust: LeanTrustOptions,
}

/// Raw `.text` bytes extracted via the loader view (`PT_LOAD` + `.dynsym`, cross-checked
/// against `.symtab` and `.text`) for a specific function symbol from an ELF64 file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedSymbolText {
    pub fn_name: String,
    pub section_name: String,
    pub section_index: usize,
    pub file_offset: u64,
    pub vaddr: u64,
    pub bytes: Vec<u8>,
    pub hex: String,
    pub blake3: String,
}

/// Structured failure from `verify-elf-pcc`, boxed to keep `Result` small.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyElfPccFailure {
    pub error: PccElfError,
    pub text_blake3: Option<String>,
    pub ssa_blake3: Option<String>,
}

/// Operand in a pure-`i64` `noble-ssa/0` program (`NobleSsaSem.Operand`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccSsaOperand {
    Var(usize),
    Imm(i64),
}

/// Binary scalar `i64` operations (`NobleSsaSem.BinOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccBinOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    Lt,
    Eq,
}

impl PccBinOp {
    fn lean_ctor(self) -> &'static str {
        match self {
            PccBinOp::Add => ".add",
            PccBinOp::Sub => ".sub",
            PccBinOp::Mul => ".mul",
            PccBinOp::Xor => ".xor",
            PccBinOp::And => ".and",
            PccBinOp::Or => ".or",
            PccBinOp::Shl => ".shl",
            PccBinOp::Shr => ".shr",
            PccBinOp::Lt => ".lt",
            PccBinOp::Eq => ".eq",
        }
    }
}

/// Structured SSA statement (`NobleSsaSem.Stmt`), preserving DAG sharing and nested `if`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccSsaStmt {
    Bin {
        dst: usize,
        op: PccBinOp,
        lhs: PccSsaOperand,
        rhs: PccSsaOperand,
    },
    Neg {
        dst: usize,
        arg: PccSsaOperand,
    },
    Ite {
        dst: usize,
        cond: PccSsaOperand,
        then_stmts: Vec<PccSsaStmt>,
        then_yield: PccSsaOperand,
        else_stmts: Vec<PccSsaStmt>,
        else_yield: PccSsaOperand,
    },
}

/// Parsed pure-`i64` `noble-ssa/0` function matching `NobleSsaSem.Program`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccSsaFunction {
    pub name: String,
    pub params: Vec<String>,
    pub stmts: Vec<PccSsaStmt>,
    pub ret: PccSsaOperand,
}

// ============================================================================
// Pure Safe Rust ELF64 Parsing, Loader-View Binding & `.note.noble.proof` I/O
// ============================================================================

#[derive(Clone, Debug)]
struct Elf64Phdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

#[derive(Clone, Debug)]
struct Elf64ShdrFull<'a> {
    index: usize,
    name: &'a str,
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
    data: &'a [u8],
}

#[derive(Clone, Debug)]
struct Elf64Parsed<'a> {
    file_len: usize,
    e_type: u16,
    e_machine: u16,
    e_phoff: u64,
    phdr_table_bytes: u64,
    e_shentsize: usize,
    e_shstrndx: usize,
    phdrs: Vec<Elf64Phdr>,
    sections: Vec<Elf64ShdrFull<'a>>,
    /// Pre-indexed `SHT_SYMTAB_SHNDX` lookup: `symtab_sh_idx -> shndx_sh_idx`.
    /// Built once in `parse_elf64_full` (rejecting duplicate `SHT_SYMTAB_SHNDX` for the same
    /// `sh_link`) so `find_symbol_in_table` resolves `SHN_XINDEX` in `O(log s)` without
    /// rescanning all sections per symbol table.
    symtab_shndx_by_symtab: BTreeMap<usize, usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ResolvedSymbol {
    sym_idx: usize,
    sec_idx: usize,
    st_shndx_raw: u16,
    st_info: u8,
    st_other: u8,
    st_value: u64,
    st_size: u64,
    st_bind: u8,
    st_type: u8,
    st_vis: u8,
}

#[derive(Clone, Debug, Default)]
struct DynamicInfo {
    dt_hash: Option<u64>,
    dt_gnu_hash: Option<u64>,
    dt_symtab: Option<u64>,
    dt_strtab: Option<u64>,
    dt_strsz: Option<u64>,
    dt_syment: Option<u64>,
    dt_rela: Option<u64>,
    dt_relasz: Option<u64>,
    dt_relaent: Option<u64>,
    dt_relacount: Option<u64>,
    dt_rel: Option<u64>,
    dt_relsz: Option<u64>,
    dt_relent: Option<u64>,
    dt_relcount: Option<u64>,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    core_read_u16_le(bytes, off)
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    core_read_u32_le(bytes, off)
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    core_read_u64_le(bytes, off)
}

fn read_i64_le(bytes: &[u8], off: usize) -> Option<i64> {
    read_u64_le(bytes, off).map(|v| v as i64)
}

fn align_up(n: usize, align: usize) -> Option<usize> {
    debug_assert!(align.is_power_of_two());
    n.checked_add(align - 1).map(|v| v & !(align - 1))
}

/// Pre-indexed ELF string table (`.dynstr`, `.shstrtab`, `.strtab`) providing strict `O(1)`
/// NUL-terminated UTF-8 C-string lookup after a single linear `O(strtab_len)` prepass
/// (`#![forbid(unsafe_code)]`).
///
/// Immune to shared-suffix quadratic DoS across ALL ELF string tables: total lookup cost across
/// `count` entries is strictly `O(strtab_len + count)`.
#[derive(Clone, Debug)]
struct IndexedStrtab<'a> {
    byte_len: usize,
    /// Validated NUL-terminated UTF-8 suffix slices `(valid_suffix_start_offset, slice)`.
    segments: Vec<(usize, &'a str)>,
    /// Maps each byte offset `i` in `0..byte_len` to its index in `segments`, or `usize::MAX`
    /// if `i` does not start a valid NUL-terminated UTF-8 C-string within `raw`.
    slot_segment: Vec<usize>,
}

impl<'a> IndexedStrtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let byte_len = raw.len();
        let mut segments: Vec<(usize, &'a str)> = Vec::new();
        let mut slot_segment = vec![usize::MAX; byte_len];

        let mut seg_start = 0usize;
        while seg_start < byte_len {
            let Some(rel_nul) = raw[seg_start..].iter().position(|&b| b == 0) else {
                // Trailing bytes after the last NUL terminator are unterminated; leave as usize::MAX.
                break;
            };
            let nul_pos = seg_start + rel_nul;

            // Find the earliest byte offset `valid_suffix_start` in `seg_start..=nul_pos`
            // such that `&raw[valid_suffix_start..nul_pos]` is valid UTF-8.
            // Each byte in `[seg_start..nul_pos)` is scanned at most once -> O(seg_len).
            let mut cursor = seg_start;
            let mut valid_suffix_start = seg_start;
            let valid_slice: &'a str = loop {
                match std::str::from_utf8(&raw[cursor..nul_pos]) {
                    Ok(s) => break s,
                    Err(err) => {
                        let err_pos = cursor + err.valid_up_to();
                        let advance = err.error_len().unwrap_or(nul_pos - err_pos);
                        cursor = err_pos + advance;
                        valid_suffix_start = cursor;
                    }
                }
            };

            let seg_id = segments.len();
            segments.push((valid_suffix_start, valid_slice));
            for (rel, slot) in slot_segment[valid_suffix_start..=nul_pos]
                .iter_mut()
                .enumerate()
            {
                let offset = valid_suffix_start + rel;
                if offset == nul_pos || (raw[offset] & 0xc0) != 0x80 {
                    *slot = seg_id;
                }
            }

            seg_start = nul_pos + 1;
        }

        Self {
            byte_len,
            segments,
            slot_segment,
        }
    }

    /// Reads a NUL-terminated UTF-8 C-string at byte offset `off` in strict `O(1)` time,
    /// returning `None` on out-of-bounds offset, missing NUL terminator, mid-UTF-8 continuation
    /// byte, or invalid UTF-8 bytes.
    fn get_cstr_opt(&self, off: usize) -> Option<&'a str> {
        let seg_id = *self.slot_segment.get(off)?;
        if seg_id == usize::MAX {
            return None;
        }
        let (seg_start, seg_str) = self.segments[seg_id];
        let rel = off - seg_start;
        seg_str.get(rel..)
    }

    /// Strictly reads a NUL-terminated UTF-8 symbol name at byte offset `st_name` in O(1) time.
    /// Fails closed with `E_PCC_ELF_INVALID_DYNSTR_NAME` on out-of-bounds `st_name`, missing NUL
    /// terminator, mid-UTF-8 continuation byte, or non-UTF-8 bytes.
    fn get_cstr(
        &self,
        st_name: usize,
        sym_idx: usize,
        table_label: &str,
    ) -> Result<&'a str, PccElfError> {
        let seg_id = *self.slot_segment.get(st_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_INVALID_DYNSTR_NAME",
                format!(
                    "{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} is out of bounds for mapped DT_STRTAB/DT_STRSZ ({} bytes)",
                    self.byte_len
                ),
            )
        })?;
        if seg_id == usize::MAX {
            return Err(PccElfError::new(
                "E_PCC_ELF_INVALID_DYNSTR_NAME",
                format!(
                    "{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} has no NUL terminator or is not valid UTF-8 within mapped DT_STRTAB/DT_STRSZ ({} bytes)",
                    self.byte_len
                ),
            ));
        }
        let (seg_start, seg_str) = self.segments[seg_id];
        let rel = st_name - seg_start;
        seg_str.get(rel..).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_INVALID_DYNSTR_NAME",
                format!(
                    "{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} is not on a valid UTF-8 boundary within mapped DT_STRTAB/DT_STRSZ"
                ),
            )
        })
    }
}

/// Backing physical file byte span `(file_offset, byte_len)` of an ELF string table section.
///
/// Keying `StrtabIndexCache` by physical span guarantees that multiple distinct `SHT_STRTAB`
/// section headers aliasing the exact same file bytes share a SINGLE `IndexedStrtab` allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct StrtabPhysicalSpan {
    file_offset: usize,
    byte_len: usize,
}

impl StrtabPhysicalSpan {
    fn for_section(sh: &Elf64ShdrFull<'_>) -> Self {
        if sh.data.is_empty() {
            Self {
                file_offset: 0,
                byte_len: 0,
            }
        } else {
            // `parse_elf64_full` already proved `sh_offset` fits in `usize` and
            // `sh_offset + sh_size <= elf_bytes.len()` for every non-NOBITS non-empty section.
            Self {
                file_offset: sh.sh_offset as usize,
                byte_len: sh.data.len(),
            }
        }
    }
}

/// Physical-span deduplicated, file-size-budgeted lazy cache of pre-indexed `SHT_STRTAB` tables
/// (`BTreeMap<StrtabPhysicalSpan, IndexedStrtab<'a>>`).
///
/// Guarantees:
/// 1. Any number of distinct `SHT_STRTAB` section headers aliasing the same physical byte span
///    `(sh_offset, sh_size)` share ONE single `IndexedStrtab`.
/// 2. Across all non-identical physical spans indexed in the cache, `cumulative_indexed_bytes`
///    never exceeds `max_indexed_bytes` (`elf_bytes.len()`), failing closed with
///    `E_PCC_ELF_STRTAB_BUDGET_EXCEEDED` against pathological overlapping string-table attacks.
/// 3. Total preprocessing + lookup remains strictly `O(elf_bytes.len() + total_symbol_count)`.
#[derive(Debug)]
struct StrtabIndexCache<'a> {
    by_physical_span: BTreeMap<StrtabPhysicalSpan, IndexedStrtab<'a>>,
    cumulative_indexed_bytes: usize,
    max_indexed_bytes: usize,
    #[cfg(test)]
    build_count: usize,
}

impl<'a> StrtabIndexCache<'a> {
    /// Creates an empty cache bounded by the backing ELF file size (`elf_bytes.len()`).
    fn new(max_indexed_bytes: usize) -> Self {
        Self {
            by_physical_span: BTreeMap::new(),
            cumulative_indexed_bytes: 0,
            max_indexed_bytes,
            #[cfg(test)]
            build_count: 0,
        }
    }

    /// Seeds the cache with an already-indexed string table (e.g., the validated `.dynstr`
    /// slice whose bytes were already verified equal to `dynstr.data`), keyed by its backing
    /// physical span `(sh_offset, sh_size)` and accounted against `max_indexed_bytes`.
    fn insert_preindexed(
        &mut self,
        strtab: &Elf64ShdrFull<'a>,
        indexed: IndexedStrtab<'a>,
    ) -> Result<(), PccElfError> {
        use std::collections::btree_map::Entry;

        let span = StrtabPhysicalSpan::for_section(strtab);
        if let Entry::Vacant(vac) = self.by_physical_span.entry(span) {
            let next_bytes = self
                .cumulative_indexed_bytes
                .checked_add(indexed.byte_len)
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED",
                        format!(
                            "cumulative indexed SHT_STRTAB bytes overflowed while seeding `{}` ({} bytes, budget={} bytes)",
                            strtab.name, indexed.byte_len, self.max_indexed_bytes
                        ),
                    )
                })?;
            if next_bytes > self.max_indexed_bytes {
                return Err(PccElfError::new(
                    "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED",
                    format!(
                        "cumulative indexed SHT_STRTAB bytes ({next_bytes}) exceeds ELF file size budget ({}) while seeding `{}` [0x{:x}, +0x{:x})",
                        self.max_indexed_bytes, strtab.name, span.file_offset, span.byte_len
                    ),
                ));
            }
            self.cumulative_indexed_bytes = next_bytes;
            vac.insert(indexed);
        }
        Ok(())
    }

    /// Resolves and validates `elf.sections[strtab_idx]` as `SHT_STRTAB`, deduplicating by
    /// backing physical byte span `(sh_offset, sh_size)` and enforcing `cumulative_indexed_bytes
    /// <= max_indexed_bytes` (`E_PCC_ELF_STRTAB_BUDGET_EXCEEDED`).
    fn get_or_build_required(
        &mut self,
        elf: &Elf64Parsed<'a>,
        strtab_idx: usize,
        table_label: &str,
    ) -> Result<&IndexedStrtab<'a>, PccElfError> {
        use std::collections::btree_map::Entry;

        let strtab = elf.sections.get(strtab_idx).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_STRTAB_MISSING",
                format!("{table_label} sh_link ({strtab_idx}) out of bounds"),
            )
        })?;
        if strtab.sh_type != SHT_STRTAB {
            return Err(PccElfError::new(
                "E_PCC_STRTAB_MISSING",
                format!(
                    "{table_label} linked string table `{}` has sh_type {} (expected SHT_STRTAB={SHT_STRTAB})",
                    strtab.name, strtab.sh_type
                ),
            ));
        }
        let span = StrtabPhysicalSpan::for_section(strtab);
        let data = strtab.data;
        let entry = match self.by_physical_span.entry(span) {
            Entry::Occupied(occ) => occ.into_mut(),
            Entry::Vacant(vac) => {
                let next_bytes = self
                    .cumulative_indexed_bytes
                    .checked_add(span.byte_len)
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED",
                            format!(
                                "cumulative indexed SHT_STRTAB bytes overflowed while indexing `{}` ({} bytes, budget={} bytes)",
                                strtab.name, span.byte_len, self.max_indexed_bytes
                            ),
                        )
                    })?;
                if next_bytes > self.max_indexed_bytes {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED",
                        format!(
                            "cumulative indexed SHT_STRTAB bytes ({next_bytes}) exceeds ELF file size budget ({}) while indexing `{}` [0x{:x}, +0x{:x})",
                            self.max_indexed_bytes, strtab.name, span.file_offset, span.byte_len
                        ),
                    ));
                }
                self.cumulative_indexed_bytes = next_bytes;
                #[cfg(test)]
                {
                    self.build_count += 1;
                }
                vac.insert(IndexedStrtab::new(data))
            }
        };
        Ok(entry)
    }

    /// Optional variant for diagnostic naming (e.g., formatting an IFUNC error message when
    /// scanning auxiliary symbol tables): returns `None` if `sh_link` is not a valid `SHT_STRTAB`
    /// or if indexing it would exceed `max_indexed_bytes`.
    fn get_or_build_optional(
        &mut self,
        elf: &Elf64Parsed<'a>,
        strtab_idx: usize,
    ) -> Option<&IndexedStrtab<'a>> {
        use std::collections::btree_map::Entry;

        let strtab = elf
            .sections
            .get(strtab_idx)
            .filter(|s| s.sh_type == SHT_STRTAB)?;
        let span = StrtabPhysicalSpan::for_section(strtab);
        let data = strtab.data;
        let entry = match self.by_physical_span.entry(span) {
            Entry::Occupied(occ) => occ.into_mut(),
            Entry::Vacant(vac) => {
                let next_bytes = self.cumulative_indexed_bytes.checked_add(span.byte_len)?;
                if next_bytes > self.max_indexed_bytes {
                    return None;
                }
                self.cumulative_indexed_bytes = next_bytes;
                #[cfg(test)]
                {
                    self.build_count += 1;
                }
                vac.insert(IndexedStrtab::new(data))
            }
        };
        Some(entry)
    }

    #[cfg(test)]
    fn build_count(&self) -> usize {
        self.build_count
    }

    #[cfg(test)]
    fn cached_strtab_count(&self) -> usize {
        self.by_physical_span.len()
    }

    #[cfg(test)]
    fn cumulative_indexed_bytes(&self) -> usize {
        self.cumulative_indexed_bytes
    }
}

/// Cumulative logical symbol-row scan budget across all `SHT_SYMTAB` / `SHT_DYNSYM` tables in an
/// ELF64 file (`max_sym_rows = elf_bytes.len() / ELF64_SYM_SIZE`).
///
/// Guarantees that multiple `SHT_SYMTAB` / `SHT_DYNSYM` section headers aliasing or overlapping
/// the same physical symbol bytes cannot amplify total symbol-row scanning beyond physical ELF
/// capacity, failing closed with `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED` and keeping total symbol
/// scanning strictly `O(elf_bytes.len() / ELF64_SYM_SIZE)`.
#[derive(Debug)]
struct SymtabScanBudget {
    cumulative_sym_rows: usize,
    max_sym_rows: usize,
}

impl SymtabScanBudget {
    /// Creates a fresh budget capped at the maximum number of 24-byte `Elf64_Sym` records that can
    /// physically fit in the backing ELF file (`file_len / ELF64_SYM_SIZE`).
    fn new(file_len: usize) -> Self {
        Self {
            cumulative_sym_rows: 0,
            max_sym_rows: file_len / ELF64_SYM_SIZE,
        }
    }

    /// Charges `row_count` symbol rows before scanning a symbol table, failing closed with
    /// `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED` on checked-addition overflow or whenever
    /// `cumulative_sym_rows > max_sym_rows`.
    fn charge(
        &mut self,
        row_count: usize,
        sh_offset: u64,
        byte_len: usize,
        table_label: &str,
    ) -> Result<(), PccElfError> {
        let next_rows = self
            .cumulative_sym_rows
            .checked_add(row_count)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
                    format!(
                        "cumulative scanned symbol rows overflowed while charging `{table_label}` ({row_count} rows, budget={} rows)",
                        self.max_sym_rows
                    ),
                )
            })?;
        if next_rows > self.max_sym_rows {
            return Err(PccElfError::new(
                "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
                format!(
                    "cumulative scanned symbol rows ({next_rows}) exceeds physical ELF capacity ({} rows) while scanning `{table_label}` [0x{sh_offset:x}, +0x{byte_len:x})",
                    self.max_sym_rows
                ),
            ));
        }
        self.cumulative_sym_rows = next_rows;
        Ok(())
    }

    #[cfg(test)]
    fn cumulative_sym_rows(&self) -> usize {
        self.cumulative_sym_rows
    }

    #[cfg(test)]
    fn max_sym_rows(&self) -> usize {
        self.max_sym_rows
    }
}

/// Cumulative relocation-byte scan budget across all `DT_RELA` / `DT_REL` dynamic tables and
/// `SHT_RELA` / `SHT_REL` sections in an ELF64 file (`max_reloc_bytes = file_len.saturating_mul(2)`).
///
/// Every legitimate physical relocation table in a dynamic ELF is scanned at most twice — once via
/// authoritative `PT_DYNAMIC` (`DT_RELA`/`DT_REL`) and once via its matching section header
/// (`SHT_RELA`/`SHT_REL`) — so capping cumulative scanned relocation bytes at `2 * file_len`
/// admits every well-formed ELF while guaranteeing that multiple `SHT_RELA`/`SHT_REL` section
/// headers aliasing or overlapping the same physical bytes cannot amplify total relocation scan
/// work beyond `O(file_len)`, failing closed with `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
#[derive(Debug)]
struct RelocScanBudget {
    cumulative_reloc_bytes: usize,
    max_reloc_bytes: usize,
}

impl RelocScanBudget {
    /// Creates a fresh budget capped at `2 * file_len` scanned relocation bytes (accounting for
    /// one dynamic-table view plus one section-header view of the backing ELF file).
    fn new(file_len: usize) -> Self {
        Self {
            cumulative_reloc_bytes: 0,
            max_reloc_bytes: file_len.saturating_mul(2),
        }
    }

    /// Charges `entry_count * entry_size` bytes before scanning a relocation table, failing closed
    /// with `E_PCC_ELF_RELOC_BUDGET_EXCEEDED` on checked-multiplication overflow, checked-addition
    /// overflow, or whenever `cumulative_reloc_bytes > max_reloc_bytes`.
    fn charge(
        &mut self,
        entry_count: usize,
        entry_size: usize,
        table_label: &str,
    ) -> Result<(), PccElfError> {
        let charge_bytes = entry_count.checked_mul(entry_size).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
                format!(
                    "relocation scan byte charge overflowed while charging `{table_label}` ({entry_count} entries * {entry_size} bytes, budget={} bytes)",
                    self.max_reloc_bytes
                ),
            )
        })?;
        let next_bytes = self
            .cumulative_reloc_bytes
            .checked_add(charge_bytes)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
                    format!(
                        "cumulative scanned relocation bytes overflowed while charging `{table_label}` ({charge_bytes} bytes, budget={} bytes)",
                        self.max_reloc_bytes
                    ),
                )
            })?;
        if next_bytes > self.max_reloc_bytes {
            return Err(PccElfError::new(
                "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
                format!(
                    "cumulative scanned relocation bytes ({next_bytes}) exceeds ELF relocation scan budget ({} bytes) while scanning `{table_label}` ({entry_count} entries * {entry_size} bytes)",
                    self.max_reloc_bytes
                ),
            ));
        }
        self.cumulative_reloc_bytes = next_bytes;
        Ok(())
    }

    #[cfg(test)]
    fn cumulative_reloc_bytes(&self) -> usize {
        self.cumulative_reloc_bytes
    }

    #[cfg(test)]
    fn max_reloc_bytes(&self) -> usize {
        self.max_reloc_bytes
    }
}

/// Validates that the ELF64 header declares `e_version == EV_CURRENT (1)` at bytes `[20..24]`,
/// rejecting any non-current version fail-closed with `E_PCC_ELF_BAD_VERSION` (matching glibc
/// `elf/dl-load.c:open_verify`).
pub(crate) fn validate_elf64_e_version(bytes: &[u8]) -> Result<(), PccElfError> {
    let e_version = read_u32_le(bytes, 20)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_version"))?;
    if e_version != u32::from(EV_CURRENT) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_VERSION",
            format!(
                "unsupported ELF header version e_version={e_version} (expected EV_CURRENT={EV_CURRENT})"
            ),
        ));
    }
    Ok(())
}

/// Unconditionally rejects `e_phnum == PN_XNUM (0xffff)` for `ET_DYN`/`ET_EXEC` loader-view
/// ELFs BEFORE consulting section 0 (`E_PCC_ELF_PN_XNUM_FORBIDDEN`), matching glibc 2.42
/// `elf/dl-load.c:1068-1107` which reads `header->e_phnum` directly.
pub(crate) fn reject_pn_xnum_for_loader_view(e_phnum: u16) -> Result<(), PccElfError> {
    if e_phnum == PN_XNUM {
        return Err(PccElfError::new(
            "E_PCC_ELF_PN_XNUM_FORBIDDEN",
            format!(
                "extended program header count e_phnum == PN_XNUM (0x{PN_XNUM:04x}) is forbidden in ET_DYN/ET_EXEC loader-view mode (glibc reads header->e_phnum directly without consulting section 0)"
            ),
        ));
    }
    Ok(())
}

pub fn read_scalar_semantics_snapshot(
    proof_dir: &Path,
) -> Result<(BTreeMap<String, Vec<u8>>, String), PccElfError> {
    let ssa_lean_path = proof_dir.join("NobleSsaSem.lean");
    let x86_lean_path = proof_dir.join("X86_64Sem.lean");
    let ssa_src = fs::read(&ssa_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", ssa_lean_path.display()),
        )
    })?;
    let x86_src = fs::read(&x86_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", x86_lean_path.display()),
        )
    })?;
    let mut buf = Vec::with_capacity(ssa_src.len() + x86_src.len() + 1);
    buf.extend_from_slice(&ssa_src);
    buf.push(0);
    buf.extend_from_slice(&x86_src);
    let digest = blake3_domain(PCC_SEMANTICS_DOMAIN, &buf);
    let mut sources = BTreeMap::new();
    sources.insert("NobleSsaSem".to_string(), ssa_src);
    sources.insert("X86_64Sem".to_string(), x86_src);
    Ok((sources, digest))
}

pub fn compute_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    read_scalar_semantics_snapshot(proof_dir).map(|(_, h)| h)
}

pub fn compute_proof_cache_key(
    source_blake3: &str,
    text_blake3: &str,
    semantics_blake3: &str,
    lean_version: &str,
) -> String {
    let mut buf = Vec::with_capacity(
        source_blake3.len() + text_blake3.len() + semantics_blake3.len() + lean_version.len() + 3,
    );
    buf.extend_from_slice(source_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_version.as_bytes());
    blake3_domain(PCC_CACHE_KEY_DOMAIN, &buf)
}

fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "file too small for ELF64 header ({} < {ELF64_EHDR_SIZE} bytes)",
                bytes.len()
            ),
        ));
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "missing ELF magic bytes (\\x7fELF)",
        ));
    }
    if bytes[4] != ELFCLASS64 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]),
        ));
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "unsupported ELF endianness {} (expected ELFDATA2LSB=1)",
                bytes[5]
            ),
        ));
    }
    if bytes[6] != EV_CURRENT {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_VERSION",
            format!(
                "unsupported ELF ident version EI_VERSION={} (expected EV_CURRENT={EV_CURRENT})",
                bytes[6]
            ),
        ));
    }

    let e_type = read_u16_le(bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_type"))?;
    let e_machine = read_u16_le(bytes, 18)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_machine"))?;
    // P2-4 (R35): Require `e_version == EV_CURRENT (1)` (matching glibc `elf/dl-load.c:open_verify`).
    validate_elf64_e_version(bytes)?;
    let phoff_u64 = read_u64_le(bytes, 32)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_phoff"))?;
    let shoff_u64 = read_u64_le(bytes, 40)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shoff"))?;
    let phentsize = read_u16_le(bytes, 54)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_phentsize"))?
        as usize;
    let phnum_raw = read_u16_le(bytes, 56)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_phnum"))?;
    // P0 (R31): For ET_DYN / ET_EXEC loader-view ELFs, unconditionally reject `e_phnum == PN_XNUM`
    // BEFORE consulting section header 0 (`E_PCC_ELF_PN_XNUM_FORBIDDEN`), matching glibc 2.42
    // `elf/dl-load.c:1068-1107` which reads `header->e_phnum` directly, and cross-validate the
    // ELF64 header + PHDR table bounds directly with the Verus-verified `noble_pcc_core` parser.
    if matches!(e_type, ET_DYN | ET_EXEC) {
        reject_pn_xnum_for_loader_view(phnum_raw)?;
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_elf64_header(bytes).map_err(|err| match err {
                ElfCoreError::BadVersion => PccElfError::new(
                    "E_PCC_ELF_BAD_VERSION",
                    "unsupported ELF header version (expected EV_CURRENT=1)",
                ),
                ElfCoreError::BadMachine => PccElfError::new(
                    "E_PCC_UNSUPPORTED_ARCH",
                    format!("unsupported ELF machine {e_machine} (expected EM_X86_64={EM_X86_64})"),
                ),
                ElfCoreError::ExtendedPhnum => PccElfError::new(
                    "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                    "extended program header count e_phnum == PN_XNUM is forbidden in loader-view mode",
                ),
                ElfCoreError::BadPhentsize => PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("invalid e_phentsize {phentsize} (expected {ELF64_PHDR_MIN_SIZE})"),
                ),
                ElfCoreError::PhdrTableOutOfBounds => PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!(
                        "program header table out of bounds for file size {}",
                        bytes.len()
                    ),
                ),
                other => PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("ELF64 header validation failed: {other:?}"),
                ),
            })?;
        }
    }
    let shentsize = read_u16_le(bytes, 58)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shentsize"))?
        as usize;
    let shnum_raw = read_u16_le(bytes, 60)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shstrndx"))?;

    if shoff_u64 == 0 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "ELF64 has no section header table (e_shoff == 0)",
        ));
    }
    if shentsize < ELF64_SHDR_MIN_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("invalid e_shentsize {shentsize} (expected >= {ELF64_SHDR_MIN_SIZE})"),
        ));
    }
    let shoff = usize::try_from(shoff_u64)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_shoff overflows usize"))?;

    let shnum: usize = if shnum_raw == 0 {
        let sh0_size = read_u64_le(bytes, shoff.saturating_add(32)).ok_or_else(|| {
            PccElfError::new("E_PCC_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        usize::try_from(sh0_size)
            .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "extended shnum overflows usize"))?
    } else {
        usize::from(shnum_raw)
    };
    if shnum == 0 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "ELF64 section header table has zero entries",
        ));
    }

    let shstrndx: usize = if shstrndx_raw == SHN_XINDEX {
        let sh0_link = read_u32_le(bytes, shoff.saturating_add(40)).ok_or_else(|| {
            PccElfError::new("E_PCC_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        sh0_link as usize
    } else {
        usize::from(shstrndx_raw)
    };

    let table_bytes = shnum
        .checked_mul(shentsize)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table size overflow"))?;
    let table_end = shoff
        .checked_add(table_bytes)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table end overflow"))?;
    if table_end > bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "section header table exceeds file bounds ({table_end} > {})",
                bytes.len()
            ),
        ));
    }
    if shstrndx >= shnum {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("e_shstrndx ({shstrndx}) out of bounds for shnum ({shnum})"),
        ));
    }

    // Parse ELF64 Program Headers (e_phoff, e_phentsize, e_phnum)
    let phnum: usize = if phnum_raw == PN_XNUM {
        let sh0_info = read_u32_le(bytes, shoff.saturating_add(44)).ok_or_else(|| {
            PccElfError::new("E_PCC_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        sh0_info as usize
    } else {
        usize::from(phnum_raw)
    };

    let (phdrs, phdr_table_bytes) = if phnum == 0 {
        (Vec::new(), 0u64)
    } else {
        if phoff_u64 == 0 {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                format!("ELF64 declares {phnum} program headers with e_phoff == 0"),
            ));
        }
        if phentsize != ELF64_PHDR_MIN_SIZE {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                format!("invalid e_phentsize {phentsize} (expected {ELF64_PHDR_MIN_SIZE})"),
            ));
        }
        let phoff = usize::try_from(phoff_u64)
            .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_phoff overflows usize"))?;
        let ph_table_bytes = phnum
            .checked_mul(ELF64_PHDR_MIN_SIZE)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table overflow"))?;
        let ph_table_end = phoff
            .checked_add(ph_table_bytes)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header end overflow"))?;
        if ph_table_end > bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                format!(
                    "program header table exceeds file bounds ({ph_table_end} > {})",
                    bytes.len()
                ),
            ));
        }
        let mut phdrs = Vec::with_capacity(phnum);
        for i in 0..phnum {
            let base = phoff + i * ELF64_PHDR_MIN_SIZE;
            let p_type = read_u32_le(bytes, base)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_type"))?;
            let p_flags = read_u32_le(bytes, base + 4)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_flags"))?;
            let p_offset = read_u64_le(bytes, base + 8)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_offset"))?;
            let p_vaddr = read_u64_le(bytes, base + 16)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_vaddr"))?;
            let p_paddr = read_u64_le(bytes, base + 24)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_paddr"))?;
            let p_filesz = read_u64_le(bytes, base + 32)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_filesz"))?;
            let p_memsz = read_u64_le(bytes, base + 40)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_memsz"))?;
            let p_align = read_u64_le(bytes, base + 48)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_align"))?;

            if matches!(p_type, PT_LOAD | PT_DYNAMIC) && p_filesz > 0 {
                let off_u = usize::try_from(p_offset).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "program header p_offset overflows usize")
                })?;
                let sz_u = usize::try_from(p_filesz).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "program header p_filesz overflows usize")
                })?;
                let end = off_u.checked_add(sz_u).ok_or_else(|| {
                    PccElfError::new("E_PCC_NOT_ELF64", "program header file range overflow")
                })?;
                if end > bytes.len() {
                    return Err(PccElfError::new(
                        "E_PCC_NOT_ELF64",
                        format!(
                            "program header {i} (type={p_type}) exceeds file bounds ({end} > {})",
                            bytes.len()
                        ),
                    ));
                }
            }

            phdrs.push(Elf64Phdr {
                p_type,
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
                p_align,
            });
        }
        (phdrs, ph_table_bytes as u64)
    };

    let shstr_hdr_off = shoff + shstrndx * shentsize;
    let shstr_file_off = read_u64_le(bytes, shstr_hdr_off + 24)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "invalid .shstrtab offset"))?;
    let shstr_size = read_u64_le(bytes, shstr_hdr_off + 32)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "invalid .shstrtab size"))?;
    let shstr_end = shstr_file_off
        .checked_add(shstr_size)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab bounds overflow"))?;
    let shstrtab = bytes
        .get(shstr_file_off..shstr_end)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab exceeds file bounds"))?;
    let shstrtab_indexed = IndexedStrtab::new(shstrtab);

    let mut sections = Vec::with_capacity(shnum);
    let mut symtab_shndx_by_symtab: BTreeMap<usize, usize> = BTreeMap::new();
    for index in 0..shnum {
        let base = shoff + index * shentsize;
        let sh_name = read_u32_le(bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_name"))?;
        let sh_type = read_u32_le(bytes, base + 4)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_type"))?;
        let sh_flags = read_u64_le(bytes, base + 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_flags"))?;
        let sh_addr = read_u64_le(bytes, base + 16)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_addr"))?;
        let sh_offset = read_u64_le(bytes, base + 24)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_offset"))?;
        let sh_size = read_u64_le(bytes, base + 32)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_size"))?;
        let sh_link = read_u32_le(bytes, base + 40)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_link"))?;
        let sh_info = read_u32_le(bytes, base + 44)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_info"))?;
        let sh_addralign = read_u64_le(bytes, base + 48)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_addralign"))?;
        let sh_entsize = read_u64_le(bytes, base + 56)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_entsize"))?;

        let name = shstrtab_indexed.get_cstr_opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            let off_usize = usize::try_from(sh_offset).map_err(|_| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("section `{name}` sh_offset overflows usize"),
                )
            })?;
            let size_usize = usize::try_from(sh_size).map_err(|_| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("section `{name}` sh_size overflows usize"),
                )
            })?;
            let end = off_usize.checked_add(size_usize).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("section `{name}` bounds overflow"),
                )
            })?;
            bytes.get(off_usize..end).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!(
                        "section `{name}` exceeds file bounds ({end} > {})",
                        bytes.len()
                    ),
                )
            })?
        };

        if sh_type == SHT_SYMTAB_SHNDX {
            if let Some(prev_idx) = symtab_shndx_by_symtab.insert(sh_link as usize, index) {
                return Err(PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    format!(
                        "duplicate SHT_SYMTAB_SHNDX sections ({prev_idx} and {index}) linked to symbol table section {sh_link}"
                    ),
                ));
            }
        }

        sections.push(Elf64ShdrFull {
            index,
            name,
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign,
            sh_entsize,
            data,
        });
    }

    Ok(Elf64Parsed {
        file_len: bytes.len(),
        e_type,
        e_machine,
        e_phoff: phoff_u64,
        phdr_table_bytes,
        e_shentsize: shentsize,
        e_shstrndx: shstrndx,
        phdrs,
        sections,
        symtab_shndx_by_symtab,
    })
}

fn set_unique_dyn_tag(
    slot: &mut Option<u64>,
    d_val: u64,
    tag_name: &str,
) -> Result<(), PccElfError> {
    if let Some(prev) = *slot {
        return Err(PccElfError::new(
            "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG",
            format!(
                "ELF dynamic table contains duplicate {tag_name} entries (previous=0x{prev:x}, duplicate=0x{d_val:x})"
            ),
        ));
    }
    *slot = Some(d_val);
    Ok(())
}

fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<DynamicInfo, PccElfError> {
    if dyn_bytes.len() < ELF64_DYN_SIZE || !dyn_bytes.len().is_multiple_of(ELF64_DYN_SIZE) {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "invalid PT_DYNAMIC/.dynamic size {} (not a multiple of {ELF64_DYN_SIZE})",
                dyn_bytes.len()
            ),
        ));
    }
    let mut info = DynamicInfo::default();
    let count = dyn_bytes.len() / ELF64_DYN_SIZE;
    let mut saw_dt_null = false;
    for i in 0..count {
        let base = i * ELF64_DYN_SIZE;
        let d_tag = read_i64_le(dyn_bytes, base).ok_or_else(|| {
            PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "truncated Elf64_Dyn.d_tag")
        })?;
        let d_val = read_u64_le(dyn_bytes, base + 8).ok_or_else(|| {
            PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "truncated Elf64_Dyn.d_val")
        })?;
        if d_tag == DT_NULL {
            saw_dt_null = true;
            break;
        }
        match d_tag {
            DT_NEEDED => {
                return Err(PccElfError::new(
                    "E_PCC_DT_NEEDED_FORBIDDEN",
                    format!(
                        "ELF dynamic table contains forbidden DT_NEEDED dependency (d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_FILTER | DT_AUXILIARY | DT_AUDIT | DT_DEPAUDIT => {
                let tag_name = match d_tag {
                    DT_FILTER => "DT_FILTER",
                    DT_AUXILIARY => "DT_AUXILIARY",
                    DT_AUDIT => "DT_AUDIT",
                    DT_DEPAUDIT => "DT_DEPAUDIT",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
                    format!(
                        "ELF dynamic table contains forbidden loader-recognized dependency/audit tag {tag_name} (0x{d_tag:x}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_TEXTREL => {
                return Err(PccElfError::new(
                    "E_PCC_TEXTREL_FORBIDDEN",
                    "ELF dynamic table contains forbidden DT_TEXTREL entry",
                ));
            }
            DT_FLAGS if (d_val & DF_TEXTREL) != 0 => {
                return Err(PccElfError::new(
                    "E_PCC_TEXTREL_FORBIDDEN",
                    format!(
                        "ELF DT_FLAGS (0x{d_val:x}) sets forbidden DF_TEXTREL bit"
                    ),
                ));
            }
            DT_FLAGS | DT_FLAGS_1 => {
                let tag_name = if d_tag == DT_FLAGS {
                    "DT_FLAGS"
                } else {
                    "DT_FLAGS_1"
                };
                return Err(PccElfError::new(
                    "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
                    format!(
                        "ELF dynamic table contains unsupported flag tag {tag_name} (0x{d_tag:x}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_INIT | DT_INIT_ARRAY | DT_INIT_ARRAYSZ | DT_PREINIT_ARRAY | DT_PREINIT_ARRAYSZ => {
                let tag_name = match d_tag {
                    DT_INIT => "DT_INIT",
                    DT_INIT_ARRAY => "DT_INIT_ARRAY",
                    DT_INIT_ARRAYSZ => "DT_INIT_ARRAYSZ",
                    DT_PREINIT_ARRAY => "DT_PREINIT_ARRAY",
                    DT_PREINIT_ARRAYSZ => "DT_PREINIT_ARRAYSZ",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_INIT_ARRAY",
                    format!(
                        "ELF dynamic table contains forbidden initializer tag {tag_name} ({d_tag}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_FINI | DT_FINI_ARRAY | DT_FINI_ARRAYSZ => {
                let tag_name = match d_tag {
                    DT_FINI => "DT_FINI",
                    DT_FINI_ARRAY => "DT_FINI_ARRAY",
                    DT_FINI_ARRAYSZ => "DT_FINI_ARRAYSZ",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_FINI_ARRAY",
                    format!(
                        "ELF dynamic table contains forbidden finalizer tag {tag_name} ({d_tag}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_RELR | DT_RELRSZ | DT_RELRENT => {
                return Err(PccElfError::new(
                    "E_PCC_RELR_FORBIDDEN",
                    format!(
                        "ELF dynamic table contains forbidden packed RELR dynamic tag {d_tag} (d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_PLTGOT | DT_JMPREL | DT_PLTRELSZ | DT_PLTREL | DT_BIND_NOW => {
                let tag_name = match d_tag {
                    DT_PLTGOT => "DT_PLTGOT",
                    DT_JMPREL => "DT_JMPREL",
                    DT_PLTRELSZ => "DT_PLTRELSZ",
                    DT_PLTREL => "DT_PLTREL",
                    DT_BIND_NOW => "DT_BIND_NOW",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_ELF_FORBIDDEN_PLT_GOT",
                    format!(
                        "ELF dynamic table contains forbidden PLT/GOT setup tag {tag_name} ({d_tag}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_VERSYM | DT_VERDEF | DT_VERDEFNUM | DT_VERNEED | DT_VERNEEDNUM => {
                let tag_name = match d_tag {
                    DT_VERSYM => "DT_VERSYM",
                    DT_VERDEF => "DT_VERDEF",
                    DT_VERDEFNUM => "DT_VERDEFNUM",
                    DT_VERNEED => "DT_VERNEED",
                    DT_VERNEEDNUM => "DT_VERNEEDNUM",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                    format!(
                        "ELF dynamic table contains forbidden GNU symbol versioning tag {tag_name} (0x{d_tag:x}, d_val=0x{d_val:x})"
                    ),
                ));
            }
            DT_HASH => {
                if let Some(prev) = info.dt_hash {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_DYNSYM_HASH",
                        format!(
                            "ELF dynamic table contains duplicate DT_HASH entries (previous=0x{prev:x}, duplicate=0x{d_val:x})"
                        ),
                    ));
                }
                info.dt_hash = Some(d_val);
            }
            DT_GNU_HASH => {
                if let Some(prev) = info.dt_gnu_hash {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_DYNSYM_HASH",
                        format!(
                            "ELF dynamic table contains duplicate DT_GNU_HASH entries (previous=0x{prev:x}, duplicate=0x{d_val:x})"
                        ),
                    ));
                }
                info.dt_gnu_hash = Some(d_val);
            }
            DT_SYMTAB => set_unique_dyn_tag(&mut info.dt_symtab, d_val, "DT_SYMTAB")?,
            DT_STRTAB => set_unique_dyn_tag(&mut info.dt_strtab, d_val, "DT_STRTAB")?,
            DT_STRSZ => set_unique_dyn_tag(&mut info.dt_strsz, d_val, "DT_STRSZ")?,
            DT_SYMENT => {
                if d_val != ELF64_SYM_SIZE as u64 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_SYM_STRIDE",
                        format!(
                            "ELF dynamic table sets noncanonical DT_SYMENT={d_val} (expected exact ABI size {ELF64_SYM_SIZE})"
                        ),
                    ));
                }
                set_unique_dyn_tag(&mut info.dt_syment, d_val, "DT_SYMENT")?;
            }
            DT_RELA => set_unique_dyn_tag(&mut info.dt_rela, d_val, "DT_RELA")?,
            DT_RELASZ => set_unique_dyn_tag(&mut info.dt_relasz, d_val, "DT_RELASZ")?,
            DT_RELAENT => {
                if d_val != ELF64_RELA_SIZE as u64 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELOC_STRIDE",
                        format!(
                            "ELF dynamic table sets noncanonical DT_RELAENT={d_val} (expected exact ABI size {ELF64_RELA_SIZE})"
                        ),
                    ));
                }
                set_unique_dyn_tag(&mut info.dt_relaent, d_val, "DT_RELAENT")?;
            }
            DT_REL => set_unique_dyn_tag(&mut info.dt_rel, d_val, "DT_REL")?,
            DT_RELSZ => set_unique_dyn_tag(&mut info.dt_relsz, d_val, "DT_RELSZ")?,
            DT_RELENT => {
                if d_val != ELF64_REL_SIZE as u64 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELOC_STRIDE",
                        format!(
                            "ELF dynamic table sets noncanonical DT_RELENT={d_val} (expected exact ABI size {ELF64_REL_SIZE})"
                        ),
                    ));
                }
                set_unique_dyn_tag(&mut info.dt_relent, d_val, "DT_RELENT")?;
            }
            DT_RELACOUNT => {
                if let Some(prev) = info.dt_relacount {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELACOUNT",
                        format!(
                            "ELF dynamic table contains duplicate DT_RELACOUNT entries (previous={prev}, duplicate={d_val})"
                        ),
                    ));
                }
                info.dt_relacount = Some(d_val);
            }
            DT_RELCOUNT => {
                if let Some(prev) = info.dt_relcount {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELCOUNT",
                        format!(
                            "ELF dynamic table contains duplicate DT_RELCOUNT entries (previous={prev}, duplicate={d_val})"
                        ),
                    ));
                }
                info.dt_relcount = Some(d_val);
            }
            other => {
                return Err(PccElfError::new(
                    "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
                    format!(
                        "ELF dynamic table contains unsupported/non-allowlisted dynamic tag 0x{other:x} ({other}, d_val=0x{d_val:x})"
                    ),
                ));
            }
        }
    }
    if !saw_dt_null {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNAMIC_UNTERMINATED",
            format!(
                "ELF dynamic table ({} bytes, {count} entries) exhausted without explicit DT_NULL (0) terminator",
                dyn_bytes.len()
            ),
        ));
    }
    if info.dt_symtab.is_some() && info.dt_syment.is_none() {
        return Err(PccElfError::new(
            "E_PCC_ELF_MISSING_DT_SYMENT",
            format!(
                "ELF dynamic table specifies DT_SYMTAB without required DT_SYMENT (expected {ELF64_SYM_SIZE})"
            ),
        ));
    }
    if info.dt_symtab.is_some() && info.dt_hash.is_none() && info.dt_gnu_hash.is_none() {
        return Err(PccElfError::new(
            "E_PCC_ELF_MISSING_DYNSYM_HASH",
            "ELF dynamic table specifies DT_SYMTAB without required DT_HASH or DT_GNU_HASH symbol-count table",
        ));
    }
    if info.dt_symtab.is_some() && info.dt_strtab.is_none() {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF dynamic table specifies DT_SYMTAB without required DT_STRTAB",
        ));
    }
    if info.dt_symtab.is_some() && info.dt_strsz.is_none_or(|sz| sz == 0) {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
            "ELF dynamic table specifies DT_SYMTAB without required positive DT_STRSZ",
        ));
    }
    validate_dynamic_reloc_groups_and_counts(&info)?;
    Ok(info)
}

fn validate_dynamic_reloc_groups_and_counts(info: &DynamicInfo) -> Result<(), PccElfError> {
    if let Some(cnt) = info.dt_relacount {
        let relasz = match (info.dt_rela, info.dt_relasz) {
            (Some(_), Some(sz)) => sz,
            _ => {
                return Err(PccElfError::new(
                    "E_PCC_ELF_BAD_RELACOUNT",
                    format!(
                        "ELF dynamic table sets DT_RELACOUNT={cnt} without required DT_RELA and DT_RELASZ"
                    ),
                ));
            }
        };
        let prefix_bytes = cnt.checked_mul(ELF64_RELA_SIZE as u64).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_BAD_RELACOUNT",
                format!(
                    "ELF dynamic table DT_RELACOUNT={cnt} * {ELF64_RELA_SIZE} overflows u64"
                ),
            )
        })?;
        if prefix_bytes > relasz {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_RELACOUNT",
                format!(
                    "ELF dynamic table DT_RELACOUNT={cnt} ({prefix_bytes} bytes) exceeds DT_RELASZ ({relasz} bytes)"
                ),
            ));
        }
    }
    if let Some(cnt) = info.dt_relcount {
        let relsz = match (info.dt_rel, info.dt_relsz) {
            (Some(_), Some(sz)) => sz,
            _ => {
                return Err(PccElfError::new(
                    "E_PCC_ELF_BAD_RELCOUNT",
                    format!(
                        "ELF dynamic table sets DT_RELCOUNT={cnt} without required DT_REL and DT_RELSZ"
                    ),
                ));
            }
        };
        let prefix_bytes = cnt.checked_mul(ELF64_REL_SIZE as u64).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_BAD_RELCOUNT",
                format!(
                    "ELF dynamic table DT_RELCOUNT={cnt} * {ELF64_REL_SIZE} overflows u64"
                ),
            )
        })?;
        if prefix_bytes > relsz {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_RELCOUNT",
                format!(
                    "ELF dynamic table DT_RELCOUNT={cnt} ({prefix_bytes} bytes) exceeds DT_RELSZ ({relsz} bytes)"
                ),
            ));
        }
    }

    // Reject partial DT_RELA / DT_REL relocation-tag groups before scanning
    // (`E_PCC_ELF_INCOMPLETE_RELOC_GROUP`), and verify exact ABI entry stride even when size == 0.
    let has_any_rela_tag = info.dt_rela.is_some()
        || info.dt_relasz.is_some()
        || info.dt_relaent.is_some()
        || info.dt_relacount.is_some();
    if has_any_rela_tag {
        let Some(ent) = (match (info.dt_rela, info.dt_relasz, info.dt_relaent) {
            (Some(_), Some(_), Some(ent)) => Some(ent),
            _ => None,
        }) else {
            return Err(PccElfError::new(
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                format!(
                    "ELF dynamic table has incomplete DT_RELA relocation-tag group (DT_RELA={}, DT_RELASZ={}, DT_RELAENT={}, DT_RELACOUNT={}; all three of DT_RELA/DT_RELASZ/DT_RELAENT are required)",
                    info.dt_rela.is_some(),
                    info.dt_relasz.is_some(),
                    info.dt_relaent.is_some(),
                    info.dt_relacount.is_some(),
                ),
            ));
        };
        if ent != ELF64_RELA_SIZE as u64 {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_RELOC_STRIDE",
                format!(
                    "ELF dynamic table sets noncanonical DT_RELAENT={ent} (expected exact ABI size {ELF64_RELA_SIZE})"
                ),
            ));
        }
    }

    let has_any_rel_tag = info.dt_rel.is_some()
        || info.dt_relsz.is_some()
        || info.dt_relent.is_some()
        || info.dt_relcount.is_some();
    if has_any_rel_tag {
        let Some(ent) = (match (info.dt_rel, info.dt_relsz, info.dt_relent) {
            (Some(_), Some(_), Some(ent)) => Some(ent),
            _ => None,
        }) else {
            return Err(PccElfError::new(
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                format!(
                    "ELF dynamic table has incomplete DT_REL relocation-tag group (DT_REL={}, DT_RELSZ={}, DT_RELENT={}, DT_RELCOUNT={}; all three of DT_REL/DT_RELSZ/DT_RELENT are required)",
                    info.dt_rel.is_some(),
                    info.dt_relsz.is_some(),
                    info.dt_relent.is_some(),
                    info.dt_relcount.is_some(),
                ),
            ));
        };
        if ent != ELF64_REL_SIZE as u64 {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_RELOC_STRIDE",
                format!(
                    "ELF dynamic table sets noncanonical DT_RELENT={ent} (expected exact ABI size {ELF64_REL_SIZE})"
                ),
            ));
        }
    }

    Ok(())
}

fn validate_symtab_stride(
    symtab: &Elf64ShdrFull<'_>,
    table_label: &str,
) -> Result<usize, PccElfError> {
    let entsize = usize::try_from(symtab.sh_entsize).map_err(|_| {
        PccElfError::new(
            "E_PCC_ELF_BAD_SYM_STRIDE",
            format!(
                "{table_label} sh_entsize ({}) overflows usize (required exact ABI stride={ELF64_SYM_SIZE})",
                symtab.sh_entsize
            ),
        )
    })?;
    if entsize != ELF64_SYM_SIZE || !symtab.data.len().is_multiple_of(ELF64_SYM_SIZE) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_SYM_STRIDE",
            format!(
                "invalid {table_label} geometry (size={}, sh_entsize={}, required exact ABI stride={ELF64_SYM_SIZE})",
                symtab.data.len(),
                symtab.sh_entsize
            ),
        ));
    }
    Ok(ELF64_SYM_SIZE)
}

enum SymbolTableStrtab<'b, 'a> {
    /// Pre-indexed loader-mapped authoritative `DT_STRTAB`/`DT_STRSZ` table for `.dynsym`.
    /// Every symbol `0..sym_count` MUST have a valid NUL-terminated UTF-8 name within this table
    /// (`E_PCC_ELF_INVALID_DYNSTR_NAME`), validated in O(1) per symbol after an O(dynstr_len) prepass.
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    /// Per-section cached `SHT_STRTAB` lookup for offline `.symtab` inspection (each distinct
    /// `SHT_STRTAB` section is indexed at most ONCE across all symbol tables).
    CachedSectionStrtab(&'b mut StrtabIndexCache<'a>),
}

#[derive(Clone, Copy, Debug)]
enum ResolvedTableStrtab<'b, 'a> {
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    SectionStrtab(&'b IndexedStrtab<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymbolAddressMode {
    /// Loaded `ET_DYN` / `ET_EXEC` virtual address: `st_value == 0` is forbidden
    /// (`E_PCC_ELF_SYMBOL_ZERO_VADDR`), matching glibc 2.42 `elf/dl-lookup.c:68-90` (`check_match`).
    LoadedVirtualAddress,
    /// Relocatable `ET_REL` section-relative offset: `st_value == 0` is valid.
    RelocatableSectionOffset,
}

/// Shared glibc 2.42 `check_match` candidate predicate (`elf/dl-lookup.c:68-90`) used identically
/// by SysV `DT_HASH`, GNU `DT_GNU_HASH`, AND the final `validate_exported_func_symbol` gate.
///
/// Requires a defined (`st_shndx != SHN_UNDEF`), non-zero-valued (`st_value != 0`),
/// global/weak (`STB_GLOBAL | STB_WEAK`), default/protected-visibility
/// (`STV_DEFAULT | STV_PROTECTED`) symbol.
fn is_glibc_exportable_dynamic_symbol(
    st_info: u8,
    st_other: u8,
    st_shndx_raw: u16,
    st_value: u64,
) -> bool {
    let st_bind = st_info >> 4;
    let st_vis = st_other & 0x03;
    st_shndx_raw != SHN_UNDEF
        && st_value != 0
        && matches!(st_bind, STB_GLOBAL | STB_WEAK)
        && matches!(st_vis, STV_DEFAULT | STV_PROTECTED)
}

fn validate_exported_func_symbol(
    sym: &ResolvedSymbol,
    fn_name: &str,
    table_label: &str,
    addr_mode: SymbolAddressMode,
) -> Result<(), PccElfError> {
    // P1-3: Explicitly delegate to the exact shared glibc base predicate FIRST for loaded
    // dynamic images, then enforce the stricter Noble `STB_GLOBAL + STT_FUNC + STV_DEFAULT`
    // profile so both hash walkers and the final check share the identical base gate.
    if matches!(addr_mode, SymbolAddressMode::LoadedVirtualAddress)
        && !is_glibc_exportable_dynamic_symbol(
            sym.st_info,
            sym.st_other,
            sym.st_shndx_raw,
            sym.st_value,
        )
    {
        if sym.st_value == 0
            && sym.st_bind == STB_GLOBAL
            && sym.st_type == STT_FUNC
            && sym.st_vis == STV_DEFAULT
            && sym.st_shndx_raw != SHN_UNDEF
        {
            return Err(PccElfError::new(
                "E_PCC_ELF_SYMBOL_ZERO_VADDR",
                format!(
                    "symbol `{fn_name}` in {table_label} has forbidden st_value == 0 in loaded ET_DYN/ET_EXEC image (glibc check_match rejects zero-valued non-absolute/non-TLS symbols)"
                ),
            ));
        }
        return Err(PccElfError::new(
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
            format!(
                "symbol `{fn_name}` in {table_label} fails glibc exportable dynamic symbol predicate (st_bind={}, st_type={}, st_vis={}, st_shndx=0x{:x}, st_value=0x{:x})",
                sym.st_bind, sym.st_type, sym.st_vis, sym.st_shndx_raw, sym.st_value
            ),
        ));
    }
    if sym.st_bind != STB_GLOBAL || sym.st_type != STT_FUNC || sym.st_vis != STV_DEFAULT {
        return Err(PccElfError::new(
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
            format!(
                "symbol `{fn_name}` in {table_label} is not a strictly exported default-visibility global function (st_bind={}, st_type={}, st_vis={}; required STB_GLOBAL={STB_GLOBAL}, STT_FUNC={STT_FUNC}, STV_DEFAULT={STV_DEFAULT})",
                sym.st_bind, sym.st_type, sym.st_vis
            ),
        ));
    }
    Ok(())
}

fn find_symbol_in_table<'a>(
    elf: &Elf64Parsed<'a>,
    symtab: &Elf64ShdrFull<'a>,
    fn_name: &str,
    table_label: &str,
    strtab_mode: SymbolTableStrtab<'_, 'a>,
    symtab_budget: &mut SymtabScanBudget,
) -> Result<Option<ResolvedSymbol>, PccElfError> {
    let entsize = validate_symtab_stride(symtab, table_label)?;
    let sym_count = symtab.data.len() / entsize;
    symtab_budget.charge(sym_count, symtab.sh_offset, symtab.data.len(), table_label)?;

    let resolved_strtab = match strtab_mode {
        SymbolTableStrtab::StrictMappedDynstr(validated_dynstr) => {
            ResolvedTableStrtab::StrictMappedDynstr(validated_dynstr)
        }
        SymbolTableStrtab::CachedSectionStrtab(strtab_cache) => {
            let indexed =
                strtab_cache.get_or_build_required(elf, symtab.sh_link as usize, table_label)?;
            ResolvedTableStrtab::SectionStrtab(indexed)
        }
    };

    let shndx_table = elf
        .symtab_shndx_by_symtab
        .get(&symtab.index)
        .and_then(|&idx| elf.sections.get(idx));

    let mut name_hits = 0usize;
    let mut matched: Option<ResolvedSymbol> = None;

    for sym_idx in 0..sym_count {
        let base = sym_idx * entsize;
        let st_name = read_u32_le(symtab.data, base).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_name")
        })? as usize;
        let st_info = *symtab.data.get(base + 4).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_info")
        })?;
        let st_other = *symtab.data.get(base + 5).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_other")
        })?;
        let st_shndx_raw = read_u16_le(symtab.data, base + 6).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_shndx")
        })?;
        let st_value = read_u64_le(symtab.data, base + 8).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_value")
        })?;
        let st_size = read_u64_le(symtab.data, base + 16).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_size")
        })?;

        let st_bind = st_info >> 4;
        let st_type = st_info & 0x0f;
        let st_vis = st_other & 0x03;
        let sym_name = match resolved_strtab {
            ResolvedTableStrtab::StrictMappedDynstr(validated_dynstr) => {
                Some(validated_dynstr.get_cstr(st_name, sym_idx, table_label)?)
            }
            ResolvedTableStrtab::SectionStrtab(section_strtab) => {
                section_strtab.get_cstr_opt(st_name)
            }
        };

        // Whole-table STT_GNU_IFUNC rejection: reject ANY IFUNC symbol in the table regardless
        // of symbol name (preserving `E_PCC_IFUNC_FORBIDDEN` for the target symbol and using
        // `E_PCC_ELF_IFUNC_FORBIDDEN` for any non-target or unnamed symbol).
        if st_type == STT_GNU_IFUNC {
            if sym_name == Some(fn_name) {
                return Err(PccElfError::new(
                    "E_PCC_IFUNC_FORBIDDEN",
                    format!("symbol `{fn_name}` in {table_label} uses forbidden STT_GNU_IFUNC (10)"),
                ));
            }
            return Err(PccElfError::new(
                "E_PCC_ELF_IFUNC_FORBIDDEN",
                format!(
                    "symbol[{sym_idx}] (`{}`) in {table_label} uses forbidden STT_GNU_IFUNC (10)",
                    sym_name.unwrap_or("<unnamed>")
                ),
            ));
        }

        let Some(name) = sym_name else {
            continue;
        };
        if name != fn_name {
            continue;
        }
        name_hits += 1;
        if name_hits > 1 {
            return Err(PccElfError::new(
                "E_PCC_DUPLICATE_SYMBOL",
                format!("duplicate symbol `{fn_name}` in {table_label}"),
            ));
        }

        if st_bind == STB_WEAK {
            return Err(PccElfError::new(
                "E_PCC_WEAK_SYMBOL_FORBIDDEN",
                format!("symbol `{fn_name}` in {table_label} uses forbidden STB_WEAK binding"),
            ));
        }
        if st_shndx_raw == SHN_UNDEF {
            continue;
        }

        let sec_idx = if st_shndx_raw == SHN_XINDEX {
            let ext = shndx_table
                .and_then(|t| sym_idx.checked_mul(4).and_then(|off| read_u32_le(t.data, off)))
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        format!(
                            "symbol `{fn_name}` uses SHN_XINDEX without valid SHT_SYMTAB_SHNDX"
                        ),
                    )
                })?;
            ext as usize
        } else if st_shndx_raw >= SHN_LORESERVE {
            return Err(PccElfError::new(
                "E_PCC_SYMBOL_INVALID_SECTION",
                format!(
                    "symbol `{fn_name}` resides in reserved section index 0x{st_shndx_raw:04x}"
                ),
            ));
        } else {
            usize::from(st_shndx_raw)
        };

        matched = Some(ResolvedSymbol {
            sym_idx,
            sec_idx,
            st_shndx_raw,
            st_info,
            st_other,
            st_value,
            st_size,
            st_bind,
            st_type,
            st_vis,
        });
    }

    Ok(matched)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MappedMetadataLookup<'a> {
    /// Range `[vaddr, vaddr + size)` is wholly contained in a runtime-readable (`PF_R`)
    /// `PT_LOAD` segment's file-backed extent.
    Readable(&'a [u8]),
    /// Range `[vaddr, vaddr + size)` is contained in a `PT_LOAD` segment whose `p_flags`
    /// lacks `PF_R` (non-readable at runtime).
    NotReadable { p_vaddr: u64, p_flags: u32 },
    /// Range is not contained in any `PT_LOAD` segment's file-backed extent (or overflows /
    /// exceeds file bounds).
    NotMapped,
}

fn collect_pt_load_entries(phdrs: &[Elf64Phdr]) -> Vec<PtLoadEntry> {
    phdrs
        .iter()
        .filter(|ph| ph.p_type == PT_LOAD)
        .map(|ph| PtLoadEntry {
            p_flags: ph.p_flags,
            p_offset: ph.p_offset,
            p_vaddr: ph.p_vaddr,
            p_paddr: ph.p_paddr,
            p_filesz: ph.p_filesz,
            p_memsz: ph.p_memsz,
        })
        .collect()
}

fn vaddr_range_to_file_slice<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    vaddr: u64,
    size: u64,
) -> MappedMetadataLookup<'a> {
    let Some(end_vaddr) = vaddr.checked_add(size) else {
        return MappedMetadataLookup::NotMapped;
    };
    if size > 0 {
        let pt_loads = collect_pt_load_entries(phdrs);
        if core_validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64).is_ok() {
            let slice_from_seg = |seg: &PtLoadEntry| -> Option<&'a [u8]> {
                let seg_file_end = seg.p_vaddr.checked_add(seg.p_filesz)?;
                if end_vaddr > seg_file_end {
                    return None;
                }
                let rel = vaddr - seg.p_vaddr;
                let file_off_u64 = seg.p_offset.checked_add(rel)?;
                let file_off = usize::try_from(file_off_u64).ok()?;
                let size_u = usize::try_from(size).ok()?;
                let file_end = file_off.checked_add(size_u)?;
                elf_bytes.get(file_off..file_end)
            };
            return match core_find_containing_pt_load(&pt_loads, vaddr, size, PF_R, 0) {
                Ok(idx) => match slice_from_seg(&pt_loads[idx]) {
                    Some(slice) => MappedMetadataLookup::Readable(slice),
                    None => MappedMetadataLookup::NotMapped,
                },
                Err(ElfCoreError::SegmentFlagsMismatch) => {
                    match core_find_containing_pt_load(&pt_loads, vaddr, size, 0, 0) {
                        Ok(idx) => {
                            let seg = &pt_loads[idx];
                            if slice_from_seg(seg).is_some() {
                                MappedMetadataLookup::NotReadable {
                                    p_vaddr: seg.p_vaddr,
                                    p_flags: seg.p_flags,
                                }
                            } else {
                                MappedMetadataLookup::NotMapped
                            }
                        }
                        Err(_) => MappedMetadataLookup::NotMapped,
                    }
                }
                Err(_) => MappedMetadataLookup::NotMapped,
            };
        }
    }
    for ph in phdrs {
        if ph.p_type != PT_LOAD {
            continue;
        }
        let Some(seg_end) = ph.p_vaddr.checked_add(ph.p_filesz) else {
            return MappedMetadataLookup::NotMapped;
        };
        if vaddr >= ph.p_vaddr && end_vaddr <= seg_end {
            let rel = vaddr - ph.p_vaddr;
            let Some(file_off_u64) = ph.p_offset.checked_add(rel) else {
                return MappedMetadataLookup::NotMapped;
            };
            let Ok(file_off) = usize::try_from(file_off_u64) else {
                return MappedMetadataLookup::NotMapped;
            };
            let Ok(size_u) = usize::try_from(size) else {
                return MappedMetadataLookup::NotMapped;
            };
            let Some(file_end) = file_off.checked_add(size_u) else {
                return MappedMetadataLookup::NotMapped;
            };
            let Some(slice) = elf_bytes.get(file_off..file_end) else {
                return MappedMetadataLookup::NotMapped;
            };
            if (ph.p_flags & PF_R) == 0 {
                return MappedMetadataLookup::NotReadable {
                    p_vaddr: ph.p_vaddr,
                    p_flags: ph.p_flags,
                };
            }
            return MappedMetadataLookup::Readable(slice);
        }
    }
    MappedMetadataLookup::NotMapped
}

fn vaddr_range_to_readable_file_slice<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    vaddr: u64,
    size: u64,
    metadata_label: &str,
    unmapped_err: impl FnOnce() -> PccElfError,
) -> Result<&'a [u8], PccElfError> {
    match vaddr_range_to_file_slice(elf_bytes, phdrs, vaddr, size) {
        MappedMetadataLookup::Readable(slice) => Ok(slice),
        MappedMetadataLookup::NotReadable { p_vaddr, p_flags } => Err(PccElfError::new(
            "E_PCC_ELF_METADATA_NOT_READABLE",
            format!(
                "{metadata_label} range [0x{vaddr:x}, +0x{size:x}) resides in non-readable PT_LOAD segment at 0x{p_vaddr:x} (p_flags=0x{p_flags:x}, missing PF_R)"
            ),
        )),
        MappedMetadataLookup::NotMapped => Err(unmapped_err()),
    }
}

/// Standard System V ELF symbol hash (`_dl_elf_hash`), delegated to Verus-verified `noble-pcc-core`.
fn elf_hash(name: &[u8]) -> u32 {
    core_elf_sysv_hash(name)
}

/// Standard GNU ELF symbol hash (`dl_new_hash` / DJB2), delegated to Verus-verified `noble-pcc-core`.
fn gnu_hash(name: &[u8]) -> u32 {
    core_elf_gnu_hash(name)
}

#[derive(Clone, Copy, Debug)]
struct ValidatedSysvHash<'a> {
    vaddr: u64,
    byte_len: u64,
    nbucket: u32,
    nchain: u32,
    chains_base: usize,
    table: &'a [u8],
}

impl<'a> ValidatedSysvHash<'a> {
    fn lookup_symbol_index(
        &self,
        dynsym: &Elf64ShdrFull<'_>,
        validated_dynstr: &IndexedStrtab<'_>,
        fn_name: &str,
    ) -> Result<Option<usize>, PccElfError> {
        let h = elf_hash(fn_name.as_bytes());
        let bucket = usize::try_from(h % self.nbucket).map_err(|_| {
            PccElfError::new(
                "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                "DT_HASH bucket index overflows usize",
            )
        })?;
        let b_off = 8usize
            .checked_add(bucket.checked_mul(4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_HASH bucket byte offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_HASH bucket byte offset overflow",
                )
            })?;
        let mut cur = read_u32_le(self.table, b_off).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH bucket entry")
        })? as usize;
        let nchain_usize = usize::try_from(self.nchain).map_err(|_| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nchain overflows usize")
        })?;
        let mut steps = 0usize;
        while cur != 0 {
            if steps >= nchain_usize || cur >= nchain_usize {
                return Err(PccElfError::new(
                    "E_PCC_ELF_SYSV_HASH_CYCLE",
                    format!(
                        "DT_HASH lookup for `{fn_name}` exceeded acyclic chain bound (cur={cur}, nchain={nchain_usize})"
                    ),
                ));
            }
            steps += 1;
            let sym_base = cur.checked_mul(ELF64_SYM_SIZE).ok_or_else(|| {
                PccElfError::new("E_PCC_SYMTAB_INVALID", "DT_HASH symbol offset overflow")
            })?;
            let st_name = read_u32_le(dynsym.data, sym_base).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    "truncated Elf64_Sym.st_name during DT_HASH lookup",
                )
            })? as usize;
            let st_info = *dynsym.data.get(sym_base + 4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    "truncated Elf64_Sym.st_info during DT_HASH lookup",
                )
            })?;
            let st_other = *dynsym.data.get(sym_base + 5).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    "truncated Elf64_Sym.st_other during DT_HASH lookup",
                )
            })?;
            let st_shndx_raw = read_u16_le(dynsym.data, sym_base + 6).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    "truncated Elf64_Sym.st_shndx during DT_HASH lookup",
                )
            })?;
            let st_value = read_u64_le(dynsym.data, sym_base + 8).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SYMTAB_INVALID",
                    "truncated Elf64_Sym.st_value during DT_HASH lookup",
                )
            })?;
            let sym_name = validated_dynstr.get_cstr(st_name, cur, ".dynsym")?;
            if is_glibc_exportable_dynamic_symbol(st_info, st_other, st_shndx_raw, st_value)
                && sym_name == fn_name
            {
                return Ok(Some(cur));
            }
            let c_off = self
                .chains_base
                .checked_add(cur.checked_mul(4).ok_or_else(|| {
                    PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
                })?)
                .ok_or_else(|| {
                    PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
                })?;
            cur = read_u32_le(self.table, c_off).ok_or_else(|| {
                PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH chain entry")
            })? as usize;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug)]
struct ValidatedGnuHash<'a> {
    vaddr: u64,
    byte_len: u64,
    nbuckets: u32,
    symoffset: u32,
    bloom_size: u32,
    bloom_shift: u32,
    buckets_rel: usize,
    chains_rel: usize,
    dynsym_count: u64,
    table: &'a [u8],
}

impl<'a> ValidatedGnuHash<'a> {
    fn lookup_symbol_index(
        &self,
        dynsym: &Elf64ShdrFull<'_>,
        validated_dynstr: &IndexedStrtab<'_>,
        fn_name: &str,
    ) -> Result<Option<usize>, PccElfError> {
        let h = gnu_hash(fn_name.as_bytes());
        let bloom_size_usize = usize::try_from(self.bloom_size).map_err(|_| {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "DT_GNU_HASH bloom_size overflows usize",
            )
        })?;
        // Exact glibc 64-bit ELF bloom geometry (`bloom_size` is validated > 0 power-of-two,
        // `bloom_shift` is validated < 32 so `h >> bloom_shift` executes cleanly at `u32` width).
        let bloom_idx = ((h / 64) as usize) & (bloom_size_usize - 1);
        let bloom_off = 16usize
            .checked_add(bloom_idx.checked_mul(8).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_GNU_HASH bloom byte offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_GNU_HASH bloom byte offset overflow",
                )
            })?;
        let bloom_word = read_u64_le(self.table, bloom_off).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_GNU_HASH bloom word")
        })?;
        let h2: u32 = h >> self.bloom_shift;
        let bloom_mask: u64 = (1u64 << (h % 64)) | (1u64 << (h2 % 64));
        if (bloom_word & bloom_mask) != bloom_mask {
            return Ok(None);
        }

        let bucket_idx = usize::try_from(h % self.nbuckets).map_err(|_| {
            PccElfError::new(
                "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                "DT_GNU_HASH bucket index overflows usize",
            )
        })?;
        let b_off = self
            .buckets_rel
            .checked_add(bucket_idx.checked_mul(4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_GNU_HASH bucket byte offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_GNU_HASH bucket byte offset overflow",
                )
            })?;
        let mut sym_idx = read_u32_le(self.table, b_off).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "truncated DT_GNU_HASH bucket entry",
            )
        })?;
        if sym_idx == 0 || sym_idx < self.symoffset {
            return Ok(None);
        }

        let target_hash_top = h & !1u32;
        loop {
            let sym_idx_u64 = u64::from(sym_idx);
            if sym_idx_u64 >= self.dynsym_count {
                return Ok(None);
            }
            let chain_idx = usize::try_from(sym_idx - self.symoffset).map_err(|_| {
                PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    "DT_GNU_HASH chain index overflows usize",
                )
            })?;
            let c_off = self
                .chains_rel
                .checked_add(chain_idx.checked_mul(4).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                        "DT_GNU_HASH chain byte offset overflow",
                    )
                })?)
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                        "DT_GNU_HASH chain byte offset overflow",
                    )
                })?;
            let chain_val = read_u32_le(self.table, c_off).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "truncated DT_GNU_HASH chain entry",
                )
            })?;
            if (chain_val & !1u32) == target_hash_top {
                let cur = usize::try_from(sym_idx).map_err(|_| {
                    PccElfError::new("E_PCC_SYMTAB_INVALID", "DT_GNU_HASH sym_idx overflows usize")
                })?;
                let sym_base = cur.checked_mul(ELF64_SYM_SIZE).ok_or_else(|| {
                    PccElfError::new("E_PCC_SYMTAB_INVALID", "DT_GNU_HASH symbol offset overflow")
                })?;
                let st_name = read_u32_le(dynsym.data, sym_base).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        "truncated Elf64_Sym.st_name during DT_GNU_HASH lookup",
                    )
                })? as usize;
                let st_info = *dynsym.data.get(sym_base + 4).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        "truncated Elf64_Sym.st_info during DT_GNU_HASH lookup",
                    )
                })?;
                let st_other = *dynsym.data.get(sym_base + 5).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        "truncated Elf64_Sym.st_other during DT_GNU_HASH lookup",
                    )
                })?;
                let st_shndx_raw = read_u16_le(dynsym.data, sym_base + 6).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        "truncated Elf64_Sym.st_shndx during DT_GNU_HASH lookup",
                    )
                })?;
                let st_value = read_u64_le(dynsym.data, sym_base + 8).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        "truncated Elf64_Sym.st_value during DT_GNU_HASH lookup",
                    )
                })?;
                let sym_name = validated_dynstr.get_cstr(st_name, cur, ".dynsym")?;
                if is_glibc_exportable_dynamic_symbol(st_info, st_other, st_shndx_raw, st_value)
                    && sym_name == fn_name
                {
                    return Ok(Some(cur));
                }
            }
            if (chain_val & 1u32) != 0 {
                break;
            }
            let Some(next_sym) = sym_idx.checked_add(1) else {
                break;
            };
            sym_idx = next_sym;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug)]
struct ValidatedDynsymHashTables<'a> {
    sysv: Option<ValidatedSysvHash<'a>>,
    gnu: Option<ValidatedGnuHash<'a>>,
}

impl<'a> ValidatedDynsymHashTables<'a> {
    fn verify_lookup_agreement(
        &self,
        dynsym: &Elf64ShdrFull<'_>,
        validated_dynstr: &IndexedStrtab<'_>,
        fn_name: &str,
        expected_sym_idx: usize,
    ) -> Result<(), PccElfError> {
        if let Some(sysv) = self.sysv {
            let resolved = sysv.lookup_symbol_index(dynsym, validated_dynstr, fn_name)?;
            if resolved != Some(expected_sym_idx) {
                return Err(PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    format!(
                        "SysV DT_HASH loader-equivalent lookup for `{fn_name}` resolved to {resolved:?} (expected exact .dynsym index {expected_sym_idx})"
                    ),
                ));
            }
        }
        if let Some(gnu) = self.gnu {
            let resolved = gnu.lookup_symbol_index(dynsym, validated_dynstr, fn_name)?;
            if resolved != Some(expected_sym_idx) {
                return Err(PccElfError::new(
                    "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                    format!(
                        "DT_GNU_HASH loader-equivalent lookup for `{fn_name}` resolved to {resolved:?} (expected exact .dynsym index {expected_sym_idx})"
                    ),
                ));
            }
        }
        Ok(())
    }
}

fn validate_dt_hash_extent<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dt_hash_vaddr: u64,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedSysvHash<'a>, PccElfError> {
    let hdr = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_hash_vaddr,
        8,
        "DT_HASH",
        || {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!("DT_HASH header at 0x{dt_hash_vaddr:x} (8 bytes) is not mapped by PT_LOAD"),
            )
        },
    )?;
    let nbucket = read_u32_le(hdr, 0).ok_or_else(|| {
        PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH.nbucket")
    })?;
    let nchain = read_u32_le(hdr, 4).ok_or_else(|| {
        PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH.nchain")
    })?;
    if nbucket == 0 {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_HASH header has invalid nbucket == 0",
        ));
    }
    let total_words = u64::from(nbucket)
        .checked_add(u64::from(nchain))
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!("DT_HASH nbucket ({nbucket}) + nchain ({nchain}) overflows u64"),
            )
        })?;
    let entries_bytes = total_words.checked_mul(4).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_HASH entries byte length overflows u64 (words={total_words})"),
        )
    })?;
    let table_bytes = 8u64.checked_add(entries_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_HASH total byte length overflows u64 (entries_bytes={entries_bytes})"),
        )
    })?;
    let table = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_hash_vaddr,
        table_bytes,
        "DT_HASH",
        || {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!(
                    "DT_HASH table at 0x{dt_hash_vaddr:x} ({table_bytes} bytes, nbucket={nbucket}, nchain={nchain}) exceeds mapped PT_LOAD file extent"
                ),
            )
        },
    )?;

    let nbucket_usize = usize::try_from(nbucket).map_err(|_| {
        PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nbucket overflows usize")
    })?;
    let nchain_usize = usize::try_from(nchain).map_err(|_| {
        PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nchain overflows usize")
    })?;
    for b in 0..nbucket_usize {
        let off = 8usize
            .checked_add(b.checked_mul(4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_HASH bucket offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_HASH bucket offset overflow",
                )
            })?;
        let idx = read_u32_le(table, off).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH bucket entry")
        })?;
        if (nchain == 0 && idx != 0) || (nchain > 0 && idx >= nchain) {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!("DT_HASH bucket[{b}] = {idx} out of bounds for nchain = {nchain}"),
            ));
        }
    }
    let chains_base = 8usize
        .checked_add(nbucket_usize.checked_mul(4).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chains base overflow")
        })?)
        .ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chains base overflow")
        })?;
    for c in 0..nchain_usize {
        let off = chains_base
            .checked_add(c.checked_mul(4).ok_or_else(|| {
                PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
            })?)
            .ok_or_else(|| {
                PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
            })?;
        let idx = read_u32_le(table, off).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH chain entry")
        })?;
        if idx >= nchain {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!("DT_HASH chain[{c}] = {idx} out of bounds for nchain = {nchain}"),
            ));
        }
    }

    // Walk every non-zero bucket chain with a shared `visited` bitmap (`nchain` entries) to
    // reject any cycle or revisited node in O(nbucket + nchain) time (`E_PCC_ELF_SYSV_HASH_CYCLE`).
    let mut visited = vec![false; nchain_usize];
    for b in 0..nbucket_usize {
        let b_off = 8usize
            .checked_add(b.checked_mul(4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_HASH bucket offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_HASH bucket offset overflow",
                )
            })?;
        let mut cur = read_u32_le(table, b_off).ok_or_else(|| {
            PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH bucket entry")
        })? as usize;
        let mut steps = 0usize;
        while cur != 0 {
            if visited[cur] || steps >= nchain_usize {
                return Err(PccElfError::new(
                    "E_PCC_ELF_SYSV_HASH_CYCLE",
                    format!(
                        "DT_HASH bucket[{b}] chain contains cycle or revisited symbol index {cur}"
                    ),
                ));
            }
            visited[cur] = true;
            steps += 1;
            let c_off = chains_base
                .checked_add(cur.checked_mul(4).ok_or_else(|| {
                    PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
                })?)
                .ok_or_else(|| {
                    PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")
                })?;
            cur = read_u32_le(table, c_off).ok_or_else(|| {
                PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH chain entry")
            })? as usize;
        }
    }

    let nchain_u64 = u64::from(nchain);
    if nchain_u64 != dynsym_count {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
            format!(
                "DT_HASH nchain ({nchain_u64}) disagrees with .dynsym entry count ({dynsym_count})"
            ),
        ));
    }
    let nchain_sym_bytes = nchain_u64
        .checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!("DT_HASH nchain ({nchain_u64}) * {ELF64_SYM_SIZE} overflows u64"),
            )
        })?;
    let _ = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_symtab_vaddr,
        nchain_sym_bytes,
        "DT_SYMTAB",
        || {
            PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!(
                    "DT_SYMTAB at 0x{dt_symtab_vaddr:x} ({nchain_sym_bytes} bytes for DT_HASH nchain={nchain_u64}) is not mapped by PT_LOAD"
                ),
            )
        },
    )?;
    Ok(ValidatedSysvHash {
        vaddr: dt_hash_vaddr,
        byte_len: table_bytes,
        nbucket,
        nchain,
        chains_base,
        table,
    })
}

fn validate_dt_gnu_hash_extent<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dt_gnu_hash_vaddr: u64,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedGnuHash<'a>, PccElfError> {
    let hdr = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_gnu_hash_vaddr,
        16,
        "DT_GNU_HASH",
        || {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!(
                    "DT_GNU_HASH header at 0x{dt_gnu_hash_vaddr:x} (16 bytes) is not mapped by PT_LOAD"
                ),
            )
        },
    )?;
    let nbuckets = read_u32_le(hdr, 0).ok_or_else(|| {
        PccElfError::new("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_GNU_HASH.nbuckets")
    })?;
    let symoffset = read_u32_le(hdr, 4).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "truncated DT_GNU_HASH.symoffset",
        )
    })?;
    let bloom_size = read_u32_le(hdr, 8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "truncated DT_GNU_HASH.bloom_size",
        )
    })?;
    let bloom_shift = read_u32_le(hdr, 12).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "truncated DT_GNU_HASH.bloom_shift",
        )
    })?;
    if bloom_size == 0 || !bloom_size.is_power_of_two() {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!(
                "DT_GNU_HASH header has invalid bloom_size={bloom_size} (must be a non-zero power of two)"
            ),
        ));
    }
    if bloom_shift >= 32 {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_GNU_HASH header has invalid bloom_shift {bloom_shift} (must be < 32)"),
        ));
    }
    if nbuckets == 0 {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH header has invalid nbuckets == 0",
        ));
    }

    let bloom_bytes = u64::from(bloom_size).checked_mul(8).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_GNU_HASH bloom_size ({bloom_size}) * 8 overflows u64"),
        )
    })?;
    let buckets_rel = 16u64.checked_add(bloom_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH buckets offset overflows u64",
        )
    })?;
    let buckets_bytes = u64::from(nbuckets).checked_mul(4).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_GNU_HASH nbuckets ({nbuckets}) * 4 overflows u64"),
        )
    })?;
    let chains_rel = buckets_rel.checked_add(buckets_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH chains offset overflows u64",
        )
    })?;

    let prefix_slice = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_gnu_hash_vaddr,
        chains_rel,
        "DT_GNU_HASH",
        || {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!(
                    "DT_GNU_HASH header+bloom+buckets at 0x{dt_gnu_hash_vaddr:x} ({chains_rel} bytes) exceeds mapped PT_LOAD file extent"
                ),
            )
        },
    )?;

    let symoffset_u64 = u64::from(symoffset);
    if symoffset_u64 > dynsym_count {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
            format!(
                "DT_GNU_HASH symoffset ({symoffset_u64}) exceeds .dynsym entry count ({dynsym_count})"
            ),
        ));
    }

    let hashed_sym_count = dynsym_count - symoffset_u64;
    let chains_bytes = hashed_sym_count.checked_mul(4).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            format!("DT_GNU_HASH chains byte length overflows u64 (count={hashed_sym_count})"),
        )
    })?;
    let full_table_bytes = chains_rel.checked_add(chains_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH total byte length overflows u64",
        )
    })?;
    let full_table = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_gnu_hash_vaddr,
        full_table_bytes,
        "DT_GNU_HASH",
        || {
            PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!(
                    "DT_GNU_HASH chains array for .dynsym count {dynsym_count} (symoffset={symoffset_u64}, total {full_table_bytes} bytes) exceeds mapped PT_LOAD file extent"
                ),
            )
        },
    )?;

    let sym_bytes = dynsym_count
        .checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!("dynsym_count ({dynsym_count}) * {ELF64_SYM_SIZE} overflows u64"),
            )
        })?;
    let _ = vaddr_range_to_readable_file_slice(
        elf_bytes,
        phdrs,
        dt_symtab_vaddr,
        sym_bytes,
        "DT_SYMTAB",
        || {
            PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!(
                    "DT_SYMTAB at 0x{dt_symtab_vaddr:x} ({sym_bytes} bytes for .dynsym count={dynsym_count}) is not mapped by PT_LOAD"
                ),
            )
        },
    )?;

    let buckets_rel_usize = usize::try_from(buckets_rel).map_err(|_| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH buckets offset overflows usize",
        )
    })?;
    let chains_rel_usize = usize::try_from(chains_rel).map_err(|_| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH chains offset overflows usize",
        )
    })?;
    let nbuckets_usize = usize::try_from(nbuckets).map_err(|_| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH nbuckets overflows usize",
        )
    })?;
    let hashed_sym_usize = usize::try_from(hashed_sym_count).map_err(|_| {
        PccElfError::new(
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "DT_GNU_HASH hashed symbol count overflows usize",
        )
    })?;

    // Track visited chain slots so overlapping buckets cannot trigger quadratic work.
    let mut visited = vec![false; hashed_sym_usize];

    for b in 0..nbuckets_usize {
        let b_off = buckets_rel_usize
            .checked_add(b.checked_mul(4).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_GNU_HASH bucket offset overflow",
                )
            })?)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    "DT_GNU_HASH bucket offset overflow",
                )
            })?;
        let sym_idx = read_u32_le(prefix_slice, b_off).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "truncated DT_GNU_HASH bucket entry",
            )
        })?;
        if sym_idx == 0 {
            continue;
        }
        if sym_idx < symoffset {
            return Err(PccElfError::new(
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                format!(
                    "DT_GNU_HASH bucket[{b}] = {sym_idx} is below symoffset ({symoffset})"
                ),
            ));
        }
        let sym_idx_u64 = u64::from(sym_idx);
        if sym_idx_u64 >= dynsym_count {
            return Err(PccElfError::new(
                "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                format!(
                    "DT_GNU_HASH bucket[{b}] = {sym_idx_u64} exceeds .dynsym entry count ({dynsym_count})"
                ),
            ));
        }

        let mut chain_idx_u64 = sym_idx_u64 - symoffset_u64;
        loop {
            let cur_sym_u64 = symoffset_u64.checked_add(chain_idx_u64).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                    "DT_GNU_HASH chain symbol index overflow",
                )
            })?;
            if cur_sym_u64 >= dynsym_count {
                return Err(PccElfError::new(
                    "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                    format!(
                        "DT_GNU_HASH bucket[{b}] chain ran past .dynsym entry count ({dynsym_count}) without a stop bit"
                    ),
                ));
            }
            let chain_idx_usize = usize::try_from(chain_idx_u64).map_err(|_| {
                PccElfError::new(
                    "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                    "DT_GNU_HASH chain index overflows usize",
                )
            })?;
            if visited[chain_idx_usize] {
                return Err(PccElfError::new(
                    "E_PCC_ELF_BAD_DYNSYM_HASH",
                    format!(
                        "DT_GNU_HASH bucket[{b}] overlaps previously visited chain index {chain_idx_usize} (sym {cur_sym_u64})"
                    ),
                ));
            }
            visited[chain_idx_usize] = true;

            let c_off = chains_rel_usize
                .checked_add(chain_idx_usize.checked_mul(4).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                        "DT_GNU_HASH chain byte offset overflow",
                    )
                })?)
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                        "DT_GNU_HASH chain byte offset overflow",
                    )
                })?;
            let chain_val = read_u32_le(full_table, c_off).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                    format!(
                        "DT_GNU_HASH chain[{chain_idx_usize}] exceeds mapped PT_LOAD file bounds"
                    ),
                )
            })?;
            if (chain_val & 1) != 0 {
                break;
            }
            chain_idx_u64 = chain_idx_u64.checked_add(1).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
                    "DT_GNU_HASH chain index overflow",
                )
            })?;
        }
    }

    Ok(ValidatedGnuHash {
        vaddr: dt_gnu_hash_vaddr,
        byte_len: full_table_bytes,
        nbuckets,
        symoffset,
        bloom_size,
        bloom_shift,
        buckets_rel: buckets_rel_usize,
        chains_rel: chains_rel_usize,
        dynsym_count,
        table: full_table,
    })
}

fn validate_dynsym_hash_tables<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dyn_info: &DynamicInfo,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedDynsymHashTables<'a>, PccElfError> {
    if dyn_info.dt_hash.is_none() && dyn_info.dt_gnu_hash.is_none() {
        return Err(PccElfError::new(
            "E_PCC_ELF_MISSING_DYNSYM_HASH",
            format!(
                "PT_DYNAMIC specifies DT_SYMTAB (0x{dt_symtab_vaddr:x}) without required DT_HASH or DT_GNU_HASH symbol-count table"
            ),
        ));
    }
    let sysv = if let Some(dt_hash_vaddr) = dyn_info.dt_hash {
        Some(validate_dt_hash_extent(
            elf_bytes,
            phdrs,
            dt_hash_vaddr,
            dt_symtab_vaddr,
            dynsym_count,
        )?)
    } else {
        None
    };
    let gnu = if let Some(dt_gnu_hash_vaddr) = dyn_info.dt_gnu_hash {
        Some(validate_dt_gnu_hash_extent(
            elf_bytes,
            phdrs,
            dt_gnu_hash_vaddr,
            dt_symtab_vaddr,
            dynsym_count,
        )?)
    } else {
        None
    };
    Ok(ValidatedDynsymHashTables { sysv, gnu })
}

/// Maps every allowlisted x86_64 relocation type to its exact System V ABI write width in bytes.
///
/// `R_X86_64_COPY` (5) is deliberately excluded because its write width depends on symbol size
/// and is unnecessary in PCC binaries; all non-allowlisted types return `None` and fail closed
/// with `E_PCC_ELF_UNSUPPORTED_RELOCATION`.
fn reloc_write_width_bytes(r_type: u32) -> Option<u64> {
    match r_type {
        R_X86_64_NONE => Some(0),
        R_X86_64_64
        | R_X86_64_GLOB_DAT
        | R_X86_64_JUMP_SLOT
        | R_X86_64_RELATIVE
        | R_X86_64_PC64 => Some(8),
        R_X86_64_PC32
        | R_X86_64_GOT32
        | R_X86_64_PLT32
        | R_X86_64_GOTPCREL
        | R_X86_64_32
        | R_X86_64_32S
        | R_X86_64_GOTPCRELX
        | R_X86_64_REX_GOTPCRELX => Some(4),
        _ => None,
    }
}

fn reloc_write_interval_overlaps_fn(
    r_offset: u64,
    r_end: u64,
    write_width: u64,
    fn_start: u64,
    fn_end: u64,
) -> bool {
    write_width > 0 && r_offset < fn_end && r_end > fn_start
}

fn classify_x86_64_reloc_type(
    r_type: u32,
    r_offset: u64,
    label: &str,
) -> Result<u64, PccElfError> {
    if r_type == R_X86_64_IRELATIVE {
        return Err(PccElfError::new(
            "E_PCC_ELF_RESOLVER_RELOCATION",
            format!(
                "relocation in `{label}` at r_offset=0x{r_offset:x} uses forbidden resolver-bearing R_X86_64_IRELATIVE ({R_X86_64_IRELATIVE})"
            ),
        ));
    }
    reloc_write_width_bytes(r_type).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_UNSUPPORTED_RELOCATION",
            format!(
                "relocation in `{label}` at r_offset=0x{r_offset:x} uses unsupported/non-allowlisted x86_64 relocation type {r_type}"
            ),
        )
    })
}

fn scan_symbol_table_for_ifunc<'a>(
    elf: &Elf64Parsed<'a>,
    symtab: &Elf64ShdrFull<'a>,
    table_label: &str,
    strtab_cache: &mut StrtabIndexCache<'a>,
    symtab_budget: &mut SymtabScanBudget,
) -> Result<(), PccElfError> {
    let entsize = validate_symtab_stride(symtab, table_label)?;
    let sym_count = symtab.data.len() / entsize;
    symtab_budget.charge(sym_count, symtab.sh_offset, symtab.data.len(), table_label)?;
    for sym_idx in 0..sym_count {
        let base = sym_idx * entsize;
        let st_name = read_u32_le(symtab.data, base).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_name")
        })? as usize;
        let st_info = *symtab.data.get(base + 4).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_info")
        })?;
        let st_type = st_info & 0x0f;
        if st_type == STT_GNU_IFUNC {
            let sym_name = strtab_cache
                .get_or_build_optional(elf, symtab.sh_link as usize)
                .and_then(|s| s.get_cstr_opt(st_name))
                .unwrap_or("<unnamed>");
            return Err(PccElfError::new(
                "E_PCC_ELF_IFUNC_FORBIDDEN",
                format!(
                    "symbol[{sym_idx}] (`{sym_name}`) in {table_label} uses forbidden STT_GNU_IFUNC (10)"
                ),
            ));
        }
    }
    Ok(())
}

fn reloc_type_references_symbol(r_type: u32) -> bool {
    !matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE)
}

fn validate_reloc_referenced_symbol(
    symtab: Option<&Elf64ShdrFull<'_>>,
    r_sym: u32,
    r_type: u32,
    r_offset: u64,
    label: &str,
) -> Result<(), PccElfError> {
    let st = symtab.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_RELOC_SYMBOL",
            format!(
                "symbol-referencing relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, r_sym={r_sym}) has no valid associated symbol table"
            ),
        )
    })?;
    let st_entsize = validate_symtab_stride(st, st.name)?;
    let sym_count = st.data.len() / st_entsize;
    let sym_idx = r_sym as usize;
    if sym_idx >= sym_count {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_RELOC_SYMBOL",
            format!(
                "relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}) references out-of-bounds symbol index {r_sym} (symtab `{}` count={sym_count})",
                st.name
            ),
        ));
    }
    let st_info = *st.data.get(sym_idx * st_entsize + 4).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_BAD_RELOC_SYMBOL",
            format!("truncated Elf64_Sym[{r_sym}] in `{}`", st.name),
        )
    })?;
    let st_type = st_info & 0x0f;
    if st_type == STT_GNU_IFUNC {
        return Err(PccElfError::new(
            "E_PCC_ELF_RESOLVER_RELOCATION",
            format!(
                "relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}) references forbidden STT_GNU_IFUNC symbol index {r_sym} in `{}`",
                st.name
            ),
        ));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VaddrInterval {
    start: u64,
    end: u64,
}

impl VaddrInterval {
    fn new(start: u64, end: u64) -> Option<Self> {
        if start < end {
            Some(Self { start, end })
        } else {
            None
        }
    }

    fn from_len(start: u64, len: u64, label: &str) -> Result<Option<Self>, PccElfError> {
        if len == 0 {
            return Ok(None);
        }
        let end = start.checked_add(len).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!("{label} virtual address range overflow (start=0x{start:x}, len={len})"),
            )
        })?;
        Ok(Some(Self { start, end }))
    }

    fn contains(self, inner: Self) -> bool {
        inner.start >= self.start && inner.end <= self.end
    }

    fn overlaps(self, other: Self) -> bool {
        self.start < other.end && self.end > other.start
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LoaderMetadataRange {
    label: &'static str,
    span: VaddrInterval,
}

fn sort_and_merge_loader_metadata(
    mut ranges: Vec<LoaderMetadataRange>,
) -> Vec<LoaderMetadataRange> {
    if ranges.is_empty() {
        return ranges;
    }
    ranges.sort_unstable_by_key(|r| (r.span.start, r.span.end));
    let mut merged: Vec<LoaderMetadataRange> = Vec::with_capacity(ranges.len());
    for r in ranges {
        if let Some(last) = merged.last_mut() {
            if r.span.start <= last.span.end {
                last.span.end = last.span.end.max(r.span.end);
                continue;
            }
        }
        merged.push(r);
    }
    merged
}

#[derive(Clone, Debug)]
struct DynamicRelocDestPolicy {
    /// Sorted, strictly disjoint, NON-merged writable non-executable (`PF_W && !PF_X`) `PT_LOAD`
    /// segments. Keeping each original `PT_LOAD` segment unmerged guarantees a single relocation
    /// write cannot span the seam between two adjacent `PT_LOAD` segments while preserving
    /// O(log m) `partition_point` lookup.
    writable_nonexec_loads: Vec<VaddrInterval>,
    /// Sorted, non-overlapping, merged loader-consumed metadata ranges.
    protected_metadata: Vec<LoaderMetadataRange>,
}

impl DynamicRelocDestPolicy {
    fn new(
        mut writable_nonexec_loads: Vec<VaddrInterval>,
        protected_metadata: Vec<LoaderMetadataRange>,
    ) -> Self {
        writable_nonexec_loads.sort_unstable_by_key(|iv| (iv.start, iv.end));
        debug_assert!(
            writable_nonexec_loads
                .windows(2)
                .all(|win| win[0].end <= win[1].start),
            "DynamicRelocDestPolicy requires pairwise disjoint writable PT_LOAD intervals"
        );
        Self {
            writable_nonexec_loads,
            protected_metadata: sort_and_merge_loader_metadata(protected_metadata),
        }
    }

    fn check_write_interval(
        &self,
        write_span: VaddrInterval,
        r_type: u32,
        reloc_table_label: &str,
    ) -> Result<(), PccElfError> {
        // O(log m) containment check over sorted, disjoint, non-merged writable PT_LOAD segments.
        let load_idx = self
            .writable_nonexec_loads
            .partition_point(|seg| seg.start <= write_span.start);
        let in_writable_load =
            load_idx > 0 && self.writable_nonexec_loads[load_idx - 1].contains(write_span);
        if !in_writable_load {
            return Err(PccElfError::new(
                "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
                format!(
                    "relocation in `{reloc_table_label}` write interval [0x{:x}, 0x{:x}) (r_type={r_type}) is not wholly contained in a writable non-executable PT_LOAD segment (PF_W && !PF_X)",
                    write_span.start, write_span.end
                ),
            ));
        }
        // O(log m) overlap check over sorted, disjoint merged protected metadata intervals.
        let meta_idx = self
            .protected_metadata
            .partition_point(|meta| meta.span.end <= write_span.start);
        if let Some(meta) = self.protected_metadata.get(meta_idx) {
            if meta.span.overlaps(write_span) {
                return Err(PccElfError::new(
                    "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA",
                    format!(
                        "relocation in `{reloc_table_label}` write interval [0x{:x}, 0x{:x}) (r_type={r_type}) overlaps loader-consumed metadata `{}` [0x{:x}, 0x{:x})",
                        write_span.start,
                        write_span.end,
                        meta.label,
                        meta.span.start,
                        meta.span.end
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Validates that any `PT_LOAD` segment covering the on-disk program-header table
/// `[e_phoff, e_phoff + phdr_table_bytes)` — either directly via `[p_offset, p_offset + p_filesz)`
/// or via glibc's 4 KiB page-rounded file mapping `[p_offset & !0xfff, p_offset + p_filesz)` —
/// has runtime read permission (`PF_R`).
///
/// Matches glibc 2.42 `elf/dl-load.h:81-95` (`c->mapoff <= e_phoff && c->dataend - c->mapstart +
/// c->mapoff >= e_phoff + e_phnum * sizeof(Elf64_Phdr)` -> `p_offset + p_filesz` under 4 KiB
/// congruence), which sets `l->l_phdr` inside that `PT_LOAD` and dereferences it during post-map
/// processing (`elf/dl-load.c:1337-1345`). When NO `PT_LOAD` covers the PHDR table, returns `Ok`
/// to match glibc's file-copy fallback.
fn validate_mapped_phdr_table_readable(
    phdrs: &[Elf64Phdr],
    e_phoff: u64,
    phdr_table_bytes: u64,
) -> Result<(), PccElfError> {
    if phdr_table_bytes == 0 {
        return Ok(());
    }
    let phdr_file_end = e_phoff.checked_add(phdr_table_bytes).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "program header table file end overflow",
        )
    })?;
    for (idx, ph) in phdrs.iter().enumerate() {
        if ph.p_type != PT_LOAD {
            continue;
        }
        let seg_file_end = ph.p_offset.checked_add(ph.p_filesz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!("PT_LOAD segment {idx} p_offset+p_filesz overflow"),
            )
        })?;
        let mapoff = ph.p_offset & !ELF_PAGE_MASK;
        if mapoff <= e_phoff && phdr_file_end <= seg_file_end && (ph.p_flags & PF_R) == 0 {
            return Err(PccElfError::new(
                "E_PCC_ELF_METADATA_NOT_READABLE",
                format!(
                    "program header table [0x{e_phoff:x}, 0x{phdr_file_end:x}) is mapped by non-readable PT_LOAD segment {idx} (p_offset=0x{:x}, mapoff=0x{mapoff:x}, p_filesz=0x{:x}, p_vaddr=0x{:x}, p_flags=0x{:x}, missing PF_R)",
                    ph.p_offset, ph.p_filesz, ph.p_vaddr, ph.p_flags
                ),
            ));
        }
    }
    Ok(())
}

fn push_file_range_mapped_vaddrs(
    phdrs: &[Elf64Phdr],
    file_start: u64,
    file_end: u64,
    label: &'static str,
    out: &mut Vec<LoaderMetadataRange>,
) -> Result<(), PccElfError> {
    if file_start >= file_end {
        return Ok(());
    }
    for ph in phdrs {
        if ph.p_type != PT_LOAD {
            continue;
        }
        let seg_file_end = ph.p_offset.checked_add(ph.p_filesz).ok_or_else(|| {
            PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD p_offset+p_filesz overflow")
        })?;
        let mapoff = ph.p_offset & !ELF_PAGE_MASK;
        let mapstart = ph.p_vaddr & !ELF_PAGE_MASK;
        let ov_start = file_start.max(mapoff);
        let ov_end = file_end.min(seg_file_end);
        if ov_start < ov_end {
            let v_start = mapstart
                .checked_add(ov_start - mapoff)
                .ok_or_else(|| {
                    PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "mapped header vaddr overflow")
                })?;
            let v_end = mapstart
                .checked_add(ov_end - mapoff)
                .ok_or_else(|| {
                    PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "mapped header vaddr overflow")
                })?;
            if let Some(span) = VaddrInterval::new(v_start, v_end) {
                out.push(LoaderMetadataRange { label, span });
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RelativePrefixCheck {
    count: u64,
    error_code: &'static str,
    tag_name: &'static str,
}

#[derive(Clone, Copy, Debug)]
enum RelocTablePolicy<'a> {
    /// Self-contained loader-loaded dynamic image (`ET_DYN` / `ET_EXEC`):
    /// permits ONLY `R_X86_64_NONE` and `R_X86_64_RELATIVE` with `r_sym == 0`
    /// (`E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`), plus strict writable-destination & metadata
    /// disjointness enforcement.
    DynamicSelfContained(&'a DynamicRelocDestPolicy),
    /// Offline relocatable object (`ET_REL`): validates symbol-referencing relocations outside
    /// the certified function range.
    Relocatable,
}

#[derive(Clone, Copy, Debug)]
struct RelocTableScanCtx<'a> {
    symtab: Option<&'a Elf64ShdrFull<'a>>,
    fn_overlap: Option<(u64, u64)>,
    policy: RelocTablePolicy<'a>,
    relative_prefix: Option<RelativePrefixCheck>,
}

fn scan_reloc_table(
    table_bytes: &[u8],
    entsize: usize,
    expected_entsize: usize,
    ctx: RelocTableScanCtx<'_>,
    reloc_budget: &mut RelocScanBudget,
    label: &str,
) -> Result<(), PccElfError> {
    let RelocTableScanCtx {
        symtab,
        fn_overlap,
        policy,
        relative_prefix,
    } = ctx;
    if entsize != expected_entsize || !table_bytes.len().is_multiple_of(expected_entsize) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_RELOC_STRIDE",
            format!(
                "invalid relocation table `{label}` geometry (size={}, entsize={entsize}, required exact ABI stride={expected_entsize})",
                table_bytes.len()
            ),
        ));
    }
    let count = table_bytes.len() / expected_entsize;
    let rel_prefix = match relative_prefix {
        Some(RelativePrefixCheck {
            count: prefix_count,
            error_code,
            tag_name,
        }) if prefix_count > 0 => {
            let prefix_usize = usize::try_from(prefix_count).map_err(|_| {
                PccElfError::new(
                    error_code,
                    format!(
                        "{tag_name} ({prefix_count}) overflows entry count for `{label}` ({count} entries)"
                    ),
                )
            })?;
            if prefix_usize > count {
                return Err(PccElfError::new(
                    error_code,
                    format!(
                        "{tag_name} ({prefix_usize}) exceeds `{label}` entry count ({count})"
                    ),
                ));
            }
            Some((prefix_usize, error_code, tag_name))
        }
        Some(RelativePrefixCheck {
            count: _,
            error_code: _,
            tag_name: _,
        })
        | None => None,
    };
    reloc_budget.charge(count, expected_entsize, label)?;
    if table_bytes.is_empty() {
        return Ok(());
    }
    for i in 0..count {
        let base = i * expected_entsize;
        let r_offset = read_u64_le(table_bytes, base).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!("truncated relocation entry {i} r_offset in `{label}`"),
            )
        })?;
        let r_info = read_u64_le(table_bytes, base + 8).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!("truncated relocation entry {i} r_info in `{label}`"),
            )
        })?;
        let r_type = (r_info & 0xffff_ffff) as u32;
        let r_sym = (r_info >> 32) as u32;
        if let Some((prefix_len, error_code, tag_name)) = rel_prefix {
            if i < prefix_len && r_type != R_X86_64_RELATIVE {
                return Err(PccElfError::new(
                    error_code,
                    format!(
                        "{tag_name} prefix entry {i} (of {prefix_len}) in `{label}` at r_offset=0x{r_offset:x} has r_type={r_type} (expected R_X86_64_RELATIVE={R_X86_64_RELATIVE})"
                    ),
                ));
            }
        }
        let write_width = classify_x86_64_reloc_type(r_type, r_offset, label)?;
        if matches!(policy, RelocTablePolicy::Relocatable) && reloc_type_references_symbol(r_type) {
            validate_reloc_referenced_symbol(symtab, r_sym, r_type, r_offset, label)?;
        }
        let r_end = r_offset.checked_add(write_width).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_RELOC_OVERFLOW",
                format!(
                    "relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, width={write_width}) overflows 64-bit write interval"
                ),
            )
        })?;
        if let Some((fn_start, fn_end)) = fn_overlap {
            if reloc_write_interval_overlaps_fn(r_offset, r_end, write_width, fn_start, fn_end) {
                return Err(PccElfError::new(
                    "E_PCC_RELOC_IN_FUNC",
                    format!(
                        "relocation in `{label}` write interval [0x{r_offset:x}, 0x{r_end:x}) (r_type={r_type}, width={write_width}) overlaps certified function range [0x{fn_start:x}, 0x{fn_end:x})"
                    ),
                ));
            }
        }
        if let RelocTablePolicy::DynamicSelfContained(dest_policy) = policy {
            if !(matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE) && r_sym == 0) {
                return Err(PccElfError::new(
                    "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                    format!(
                        "dynamic relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, r_sym={r_sym}) is forbidden in self-contained certified dynamic carriers (only R_X86_64_NONE and R_X86_64_RELATIVE with r_sym==0 are permitted)"
                    ),
                ));
            }
            if let Some(write_span) = VaddrInterval::new(r_offset, r_end) {
                dest_policy.check_write_interval(write_span, r_type, label)?;
            }
        }
    }
    Ok(())
}

/// Extracts the exact raw `.text` machine bytes for symbol `fn_name` directly from an ELF64
/// shared library / executable / relocatable object using full loader-view validation.
///
/// For `ET_DYN`/`ET_EXEC` ELFs:
/// - Rejects any `W+X` `PT_LOAD` segment (`E_PCC_WX_SEGMENT`)
/// - Rejects `DT_TEXTREL` / `DF_TEXTREL` (`E_PCC_TEXTREL_FORBIDDEN`)
/// - Rejects non-zero `DT_INIT` / `DT_INIT_ARRAYSZ` / `DT_PREINIT_ARRAYSZ` and any non-empty
///   `.init_array` / `.preinit_array` / `.init` section (`E_PCC_UNVERIFIED_INIT_ARRAY`)
/// - Resolves `<fn_name>` via `.dynsym` (`E_PCC_DYNSYM_MISSING`), rejecting duplicates
///   (`E_PCC_DUPLICATE_SYMBOL`), `STT_GNU_IFUNC` (`E_PCC_IFUNC_FORBIDDEN`), and `STB_WEAK`
///   (`E_PCC_WEAK_SYMBOL_FORBIDDEN`)
/// - Maps `[st_value, st_value + st_size)` through the executable `PT_LOAD` (`PF_X`) segment,
///   cross-checks `.symtab` and `.text` section header bytes & file offsets (`E_PCC_LOADER_VIEW_MISMATCH`)
/// - Scans ALL `SHT_RELA`/`SHT_REL` sections and `PT_DYNAMIC` relocation tables rejecting any
///   relocation targeting the certified function range (`E_PCC_RELOC_IN_FUNC`)
pub fn extract_elf_symbol_text(
    elf_bytes: &[u8],
    fn_name: &str,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_with_max_bytes(elf_bytes, fn_name, MAX_PCC_TEXT_BYTES)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ElfSymbolExtractionPolicy {
    /// Accept `ET_DYN`/`ET_EXEC` via loader-view `PT_LOAD`+`PT_DYNAMIC` OR `ET_REL` via `.symtab`.
    AllowRelocatable,
    /// Strict loader-view-only extraction (`ET_DYN`/`ET_EXEC` via `PT_LOAD`+`PT_DYNAMIC` ONLY;
    /// `ET_REL` is rejected fail-closed with `E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW`).
    LoaderViewOnly,
}

/// Zero-trust loader-view ELF64 `.text` extractor with an explicit upper bound `max_text_bytes`
/// (enforcing all W^X, `PT_LOAD`, `PT_DYNAMIC`, `DT_NEEDED`, `PT_TLS`, `PT_GNU_STACK`,
/// `.dynsym == DT_SYMTAB`, `.symtab`/`.text` cross-check, and relocation-overlap invariants).
pub fn extract_elf_symbol_text_with_max_bytes(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(
        elf_bytes,
        fn_name,
        max_text_bytes,
        ElfSymbolExtractionPolicy::AllowRelocatable,
    )
}

/// Strict loader-view-only ELF64 `.text` extractor for `DynamicSymbol` / `PT_LOAD` provenance
/// (R14 P1 #3).
///
/// Rejects `ET_REL` relocatable objects fail-closed with `E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW`
/// so a section-relative `.symtab` offset can NEVER be reported as a loaded executable `vaddr`
/// under `DynamicSymbol` / `PT_LOAD` provenance.
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(
        elf_bytes,
        fn_name,
        max_text_bytes,
        ElfSymbolExtractionPolicy::LoaderViewOnly,
    )
}

fn extract_elf_symbol_text_impl(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
    policy: ElfSymbolExtractionPolicy,
) -> Result<ExtractedSymbolText, PccElfError> {
    if fn_name.trim().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_FN",
            "symbol name must be non-empty",
        ));
    }
    let elf = parse_elf64_full(elf_bytes)?;
    if elf.e_machine != EM_X86_64 {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ARCH",
            format!(
                "unsupported ELF machine {} (expected EM_X86_64={EM_X86_64})",
                elf.e_machine
            ),
        ));
    }
    if !matches!(elf.e_type, ET_REL | ET_EXEC | ET_DYN) {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ELF_TYPE",
            format!(
                "unsupported ELF e_type {} (expected ET_REL/ET_EXEC/ET_DYN)",
                elf.e_type
            ),
        ));
    }
    if matches!(policy, ElfSymbolExtractionPolicy::LoaderViewOnly) && elf.e_type == ET_REL {
        return Err(PccElfError::new(
            "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW",
            "ET_REL relocatable object is forbidden for loader-view DynamicSymbol/PT_LOAD extraction (expected ET_DYN or ET_EXEC)",
        ));
    }

    // 1. Validate Program Headers:
    //    - Enforce strict closed PHDR allowlist (`PT_NULL`, `PT_LOAD`, `PT_DYNAMIC`, and non-exec
    //      `PT_GNU_STACK`); reject `PT_INTERP` (`E_PCC_ELF_INTERP_FORBIDDEN`), `PT_TLS`
    //      (`E_PCC_TLS_FORBIDDEN`), and `PT_PHDR`/`PT_NOTE`/`PT_GNU_EH_FRAME`/`PT_GNU_PROPERTY`/
    //      `PT_GNU_RELRO`/unknown (`E_PCC_ELF_UNSUPPORTED_PHDR`).
    //    - Require EXACTLY ONE non-executable `PT_GNU_STACK` on dynamic (`ET_DYN` or `PT_DYNAMIC`)
    //      carriers (`E_PCC_MISSING_NONEXEC_STACK`, `E_PCC_DUPLICATE_GNU_STACK`,
    //      `E_PCC_EXEC_STACK_FORBIDDEN`), because x86-64 glibc `DEFAULT_STACK_PERMS` includes `PF_X`.
    //    - Reject ANY `PT_LOAD` segment that is simultaneously Writable and Executable (`PF_W | PF_X`).
    //    - Reject ANY zero-length `PT_LOAD` segment (`p_memsz == 0`, `E_PCC_ELF_EMPTY_PT_LOAD`).
    //    - Enforce 4 KiB page congruence `(p_offset & 0xfff) == (p_vaddr & 0xfff)` and `p_align`
    //      congruence for every `PT_LOAD` segment (`E_PCC_ELF_PAGE_CONGRUENCE`).
    //    - Reject overlapping `PT_LOAD` byte ranges (`E_PCC_OVERLAPPING_PT_LOAD`) AND overlapping
    //      4 KiB page-rounded virtual ranges (`E_PCC_ELF_PAGE_OVERLAP`).
    //    - Require at most one (and for `ET_DYN`/`ET_EXEC` exact one) `PF_X` `PT_LOAD` segment.
    let mut load_ranges: Vec<(usize, u64, u64, u64, u64)> = Vec::new();
    let mut exec_load_count = 0usize;
    let mut gnu_stack_count = 0usize;
    let mut has_pt_dynamic = false;
    for (idx, ph) in elf.phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                if (ph.p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(PccElfError::new(
                        "E_PCC_WX_SEGMENT",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}) has forbidden W+X flags (0x{:x})",
                            ph.p_vaddr, ph.p_flags
                        ),
                    ));
                }
                if ph.p_filesz > ph.p_memsz {
                    return Err(PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!(
                            "PT_LOAD segment {idx} has p_filesz ({}) > p_memsz ({})",
                            ph.p_filesz, ph.p_memsz
                        ),
                    ));
                }
                if ph.p_memsz == 0 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_EMPTY_PT_LOAD",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}, offset=0x{:x}) has forbidden zero p_memsz",
                            ph.p_vaddr, ph.p_offset
                        ),
                    ));
                }
                let seg_end = ph.p_vaddr.checked_add(ph.p_memsz).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!("PT_LOAD segment {idx} vaddr+memsz overflow"),
                    )
                })?;
                if (ph.p_offset & ELF_PAGE_MASK) != (ph.p_vaddr & ELF_PAGE_MASK) {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_PAGE_CONGRUENCE",
                        format!(
                            "PT_LOAD segment {idx} violates 4 KiB page congruence: p_offset=0x{:x} (mod 0x{:x}=0x{:x}) != p_vaddr=0x{:x} (mod 0x{:x}=0x{:x})",
                            ph.p_offset,
                            ELF_PAGE_SIZE,
                            ph.p_offset & ELF_PAGE_MASK,
                            ph.p_vaddr,
                            ELF_PAGE_SIZE,
                            ph.p_vaddr & ELF_PAGE_MASK,
                        ),
                    ));
                }
                if ph.p_align > 1 {
                    if !ph.p_align.is_power_of_two() {
                        return Err(PccElfError::new(
                            "E_PCC_ELF_PAGE_CONGRUENCE",
                            format!(
                                "PT_LOAD segment {idx} has non-power-of-two p_align=0x{:x}",
                                ph.p_align
                            ),
                        ));
                    }
                    if (ph.p_offset % ph.p_align) != (ph.p_vaddr % ph.p_align) {
                        return Err(PccElfError::new(
                            "E_PCC_ELF_PAGE_CONGRUENCE",
                            format!(
                                "PT_LOAD segment {idx} violates p_align=0x{:x} congruence: p_offset=0x{:x} (rem 0x{:x}) != p_vaddr=0x{:x} (rem 0x{:x})",
                                ph.p_align,
                                ph.p_offset,
                                ph.p_offset % ph.p_align,
                                ph.p_vaddr,
                                ph.p_vaddr % ph.p_align,
                            ),
                        ));
                    }
                }
                let page_start = ph.p_vaddr & !ELF_PAGE_MASK;
                let page_end = seg_end
                    .checked_add(ELF_PAGE_MASK)
                    .map(|v| v & !ELF_PAGE_MASK)
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_LOADER_VIEW_MISMATCH",
                            format!(
                                "PT_LOAD segment {idx} page-rounded end overflow (vaddr=0x{:x}, memsz=0x{:x})",
                                ph.p_vaddr, ph.p_memsz
                            ),
                        )
                    })?;
                load_ranges.push((idx, ph.p_vaddr, seg_end, page_start, page_end));
                if (ph.p_flags & PF_X) != 0 {
                    exec_load_count += 1;
                }
            }
            PT_NULL => {}
            PT_DYNAMIC => {
                has_pt_dynamic = true;
            }
            PT_GNU_STACK if (ph.p_flags & PF_X) == 0 => {
                gnu_stack_count += 1;
            }
            PT_GNU_STACK => {
                return Err(PccElfError::new(
                    "E_PCC_EXEC_STACK_FORBIDDEN",
                    format!(
                        "PT_GNU_STACK segment {idx} has forbidden executable stack flag PF_X (flags=0x{:x})",
                        ph.p_flags
                    ),
                ));
            }
            PT_TLS => {
                return Err(PccElfError::new(
                    "E_PCC_TLS_FORBIDDEN",
                    format!("ELF contains forbidden PT_TLS segment {idx}"),
                ));
            }
            PT_INTERP => {
                return Err(PccElfError::new(
                    "E_PCC_ELF_INTERP_FORBIDDEN",
                    format!("ELF contains forbidden PT_INTERP program header {idx}"),
                ));
            }
            PT_PHDR | PT_NOTE | PT_GNU_EH_FRAME | PT_GNU_PROPERTY | PT_GNU_RELRO => {
                let kind = match ph.p_type {
                    PT_PHDR => "PT_PHDR",
                    PT_NOTE => "PT_NOTE",
                    PT_GNU_EH_FRAME => "PT_GNU_EH_FRAME",
                    PT_GNU_PROPERTY => "PT_GNU_PROPERTY",
                    PT_GNU_RELRO => "PT_GNU_RELRO",
                    _ => unreachable!(),
                };
                return Err(PccElfError::new(
                    "E_PCC_ELF_UNSUPPORTED_PHDR",
                    format!(
                        "ELF contains unsupported/forbidden {kind} program header {idx} (p_type=0x{:x})",
                        ph.p_type
                    ),
                ));
            }
            other => {
                return Err(PccElfError::new(
                    "E_PCC_ELF_UNSUPPORTED_PHDR",
                    format!(
                        "ELF contains unsupported/non-allowlisted program header {idx} (p_type=0x{other:x})"
                    ),
                ));
            }
        }
    }
    if elf.e_type == ET_DYN || has_pt_dynamic {
        if gnu_stack_count == 0 {
            return Err(PccElfError::new(
                "E_PCC_MISSING_NONEXEC_STACK",
                "dynamic ELF64 carrier is missing required non-executable PT_GNU_STACK program header (x86-64 glibc DEFAULT_STACK_PERMS enables PF_X when absent)",
            ));
        }
        if gnu_stack_count > 1 {
            return Err(PccElfError::new(
                "E_PCC_DUPLICATE_GNU_STACK",
                format!(
                    "dynamic ELF64 carrier contains {gnu_stack_count} PT_GNU_STACK program headers (exactly 1 non-executable PT_GNU_STACK required)"
                ),
            ));
        }
    } else if gnu_stack_count > 1 {
        return Err(PccElfError::new(
            "E_PCC_DUPLICATE_GNU_STACK",
            format!(
                "ELF64 contains {gnu_stack_count} PT_GNU_STACK program headers (at most 1 non-executable PT_GNU_STACK allowed)"
            ),
        ));
    }
    // P1-5 (R31): Delegate authoritative `PT_LOAD` geometry, W^X, strictly ascending order,
    // byte disjointness, and 4 KiB page-rounded disjointness in original program-header order
    // directly to the Verus-verified `noble_pcc_core::elf64_loader::validate_pt_load_geometry`,
    // classifying `SegmentUnsortedOrPageOverlap` onto the exact fine-grained `E_PCC_*` codes.
    let pt_load_entries = collect_pt_load_entries(&elf.phdrs);
    if let Err(core_err) = core_validate_pt_load_geometry(&pt_load_entries, elf_bytes.len() as u64) {
        return Err(match core_err {
            ElfCoreError::SegmentWxViolation => PccElfError::new(
                "E_PCC_WX_SEGMENT",
                "PT_LOAD segment has forbidden W+X flags",
            ),
            ElfCoreError::SegmentFileszExceedsMemsz => PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "PT_LOAD segment has p_filesz > p_memsz",
            ),
            ElfCoreError::SegmentFileOutOfBounds => PccElfError::new(
                "E_PCC_NOT_ELF64",
                "PT_LOAD segment file range exceeds ELF file bounds",
            ),
            ElfCoreError::SegmentVaddrOverflow | ElfCoreError::SegmentPaddrOverflow => {
                PccElfError::new(
                    "E_PCC_LOADER_VIEW_MISMATCH",
                    format!("PT_LOAD segment address range overflow: {core_err:?}"),
                )
            }
            ElfCoreError::SegmentUnsortedOrPageOverlap => {
                for win in load_ranges.windows(2) {
                    let (prev_idx, prev_start, _, _, _) = win[0];
                    let (cur_idx, cur_start, _, _, _) = win[1];
                    if cur_start < prev_start {
                        return Err(PccElfError::new(
                            "E_PCC_ELF_PT_LOAD_UNORDERED",
                            format!(
                                "PT_LOAD segment {cur_idx} (p_vaddr=0x{cur_start:x}) appears out of ascending order after PT_LOAD segment {prev_idx} (p_vaddr=0x{prev_start:x})"
                            ),
                        ));
                    }
                }
                for win in load_ranges.windows(2) {
                    let (prev_idx, prev_start, prev_end, _, _) = win[0];
                    let (cur_idx, cur_start, cur_end, _, _) = win[1];
                    if prev_end > cur_start {
                        return Err(PccElfError::new(
                            "E_PCC_OVERLAPPING_PT_LOAD",
                            format!(
                                "PT_LOAD segment {cur_idx} [0x{cur_start:x}, 0x{cur_end:x}) overlaps PT_LOAD segment {prev_idx} [0x{prev_start:x}, 0x{prev_end:x})"
                            ),
                        ));
                    }
                }
                for win in load_ranges.windows(2) {
                    let (prev_idx, prev_start, prev_end, prev_page_start, prev_page_end) = win[0];
                    let (cur_idx, cur_start, cur_end, cur_page_start, cur_page_end) = win[1];
                    if prev_page_end > cur_page_start {
                        return Err(PccElfError::new(
                            "E_PCC_ELF_PAGE_OVERLAP",
                            format!(
                                "PT_LOAD segment {cur_idx} page-rounded range [0x{cur_page_start:x}, 0x{cur_page_end:x}) (vaddr [0x{cur_start:x}, 0x{cur_end:x})) overlaps PT_LOAD segment {prev_idx} page-rounded range [0x{prev_page_start:x}, 0x{prev_page_end:x}) (vaddr [0x{prev_start:x}, 0x{prev_end:x}))"
                            ),
                        ));
                    }
                }
                PccElfError::new(
                    "E_PCC_OVERLAPPING_PT_LOAD",
                    "PT_LOAD segments are unsorted or overlap at byte/page granularity",
                )
            }
            other => PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!("PT_LOAD geometry validation failed: {other:?}"),
            ),
        });
    }
    if exec_load_count > 1 {
        return Err(PccElfError::new(
            "E_PCC_MULTIPLE_EXEC_SEGMENTS",
            format!(
                "ELF contains {exec_load_count} executable (PF_X) PT_LOAD segments (at most 1 allowed)"
            ),
        ));
    }
    if matches!(elf.e_type, ET_DYN | ET_EXEC) && exec_load_count != 1 {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ET_DYN/ET_EXEC ELF64 must contain exactly one executable (PF_X) PT_LOAD segment",
        ));
    }

    if matches!(elf.e_type, ET_DYN | ET_EXEC) {
        return extract_loader_view_symbol_text(elf_bytes, &elf, fn_name, max_text_bytes);
    }

    extract_relocatable_symbol_text(&elf, fn_name, max_text_bytes)
}

fn extract_loader_view_symbol_text(
    elf_bytes: &[u8],
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    if elf.phdrs.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ET_DYN/ET_EXEC ELF64 is missing Program Headers (PT_LOAD)",
        ));
    }

    // 2. Reject any non-empty initializer/finalizer sections and any SHT_RELR section.
    for sec in &elf.sections {
        if sec.sh_size > 0
            && (sec.name == ".init_array"
                || sec.name == ".preinit_array"
                || sec.name == ".init"
                || sec.sh_type == SHT_INIT_ARRAY
                || sec.sh_type == SHT_PREINIT_ARRAY)
        {
            return Err(PccElfError::new(
                "E_PCC_UNVERIFIED_INIT_ARRAY",
                format!(
                    "ELF contains forbidden non-empty initializer section `{}` (type={}, size={})",
                    sec.name, sec.sh_type, sec.sh_size
                ),
            ));
        }
        if sec.sh_size > 0
            && (sec.name == ".fini_array"
                || sec.name == ".fini"
                || sec.sh_type == SHT_FINI_ARRAY)
        {
            return Err(PccElfError::new(
                "E_PCC_UNVERIFIED_FINI_ARRAY",
                format!(
                    "ELF contains forbidden non-empty finalizer section `{}` (type={}, size={})",
                    sec.name, sec.sh_type, sec.sh_size
                ),
            ));
        }
        if sec.sh_type == SHT_RELR {
            return Err(PccElfError::new(
                "E_PCC_RELR_FORBIDDEN",
                format!(
                    "ELF contains forbidden SHT_RELR packed relocation section `{}` (size={})",
                    sec.name, sec.sh_size
                ),
            ));
        }
        if matches!(
            sec.sh_type,
            SHT_GNU_VERSYM | SHT_GNU_VERDEF | SHT_GNU_VERNEED
        ) {
            return Err(PccElfError::new(
                "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                format!(
                    "ELF contains forbidden GNU symbol versioning section `{}` (type=0x{:x}, size={})",
                    sec.name, sec.sh_type, sec.sh_size
                ),
            ));
        }
    }

    // 3. Require exact ONE `PT_DYNAMIC` program header (`E_PCC_ELF_MULTIPLE_PT_DYNAMIC` on >1),
    //    and parse it (plus `SHT_DYNAMIC` if present) into strictly scan-local `DynamicInfo`
    //    records, rejecting `DT_NEEDED` / `DT_FILTER` / `DT_AUXILIARY` / `DT_AUDIT` /
    //    `DT_DEPAUDIT` / `TEXTREL` / `INIT` / `FINI` / `RELR`.
    let mut pt_dynamic_count = 0usize;
    let mut pt_dynamic_phdr: Option<&Elf64Phdr> = None;
    for ph in &elf.phdrs {
        if ph.p_type == PT_DYNAMIC {
            pt_dynamic_count += 1;
            if pt_dynamic_count > 1 {
                return Err(PccElfError::new(
                    "E_PCC_ELF_MULTIPLE_PT_DYNAMIC",
                    format!(
                        "ELF contains multiple PT_DYNAMIC program headers (count >= {pt_dynamic_count}; at most 1 allowed)"
                    ),
                ));
            }
            pt_dynamic_phdr = Some(ph);
        }
    }
    let dyn_ph = pt_dynamic_phdr.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ET_DYN/ET_EXEC ELF64 is missing required PT_DYNAMIC program header",
        )
    })?;
    if dyn_ph.p_memsz != dyn_ph.p_filesz {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "PT_DYNAMIC has p_memsz ({}) != p_filesz ({})",
                dyn_ph.p_memsz, dyn_ph.p_filesz
            ),
        ));
    }
    let off = usize::try_from(dyn_ph.p_offset).map_err(|_| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC offset overflow")
    })?;
    let sz = usize::try_from(dyn_ph.p_filesz).map_err(|_| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC filesz overflow")
    })?;
    let dyn_end = off.checked_add(sz).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_DYNAMIC file range overflow",
        )
    })?;
    let dyn_slice = elf_bytes.get(off..dyn_end).ok_or_else(|| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC out of file bounds")
    })?;
    let mapped_dyn_slice = vaddr_range_to_readable_file_slice(
        elf_bytes,
        &elf.phdrs,
        dyn_ph.p_vaddr,
        dyn_ph.p_filesz,
        "PT_DYNAMIC",
        || {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "PT_DYNAMIC range [0x{:x}, 0x{:x}) is not mapped by any PT_LOAD segment",
                    dyn_ph.p_vaddr,
                    dyn_ph.p_vaddr.saturating_add(dyn_ph.p_filesz)
                ),
            )
        },
    )?;
    if mapped_dyn_slice != dyn_slice {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_LOAD mapped bytes at PT_DYNAMIC p_vaddr disagree with PT_DYNAMIC file slice",
        ));
    }
    let dyn_info = scan_dynamic_entries(dyn_slice)?;

    for sec in &elf.sections {
        if sec.sh_type == SHT_DYNAMIC && !sec.data.is_empty() {
            let _sec_dyn_info = scan_dynamic_entries(sec.data)?;
        }
    }

    // 4. Resolve `<fn_name>` strictly via `.dynsym` (`SHT_DYNSYM`) and require exact
    //    `PT_DYNAMIC` `DT_SYMTAB`/`DT_STRTAB` agreement with `.dynsym`/`.dynstr`.
    let dynsym = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_DYNSYM)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_DYNSYM_MISSING",
                "ET_DYN/ET_EXEC ELF64 is missing `.dynsym` (SHT_DYNSYM)",
            )
        })?;

    let dt_symtab = dyn_info.dt_symtab.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_DYNAMIC is missing required DT_SYMTAB entry",
        )
    })?;
    let dt_syment = dyn_info.dt_syment.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_ELF_MISSING_DT_SYMENT",
            format!(
                "PT_DYNAMIC specifies DT_SYMTAB (0x{dt_symtab:x}) without required DT_SYMENT (expected {ELF64_SYM_SIZE})"
            ),
        )
    })?;
    if dt_syment != ELF64_SYM_SIZE as u64 {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_SYM_STRIDE",
            format!(
                "PT_DYNAMIC sets noncanonical DT_SYMENT={dt_syment} (expected exact ABI size {ELF64_SYM_SIZE})"
            ),
        ));
    }
    let dt_strtab = dyn_info.dt_strtab.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_DYNAMIC is missing required DT_STRTAB entry",
        )
    })?;
    let dt_strsz = dyn_info
        .dt_strsz
        .filter(|&sz| sz > 0)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
                "PT_DYNAMIC is missing required positive DT_STRSZ entry",
            )
        })?;
    if dynsym.sh_addr != dt_symtab {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "DT_SYMTAB (0x{dt_symtab:x}) disagrees with .dynsym sh_addr (0x{:x})",
                dynsym.sh_addr
            ),
        ));
    }
    let dynstr = elf.sections.get(dynsym.sh_link as usize).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                ".dynsym sh_link ({}) out of bounds when cross-checking DT_STRTAB",
                dynsym.sh_link
            ),
        )
    })?;
    if dynstr.sh_type != SHT_STRTAB {
        return Err(PccElfError::new(
            "E_PCC_STRTAB_MISSING",
            format!(
                ".dynsym linked string table `{}` has sh_type {} (expected SHT_STRTAB={SHT_STRTAB})",
                dynstr.name, dynstr.sh_type
            ),
        ));
    }
    if dynstr.sh_addr != dt_strtab {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "DT_STRTAB (0x{dt_strtab:x}) disagrees with .dynstr sh_addr (0x{:x})",
                dynstr.sh_addr
            ),
        ));
    }
    if dynstr.sh_size != dt_strsz {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
            format!(
                "DT_STRSZ ({dt_strsz}) disagrees with .dynstr sh_size ({})",
                dynstr.sh_size
            ),
        ));
    }
    for sec in &elf.sections {
        if sec.name == ".dynstr" && (sec.sh_addr != dt_strtab || sec.sh_size != dt_strsz) {
            return Err(PccElfError::new(
                "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
                format!(
                    "section `.dynstr` [0x{:x}, +0x{:x}) disagrees with DT_STRTAB/DT_STRSZ [0x{dt_strtab:x}, +0x{dt_strsz:x})",
                    sec.sh_addr, sec.sh_size
                ),
            ));
        }
    }

    // Validate `.dynsym` ABI stride and establish the complete loader-visible `.dynsym` extent
    // via `PT_LOAD` backing bytes + `DT_HASH` / `DT_GNU_HASH` BEFORE scanning for IFUNCs,
    // weak bindings, duplicate names, or resolving `fn_name` (R27 P1-A).
    let dynsym_entsize = validate_symtab_stride(dynsym, ".dynsym")?;
    let dynsym_count = (dynsym.data.len() / dynsym_entsize) as u64;

    // Cross-check PT_LOAD backing bytes for DT_SYMTAB & authoritative DT_STRTAB/DT_STRSZ.
    let pt_dynsym = vaddr_range_to_readable_file_slice(
        elf_bytes,
        &elf.phdrs,
        dt_symtab,
        dynsym.sh_size,
        "DT_SYMTAB",
        || {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "DT_SYMTAB range is not mapped by PT_LOAD",
            )
        },
    )?;
    if pt_dynsym != dynsym.data {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_LOAD bytes at DT_SYMTAB disagree with .dynsym section bytes",
        ));
    }
    let mapped_dynstr = vaddr_range_to_readable_file_slice(
        elf_bytes,
        &elf.phdrs,
        dt_strtab,
        dt_strsz,
        "DT_STRTAB",
        || {
            PccElfError::new(
                "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
                format!(
                    "DT_STRTAB/DT_STRSZ range [0x{dt_strtab:x}, +0x{dt_strsz:x}) is not mapped by PT_LOAD"
                ),
            )
        },
    )?;
    if mapped_dynstr != dynstr.data {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "PT_LOAD bytes at DT_STRTAB disagree with .dynstr section bytes",
        ));
    }

    let validated_hashes =
        validate_dynsym_hash_tables(elf_bytes, &elf.phdrs, &dyn_info, dt_symtab, dynsym_count)?;
    let validated_dynstr = IndexedStrtab::new(mapped_dynstr);
    let mut symtab_budget = SymtabScanBudget::new(elf.file_len);

    let dyn_sym = find_symbol_in_table(
        elf,
        dynsym,
        fn_name,
        ".dynsym",
        SymbolTableStrtab::StrictMappedDynstr(&validated_dynstr),
        &mut symtab_budget,
    )?
    .ok_or_else(|| {
        PccElfError::new(
            "E_PCC_DYNSYM_MISSING",
            format!("defined symbol `{fn_name}` not found in `.dynsym`"),
        )
    })?;

    validate_exported_func_symbol(
        &dyn_sym,
        fn_name,
        ".dynsym",
        SymbolAddressMode::LoadedVirtualAddress,
    )?;

    validated_hashes.verify_lookup_agreement(dynsym, &validated_dynstr, fn_name, dyn_sym.sym_idx)?;

    if dyn_sym.st_size == 0 {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_EMPTY",
            format!("symbol `{fn_name}` has st_size == 0 (empty machine code)"),
        ));
    }
    if dyn_sym.st_size > max_text_bytes as u64 {
        return Err(PccElfError::new(
            "E_PCC_TEXT_TOO_LARGE",
            format!(
                "symbol `{fn_name}` size {} exceeds maximum allowed {max_text_bytes} bytes",
                dyn_sym.st_size
            ),
        ));
    }

    let fn_start = dyn_sym.st_value;
    let fn_end = fn_start.checked_add(dyn_sym.st_size).ok_or_else(|| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "symbol vaddr+size overflow")
    })?;

    // 5. Map `[st_value, st_value + st_size)` through executable `PT_LOAD` (`PF_X && !PF_W`) via
    //    Verus-verified `O(log n)` `find_containing_pt_load` (since `pt_loads` is already certified
    //    strictly sorted and 4 KiB page-disjoint by `validate_pt_load_geometry`).
    let fn_page_start = fn_start & !ELF_PAGE_MASK;
    let fn_page_end = fn_end
        .checked_add(ELF_PAGE_MASK)
        .map(|v| v & !ELF_PAGE_MASK)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "symbol page-rounded end overflow",
            )
        })?;
    let pt_loads = collect_pt_load_entries(&elf.phdrs);
    let exec_phdr = match core_find_containing_pt_load(&pt_loads, fn_start, dyn_sym.st_size, PF_X, PF_W)
    {
        Ok(idx) => {
            let seg = pt_loads[idx];
            let seg_file_end = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| {
                PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD vaddr+filesz overflow")
            })?;
            if fn_start < seg.p_vaddr || fn_end > seg_file_end {
                return Err(PccElfError::new(
                    "E_PCC_LOADER_VIEW_MISMATCH",
                    format!(
                        "symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x}) exceeds executable PT_LOAD file range [0x{:x}, 0x{seg_file_end:x})",
                        seg.p_vaddr
                    ),
                ));
            }
            seg
        }
        Err(ElfCoreError::VaddrRangeOverflow) => {
            return Err(PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "symbol vaddr+size overflow",
            ));
        }
        Err(ElfCoreError::SegmentFlagsMismatch) => {
            return Err(PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "symbol `{fn_name}` resides in non-executable or W+X PT_LOAD segment"
                ),
            ));
        }
        Err(_) => {
            let mut page_hits = 0usize;
            for seg in &pt_loads {
                let seg_mem_end = seg.p_vaddr.saturating_add(seg.p_memsz.max(seg.p_filesz));
                let seg_page_start = seg.p_vaddr & !ELF_PAGE_MASK;
                let seg_page_end = seg_mem_end
                    .checked_add(ELF_PAGE_MASK)
                    .map(|v| v & !ELF_PAGE_MASK)
                    .unwrap_or(u64::MAX);
                if (fn_start < seg_mem_end && fn_end > seg.p_vaddr)
                    || (fn_page_start < seg_page_end && fn_page_end > seg_page_start)
                {
                    page_hits += 1;
                }
            }
            if page_hits > 1 {
                return Err(PccElfError::new(
                    "E_PCC_ELF_PAGE_OVERLAP",
                    format!(
                        "symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x}) (pages [0x{fn_page_start:x}, 0x{fn_page_end:x})) overlaps multiple PT_LOAD segments"
                    ),
                ));
            }
            return Err(PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "symbol `{fn_name}` [0x{fn_start:x}, 0x{fn_end:x}) is not mapped by any executable PT_LOAD segment"
                ),
            ));
        }
    };

    let loader_file_off = exec_phdr
        .p_offset
        .checked_add(fn_start - exec_phdr.p_vaddr)
        .ok_or_else(|| {
            PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD file_offset overflow")
        })?;
    let loader_off_usize = usize::try_from(loader_file_off).map_err(|_| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "loader file offset overflows usize")
    })?;
    let size_usize = usize::try_from(dyn_sym.st_size).map_err(|_| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "symbol size overflows usize")
    })?;
    let loader_end_usize = loader_off_usize.checked_add(size_usize).ok_or_else(|| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "loader byte range overflow")
    })?;
    let loader_bytes = elf_bytes
        .get(loader_off_usize..loader_end_usize)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "PT_LOAD slice [{loader_off_usize}..{loader_end_usize}) exceeds ELF file size {}",
                    elf_bytes.len()
                ),
            )
        })?;

    // 6. If `.symtab` exists, cross-check exact agreement with `.dynsym`, AND scan EVERY
    //    `SHT_DYNSYM`/`SHT_SYMTAB` section in the binary to reject any `STT_GNU_IFUNC` symbol
    //    regardless of symbol name (`E_PCC_ELF_IFUNC_FORBIDDEN`).
    //    Cache `IndexedStrtab` per distinct physical span `(sh_offset, sh_size)` (seeded with
    //    the already verified `.dynstr` span), cap cumulative indexed string-table bytes to
    //    `elf.file_len` (`E_PCC_ELF_STRTAB_BUDGET_EXCEEDED`), and cap cumulative scanned symbol
    //    rows across all symbol tables to `elf.file_len / ELF64_SYM_SIZE`
    //    (`E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`), keeping total preprocessing + lookup strictly
    //    `O(elf_bytes.len())`.
    let mut strtab_cache = StrtabIndexCache::new(elf.file_len);
    strtab_cache.insert_preindexed(dynstr, validated_dynstr)?;
    for sym_sec in &elf.sections {
        match sym_sec.sh_type {
            SHT_SYMTAB => {
                if let Some(static_sym) = find_symbol_in_table(
                    elf,
                    sym_sec,
                    fn_name,
                    sym_sec.name,
                    SymbolTableStrtab::CachedSectionStrtab(&mut strtab_cache),
                    &mut symtab_budget,
                )? {
                    validate_exported_func_symbol(
                        &static_sym,
                        fn_name,
                        sym_sec.name,
                        SymbolAddressMode::LoadedVirtualAddress,
                    )?;
                    if static_sym.st_value != dyn_sym.st_value
                        || static_sym.st_size != dyn_sym.st_size
                        || static_sym.sec_idx != dyn_sym.sec_idx
                    {
                        return Err(PccElfError::new(
                            "E_PCC_LOADER_VIEW_MISMATCH",
                            format!(
                                ".symtab disagrees with .dynsym for `{fn_name}` (.symtab=(sec={}, val=0x{:x}, sz={}) vs .dynsym=(sec={}, val=0x{:x}, sz={}))",
                                static_sym.sec_idx,
                                static_sym.st_value,
                                static_sym.st_size,
                                dyn_sym.sec_idx,
                                dyn_sym.st_value,
                                dyn_sym.st_size
                            ),
                        ));
                    }
                }
            }
            SHT_DYNSYM if sym_sec.index != dynsym.index => {
                scan_symbol_table_for_ifunc(
                    elf,
                    sym_sec,
                    sym_sec.name,
                    &mut strtab_cache,
                    &mut symtab_budget,
                )?;
            }
            _ => {}
        }
    }

    // 7. Cross-check `.text` section header against `PT_LOAD` loader view byte-for-byte & offset.
    let sec = elf.sections.get(dyn_sym.sec_idx).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!("symbol `{fn_name}` references out-of-bounds section {}", dyn_sym.sec_idx),
        )
    })?;
    let is_text_name = sec.name == ".text" || sec.name.starts_with(".text.");
    if sec.sh_type == SHT_NOBITS || (sec.sh_flags & SHF_EXECINSTR) == 0 || !is_text_name {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_NOT_TEXT",
            format!(
                "symbol `{fn_name}` is in section `{}` (type={}, flags=0x{:x}), not executable `.text`",
                sec.name, sec.sh_type, sec.sh_flags
            ),
        ));
    }
    let sec_rel_off_u64 = fn_start.checked_sub(sec.sh_addr).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "symbol `{fn_name}` vaddr 0x{fn_start:x} < section `{}` sh_addr 0x{:x}",
                sec.name, sec.sh_addr
            ),
        )
    })?;
    let sec_file_off = sec.sh_offset.checked_add(sec_rel_off_u64).ok_or_else(|| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "section file_offset overflow")
    })?;
    let sec_rel_off = usize::try_from(sec_rel_off_u64).map_err(|_| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "section relative offset overflow")
    })?;
    let sec_rel_end = sec_rel_off.checked_add(size_usize).ok_or_else(|| {
        PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "section slice range overflow")
    })?;
    let sec_bytes = sec.data.get(sec_rel_off..sec_rel_end).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "symbol `{fn_name}` range [{sec_rel_off}..{sec_rel_end}) exceeds section `{}` len {}",
                sec.name,
                sec.data.len()
            ),
        )
    })?;

    if sec_file_off != loader_file_off || sec_bytes != loader_bytes {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!(
                "PT_LOAD loader view (file_off=0x{loader_file_off:x}) disagrees with `{}` section header (file_off=0x{sec_file_off:x}) for `{fn_name}`",
                sec.name
            ),
        ));
    }

    // Also verify no other `.text` section overlaps `[fn_start, fn_end)` with conflicting bytes/offset.
    for other in &elf.sections {
        if other.index == sec.index || other.sh_type == SHT_NOBITS || other.sh_size == 0 {
            continue;
        }
        if (other.sh_flags & SHF_EXECINSTR) == 0 {
            continue;
        }
        let o_end = other.sh_addr.saturating_add(other.sh_size);
        if fn_start < o_end && fn_end > other.sh_addr {
            return Err(PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "executable section `{}` overlaps certified symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x})",
                    other.name
                ),
            ));
        }
    }

    // 8. Scan ALL relocation sections (`SHT_RELA`, `SHT_REL`) and `PT_DYNAMIC` relocation tables.
    //    Check exact ABI write-interval overlap `[r_offset, r_offset + width)` against:
    //      (a) `[fn_start, fn_end)` (`E_PCC_RELOC_IN_FUNC`),
    //      (b) containment inside a writable non-executable `PT_LOAD` (`PF_W && !PF_X`)
    //          (`E_PCC_ELF_RELOC_NONWRITABLE_DEST`), and
    //      (c) strict disjointness from ALL loader-consumed metadata ranges
    //          (`E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`).
    let fn_overlap = Some((fn_start, fn_end));

    let mut writable_nonexec_loads: Vec<VaddrInterval> = Vec::new();
    for ph in &elf.phdrs {
        if ph.p_type == PT_LOAD && (ph.p_flags & PF_W) != 0 && (ph.p_flags & PF_X) == 0 {
            if let Some(span) = VaddrInterval::from_len(ph.p_vaddr, ph.p_memsz, "PT_LOAD")? {
                writable_nonexec_loads.push(span);
            }
        }
    }

    let pt_dynamic_span =
        VaddrInterval::from_len(dyn_ph.p_vaddr, dyn_ph.p_memsz, "PT_DYNAMIC")?.ok_or_else(
            || {
                PccElfError::new(
                    "E_PCC_LOADER_VIEW_MISMATCH",
                    "PT_DYNAMIC has empty virtual address span",
                )
            },
        )?;
    let containing_load = elf
        .phdrs
        .iter()
        .find(|ph| {
            ph.p_type == PT_LOAD
                && ph
                    .p_vaddr
                    .checked_add(ph.p_memsz)
                    .and_then(|end| VaddrInterval::new(ph.p_vaddr, end))
                    .is_some_and(|seg| seg.contains(pt_dynamic_span))
        })
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                format!(
                    "PT_DYNAMIC [0x{:x}, 0x{:x}) is not wholly contained in a single PT_LOAD segment",
                    pt_dynamic_span.start, pt_dynamic_span.end
                ),
            )
        })?;
    // P2-A (R32): Reconcile `PT_DYNAMIC.p_flags` with its single containing `PT_LOAD.p_flags`.
    // glibc computes `l_ld_readonly = (pt_dynamic.p_flags & PF_W) == 0`; if `PT_DYNAMIC` claims
    // `PF_W` inside an RO `PT_LOAD`, or permissions disagree / set `PF_X` / omit `PF_R`, glibc's
    // in-place dynamic-table adjustment faults or diverges from the actual segment protection.
    if (dyn_ph.p_flags & PF_X) != 0
        || (containing_load.p_flags & PF_X) != 0
        || (dyn_ph.p_flags & PF_R) == 0
        || (containing_load.p_flags & PF_R) == 0
        || (dyn_ph.p_flags & PF_W) != (containing_load.p_flags & PF_W)
    {
        return Err(PccElfError::new(
            "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            format!(
                "PT_DYNAMIC p_flags (0x{:x}) disagrees with containing PT_LOAD p_flags (0x{:x}): both must be readable (PF_R), non-executable (!PF_X), and agree on PF_W",
                dyn_ph.p_flags, containing_load.p_flags
            ),
        ));
    }

    let mut loader_metadata: Vec<LoaderMetadataRange> = Vec::new();
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rela, dyn_info.dt_relasz) {
        if let Some(span) = VaddrInterval::from_len(addr, sz, "DT_RELA")? {
            loader_metadata.push(LoaderMetadataRange {
                label: "DT_RELA",
                span,
            });
        }
    }
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rel, dyn_info.dt_relsz) {
        if let Some(span) = VaddrInterval::from_len(addr, sz, "DT_REL")? {
            loader_metadata.push(LoaderMetadataRange {
                label: "DT_REL",
                span,
            });
        }
    }
    let dynsym_meta_len = dynsym_count
        .checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| {
            PccElfError::new("E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB byte length overflow")
        })?;
    if let Some(span) = VaddrInterval::from_len(dt_symtab, dynsym_meta_len, "DT_SYMTAB")? {
        loader_metadata.push(LoaderMetadataRange {
            label: "DT_SYMTAB",
            span,
        });
    }
    if let Some(span) = VaddrInterval::from_len(dt_strtab, dt_strsz, "DT_STRTAB")? {
        loader_metadata.push(LoaderMetadataRange {
            label: "DT_STRTAB",
            span,
        });
    }
    if let Some(sysv) = validated_hashes.sysv {
        if let Some(span) = VaddrInterval::from_len(sysv.vaddr, sysv.byte_len, "DT_HASH")? {
            loader_metadata.push(LoaderMetadataRange {
                label: "DT_HASH",
                span,
            });
        }
    }
    if let Some(gnu) = validated_hashes.gnu {
        if let Some(span) = VaddrInterval::from_len(gnu.vaddr, gnu.byte_len, "DT_GNU_HASH")? {
            loader_metadata.push(LoaderMetadataRange {
                label: "DT_GNU_HASH",
                span,
            });
        }
    }
    push_file_range_mapped_vaddrs(
        &elf.phdrs,
        0,
        ELF64_EHDR_SIZE as u64,
        "Elf64_Ehdr",
        &mut loader_metadata,
    )?;
    if elf.phdr_table_bytes > 0 {
        validate_mapped_phdr_table_readable(&elf.phdrs, elf.e_phoff, elf.phdr_table_bytes)?;
        let phdr_file_end = elf
            .e_phoff
            .checked_add(elf.phdr_table_bytes)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_LOADER_VIEW_MISMATCH",
                    "program header table file end overflow",
                )
            })?;
        push_file_range_mapped_vaddrs(
            &elf.phdrs,
            elf.e_phoff,
            phdr_file_end,
            "Elf64_Phdr",
            &mut loader_metadata,
        )?;
    }
    for rsec in &elf.sections {
        if matches!(rsec.sh_type, SHT_RELA | SHT_REL)
            && (rsec.sh_flags & SHF_ALLOC) != 0
            && rsec.sh_size > 0
        {
            let label = if rsec.sh_type == SHT_RELA {
                "SHT_RELA"
            } else {
                "SHT_REL"
            };
            if let Some(span) = VaddrInterval::from_len(rsec.sh_addr, rsec.sh_size, label)? {
                loader_metadata.push(LoaderMetadataRange { label, span });
            }
        }
    }

    // P1-4 (R31): Enforce strict disjointness of `PT_DYNAMIC` from certified function code AND
    // EVERY other loader-consumed metadata interval (`E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA`),
    // defeating glibc `get-dynamic-info.h:70-112` in-place pointer adjustment aliasing attacks.
    if let Some(fn_span) = VaddrInterval::new(fn_start, fn_end) {
        if pt_dynamic_span.overlaps(fn_span) {
            return Err(PccElfError::new(
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                format!(
                    "PT_DYNAMIC [0x{:x}, 0x{:x}) overlaps certified function `{fn_name}` [0x{:x}, 0x{:x})",
                    pt_dynamic_span.start, pt_dynamic_span.end, fn_span.start, fn_span.end
                ),
            ));
        }
    }
    for meta in &loader_metadata {
        if pt_dynamic_span.overlaps(meta.span) {
            return Err(PccElfError::new(
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                format!(
                    "PT_DYNAMIC [0x{:x}, 0x{:x}) overlaps loader-consumed metadata `{}` [0x{:x}, 0x{:x})",
                    pt_dynamic_span.start,
                    pt_dynamic_span.end,
                    meta.label,
                    meta.span.start,
                    meta.span.end
                ),
            ));
        }
    }
    loader_metadata.push(LoaderMetadataRange {
        label: "PT_DYNAMIC",
        span: pt_dynamic_span,
    });

    let reloc_dest_policy = DynamicRelocDestPolicy::new(writable_nonexec_loads, loader_metadata);

    // Scan authoritative loader-view `DT_RELA` and `DT_REL` tables directly via `PT_LOAD` FIRST
    // (preserving `DT_RELACOUNT`/`DT_RELCOUNT` prefix validation & relocation-tag group checks
    // before section-header scans; `DT_JMPREL` / PLT/GOT tags are already rejected fail-closed in
    // `scan_dynamic_entries`).
    validate_dynamic_reloc_groups_and_counts(&dyn_info)?;
    let mut reloc_budget = RelocScanBudget::new(elf.file_len);
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rela, dyn_info.dt_relasz) {
        if sz > 0 {
            let ent = match dyn_info.dt_relaent {
                Some(v) => usize::try_from(v).unwrap_or(0),
                None => {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELOC_STRIDE",
                        format!(
                            "PT_DYNAMIC DT_RELA (size={sz}) is missing required DT_RELAENT (expected {ELF64_RELA_SIZE})"
                        ),
                    ));
                }
            };
            let slice = vaddr_range_to_readable_file_slice(
                elf_bytes,
                &elf.phdrs,
                addr,
                sz,
                "DT_RELA",
                || {
                    PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        "DT_RELA range not mapped by PT_LOAD",
                    )
                },
            )?;
            let relative_prefix = dyn_info.dt_relacount.map(|count| RelativePrefixCheck {
                count,
                error_code: "E_PCC_ELF_BAD_RELACOUNT",
                tag_name: "DT_RELACOUNT",
            });
            scan_reloc_table(
                slice,
                ent,
                ELF64_RELA_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym),
                    fn_overlap,
                    policy: RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy),
                    relative_prefix,
                },
                &mut reloc_budget,
                "DT_RELA",
            )?;
        }
    }
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rel, dyn_info.dt_relsz) {
        if sz > 0 {
            let ent = match dyn_info.dt_relent {
                Some(v) => usize::try_from(v).unwrap_or(0),
                None => {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_BAD_RELOC_STRIDE",
                        format!(
                            "PT_DYNAMIC DT_REL (size={sz}) is missing required DT_RELENT (expected {ELF64_REL_SIZE})"
                        ),
                    ));
                }
            };
            let slice = vaddr_range_to_readable_file_slice(
                elf_bytes,
                &elf.phdrs,
                addr,
                sz,
                "DT_REL",
                || {
                    PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        "DT_REL range not mapped by PT_LOAD",
                    )
                },
            )?;
            let relative_prefix = dyn_info.dt_relcount.map(|count| RelativePrefixCheck {
                count,
                error_code: "E_PCC_ELF_BAD_RELCOUNT",
                tag_name: "DT_RELCOUNT",
            });
            scan_reloc_table(
                slice,
                ent,
                ELF64_REL_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym),
                    fn_overlap,
                    policy: RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy),
                    relative_prefix,
                },
                &mut reloc_budget,
                "DT_REL",
            )?;
        }
    }

    for rsec in &elf.sections {
        match rsec.sh_type {
            SHT_RELA => {
                let ent = usize::try_from(rsec.sh_entsize).unwrap_or(0);
                let linked_symtab = elf
                    .sections
                    .get(rsec.sh_link as usize)
                    .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
                scan_reloc_table(
                    rsec.data,
                    ent,
                    ELF64_RELA_SIZE,
                    RelocTableScanCtx {
                        symtab: linked_symtab,
                        fn_overlap,
                        policy: RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy),
                        relative_prefix: None,
                    },
                    &mut reloc_budget,
                    rsec.name,
                )?;
            }
            SHT_REL => {
                let ent = usize::try_from(rsec.sh_entsize).unwrap_or(0);
                let linked_symtab = elf
                    .sections
                    .get(rsec.sh_link as usize)
                    .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
                scan_reloc_table(
                    rsec.data,
                    ent,
                    ELF64_REL_SIZE,
                    RelocTableScanCtx {
                        symtab: linked_symtab,
                        fn_overlap,
                        policy: RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy),
                        relative_prefix: None,
                    },
                    &mut reloc_budget,
                    rsec.name,
                )?;
            }
            _ => {}
        }
    }

    let bytes = loader_bytes.to_vec();
    let hex = bytes_to_hex(&bytes);
    let blake3 = hash_pcc_text_bytes(&bytes);

    Ok(ExtractedSymbolText {
        fn_name: fn_name.to_string(),
        section_name: sec.name.to_string(),
        section_index: dyn_sym.sec_idx,
        file_offset: loader_file_off,
        vaddr: dyn_sym.st_value,
        bytes,
        hex,
        blake3,
    })
}

fn extract_relocatable_symbol_text(
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    let symtab = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SYMTAB_MISSING",
                "ET_REL ELF64 has no .symtab symbol table",
            )
        })?;

    let mut strtab_cache = StrtabIndexCache::new(elf.file_len);
    let mut symtab_budget = SymtabScanBudget::new(elf.file_len);
    let sym = find_symbol_in_table(
        elf,
        symtab,
        fn_name,
        ".symtab",
        SymbolTableStrtab::CachedSectionStrtab(&mut strtab_cache),
        &mut symtab_budget,
    )?
    .ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_MISSING",
            format!("defined symbol `{fn_name}` not found in ELF .symtab"),
        )
    })?;
    validate_exported_func_symbol(
        &sym,
        fn_name,
        ".symtab",
        SymbolAddressMode::RelocatableSectionOffset,
    )?;
    for sym_sec in &elf.sections {
        if matches!(sym_sec.sh_type, SHT_SYMTAB | SHT_DYNSYM) && sym_sec.index != symtab.index {
            scan_symbol_table_for_ifunc(
                elf,
                sym_sec,
                sym_sec.name,
                &mut strtab_cache,
                &mut symtab_budget,
            )?;
        }
    }

    if sym.st_size == 0 {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_EMPTY",
            format!("symbol `{fn_name}` has st_size == 0 (empty machine code)"),
        ));
    }
    if sym.st_size > max_text_bytes as u64 {
        return Err(PccElfError::new(
            "E_PCC_TEXT_TOO_LARGE",
            format!(
                "symbol `{fn_name}` size {} exceeds maximum allowed {max_text_bytes} bytes",
                sym.st_size
            ),
        ));
    }

    let sec = elf.sections.get(sym.sec_idx).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_INVALID_SECTION",
            format!("symbol `{fn_name}` references out-of-bounds section {}", sym.sec_idx),
        )
    })?;

    let is_text_name = sec.name == ".text" || sec.name.starts_with(".text.");
    if sec.sh_type == SHT_NOBITS || (sec.sh_flags & SHF_EXECINSTR) == 0 || !is_text_name {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_NOT_TEXT",
            format!(
                "symbol `{fn_name}` is in section `{}` (type={}, flags=0x{:x}), not executable `.text`",
                sec.name, sec.sh_type, sec.sh_flags
            ),
        ));
    }

    let rel_off = usize::try_from(sym.st_value)
        .map_err(|_| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol offset overflows usize"))?;
    let size_usize = usize::try_from(sym.st_size)
        .map_err(|_| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol size overflows usize"))?;
    let rel_end = rel_off
        .checked_add(size_usize)
        .ok_or_else(|| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol range overflows usize"))?;
    let slice = sec.data.get(rel_off..rel_end).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_OOB",
            format!(
                "symbol `{fn_name}` range [{rel_off}..{rel_end}) exceeds section `{}` len {}",
                sec.name,
                sec.data.len()
            ),
        )
    })?;

    let fn_start = sym.st_value;
    let fn_end = sym.st_value.saturating_add(sym.st_size);
    let mut reloc_budget = RelocScanBudget::new(elf.file_len);
    for rsec in &elf.sections {
        if rsec.sh_type == SHT_RELR {
            return Err(PccElfError::new(
                "E_PCC_RELR_FORBIDDEN",
                format!(
                    "ELF contains forbidden SHT_RELR packed relocation section `{}`",
                    rsec.name
                ),
            ));
        }
        let fn_overlap = if rsec.sh_info as usize == sym.sec_idx {
            Some((fn_start, fn_end))
        } else {
            None
        };
        match rsec.sh_type {
            SHT_RELA => {
                let ent = usize::try_from(rsec.sh_entsize).unwrap_or(0);
                let linked_symtab = elf
                    .sections
                    .get(rsec.sh_link as usize)
                    .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
                scan_reloc_table(
                    rsec.data,
                    ent,
                    ELF64_RELA_SIZE,
                    RelocTableScanCtx {
                        symtab: linked_symtab,
                        fn_overlap,
                        policy: RelocTablePolicy::Relocatable,
                        relative_prefix: None,
                    },
                    &mut reloc_budget,
                    rsec.name,
                )?;
            }
            SHT_REL => {
                let ent = usize::try_from(rsec.sh_entsize).unwrap_or(0);
                let linked_symtab = elf
                    .sections
                    .get(rsec.sh_link as usize)
                    .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
                scan_reloc_table(
                    rsec.data,
                    ent,
                    ELF64_REL_SIZE,
                    RelocTableScanCtx {
                        symtab: linked_symtab,
                        fn_overlap,
                        policy: RelocTablePolicy::Relocatable,
                        relative_prefix: None,
                    },
                    &mut reloc_budget,
                    rsec.name,
                )?;
            }
            _ => {}
        }
    }

    let file_offset = sec
        .sh_offset
        .checked_add(sym.st_value)
        .ok_or_else(|| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol file_offset overflow"))?;
    let bytes = slice.to_vec();
    let hex = bytes_to_hex(&bytes);
    let blake3 = hash_pcc_text_bytes(&bytes);

    Ok(ExtractedSymbolText {
        fn_name: fn_name.to_string(),
        section_name: sec.name.to_string(),
        section_index: sym.sec_idx,
        file_offset,
        vaddr: sym.st_value,
        bytes,
        hex,
        blake3,
    })
}

/// Encodes a standard `Elf64_Nhdr` note entry (owner `"NOBLE\0"`, type `"NBLP"`, data-only JSON + NUL).
pub fn encode_pcc_note_payload(note: &NoblePccProofNote) -> Result<Vec<u8>, PccElfError> {
    if note.schema != PCC_PROOF_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "refusing to encode non-v2 note schema `{}` (expected `{PCC_PROOF_SCHEMA}`)",
                note.schema
            ),
        ));
    }
    let json = serde_json::to_string(note).map_err(|e| {
        PccElfError::new(
            "E_PCC_NOTE_ENCODE",
            format!("failed serializing NoblePccProofNote JSON: {e}"),
        )
    })?;
    if json.bytes().any(|b| b == 0) {
        return Err(PccElfError::new(
            "E_PCC_NOTE_ENCODE",
            "note JSON must not contain NUL bytes",
        ));
    }
    let owner_bytes = b"NOBLE\0";
    let mut desc_bytes = json.into_bytes();
    desc_bytes.push(0);

    let namesz = u32::try_from(owner_bytes.len())
        .map_err(|_| PccElfError::new("E_PCC_NOTE_ENCODE", "owner too large"))?;
    let descsz = u32::try_from(desc_bytes.len())
        .map_err(|_| PccElfError::new("E_PCC_NOTE_ENCODE", "descriptor too large"))?;

    let mut out = Vec::with_capacity(12 + owner_bytes.len() + desc_bytes.len() + 8);
    out.extend_from_slice(&namesz.to_le_bytes());
    out.extend_from_slice(&descsz.to_le_bytes());
    out.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
    out.extend_from_slice(owner_bytes);
    while out.len() % 4 != 0 {
        out.push(0);
    }
    out.extend_from_slice(&desc_bytes);
    while out.len() % 4 != 0 {
        out.push(0);
    }
    if out.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "encoded `.note.noble.proof` payload ({} bytes) exceeds limit ({MAX_PCC_NOTE_BYTES} bytes)",
                out.len()
            ),
        ));
    }
    Ok(out)
}

const ALLOWED_V2_NOTE_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "text_bytes_hex",
    "text_blake3",
    "ssa_source",
    "ssa_blake3",
    "lean_version",
    "verified_axioms",
    "proof_cache_key",
    "assurance_tier",
    "btv_proved",
];

/// Parses a strictly data-only `.note.noble.proof` ELF64 `SHT_NOTE` payload (`noble-pcc-btv/v2`).
///
/// Enforces:
/// - `note_bytes.len() <= MAX_PCC_NOTE_BYTES` (`E_PCC_NOTE_TOO_LARGE`)
/// - `schema == "noble-pcc-btv/v2"` and ZERO `lean_proof_tactic` / unknown fields
///   (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
pub fn parse_pcc_note_payload(note_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
    if note_bytes.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "`.note.noble.proof` payload ({} bytes) exceeds maximum allowed {MAX_PCC_NOTE_BYTES} bytes",
                note_bytes.len()
            ),
        ));
    }

    let mut pos = 0usize;
    let expected_owner = b"NOBLE\0";
    let mut found_note: Option<NoblePccProofNote> = None;

    while pos < note_bytes.len() {
        let namesz = read_u32_le(note_bytes, pos).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_namesz in .note.noble.proof",
            )
        })? as usize;
        let descsz = read_u32_le(note_bytes, pos + 4).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_descsz in .note.noble.proof",
            )
        })? as usize;
        let n_type = read_u32_le(note_bytes, pos + 8).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_type in .note.noble.proof",
            )
        })?;

        let name_start = pos
            .checked_add(12)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note header offset overflow"))?;
        let name_end = name_start
            .checked_add(namesz)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note name size overflow"))?;
        let name_bytes = note_bytes.get(name_start..name_end).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "note owner exceeds .note.noble.proof bounds",
            )
        })?;

        let desc_start = name_start
            .checked_add(align_up(namesz, 4).ok_or_else(|| {
                PccElfError::new("E_PCC_INVALID_NOTE", "note name align overflow")
            })?)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note desc offset overflow"))?;
        let desc_end = desc_start
            .checked_add(descsz)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note desc size overflow"))?;
        let desc_bytes = note_bytes.get(desc_start..desc_end).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "note descriptor exceeds .note.noble.proof bounds",
            )
        })?;

        let next_pos = desc_start
            .checked_add(align_up(descsz, 4).ok_or_else(|| {
                PccElfError::new("E_PCC_INVALID_NOTE", "note desc align overflow")
            })?)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note advance overflow"))?;
        if next_pos <= pos {
            return Err(PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "non-advancing Elf64_Nhdr in .note.noble.proof",
            ));
        }
        if next_pos > note_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr alignment padding in .note.noble.proof",
            ));
        }

        if n_type == PCC_NOTE_TYPE_PROOF && name_bytes == expected_owner {
            if found_note.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_DUPLICATE_PROOF_NOTE",
                    format!(
                        "duplicate ELF note with owner \"{PCC_NOTE_OWNER}\\0\" and type 0x{PCC_NOTE_TYPE_PROOF:08x} found in {PCC_NOTE_SECTION}"
                    ),
                ));
            }
            let mut end = desc_bytes.len();
            while end > 0 && desc_bytes[end - 1] == 0 {
                end -= 1;
            }
            let raw_json = std::str::from_utf8(&desc_bytes[..end]).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!(".note.noble.proof descriptor is not valid UTF-8: {e}"),
                )
            })?;

            // Inspect raw JSON Value via strict duplicate-key-rejecting parser BEFORE schema/field
            // checks or struct deserialization so duplicate keys (`E_PCC_DUPLICATE_JSON_KEY`),
            // untrusted tactic fields, and legacy v1 schemas ALWAYS fail closed (`R37-P2-2`).
            let raw_val: serde_json::Value = parse_strict_json_object(raw_json).map_err(|e| {
                match e {
                    StrictJsonError::DuplicateKey(k) => PccElfError::new(
                        "E_PCC_DUPLICATE_JSON_KEY",
                        format!(".note.noble.proof JSON contains duplicate key `{k}`"),
                    ),
                    StrictJsonError::NonObjectRoot => PccElfError::new(
                        "E_PCC_INVALID_NOTE",
                        ".note.noble.proof JSON payload must be an object",
                    ),
                    StrictJsonError::Syntax(msg) => PccElfError::new(
                        "E_PCC_INVALID_NOTE",
                        format!("invalid JSON in .note.noble.proof: {msg}"),
                    ),
                }
            })?;
            let obj = raw_val.as_object().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    ".note.noble.proof JSON payload must be an object",
                )
            })?;

            if obj.contains_key("lean_proof_tactic") {
                return Err(PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    "`.note.noble.proof` contains forbidden `lean_proof_tactic` field; v2 carrier is strictly data-only",
                ));
            }
            let schema_str = obj.get("schema").and_then(|v| v.as_str());
            if schema_str != Some(PCC_PROOF_SCHEMA) {
                return Err(PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    format!(
                        "`.note.noble.proof` schema {:?} is forbidden (required `{PCC_PROOF_SCHEMA}` data-only schema)",
                        schema_str
                    ),
                ));
            }
            for key in obj.keys() {
                if !ALLOWED_V2_NOTE_KEYS.contains(&key.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!(
                            "`.note.noble.proof` carries forbidden unknown/smuggled field `{key}` under `{PCC_PROOF_SCHEMA}`"
                        ),
                    ));
                }
            }

            let note: NoblePccProofNote = serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!("invalid NoblePccProofNote v2 JSON in .note.noble.proof: {e}"),
                )
            })?;
            found_note = Some(note);
        }

        pos = next_pos;
    }

    found_note.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MISSING_PROOF_NOTE",
            format!(
                "no valid ELF note with owner \"{PCC_NOTE_OWNER}\\0\" and type 0x{PCC_NOTE_TYPE_PROOF:08x} found in {PCC_NOTE_SECTION}"
            ),
        )
    })
}

/// Reads `.note.noble.proof` from raw ELF64 bytes with strict size and uniqueness enforcement.
pub fn read_pcc_note_from_elf(elf_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
    let elf = parse_elf64_full(elf_bytes)?;
    let matches: Vec<&Elf64ShdrFull<'_>> = elf
        .sections
        .iter()
        .filter(|s| s.name == PCC_NOTE_SECTION)
        .collect();
    if matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_NOTE_MISSING",
            format!("ELF64 `{PCC_NOTE_SECTION}` section not found"),
        ));
    }
    if matches.len() > 1 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_NOTE",
            format!(
                "ELF64 contains {} duplicate `{PCC_NOTE_SECTION}` sections",
                matches.len()
            ),
        ));
    }
    let note_sec = matches[0];
    if note_sec.sh_type != SHT_NOTE {
        return Err(PccElfError::new(
            "E_PCC_INVALID_NOTE",
            format!(
                "`{PCC_NOTE_SECTION}` has sh_type {} (expected SHT_NOTE={SHT_NOTE})",
                note_sec.sh_type
            ),
        ));
    }
    if note_sec.sh_size > MAX_PCC_NOTE_BYTES as u64 || note_sec.data.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "`{PCC_NOTE_SECTION}` size ({} bytes) exceeds maximum allowed {MAX_PCC_NOTE_BYTES} bytes",
                note_sec.sh_size.max(note_sec.data.len() as u64)
            ),
        ));
    }
    parse_pcc_note_payload(note_sec.data)
}

#[derive(Clone, Debug)]
struct ShdrOwned {
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
}

fn write_shdr(out: &mut Vec<u8>, s: &ShdrOwned, shentsize: usize) {
    let start = out.len();
    out.extend_from_slice(&s.sh_name.to_le_bytes());
    out.extend_from_slice(&s.sh_type.to_le_bytes());
    out.extend_from_slice(&s.sh_flags.to_le_bytes());
    out.extend_from_slice(&s.sh_addr.to_le_bytes());
    out.extend_from_slice(&s.sh_offset.to_le_bytes());
    out.extend_from_slice(&s.sh_size.to_le_bytes());
    out.extend_from_slice(&s.sh_link.to_le_bytes());
    out.extend_from_slice(&s.sh_info.to_le_bytes());
    out.extend_from_slice(&s.sh_addralign.to_le_bytes());
    out.extend_from_slice(&s.sh_entsize.to_le_bytes());
    while out.len() - start < shentsize {
        out.push(0);
    }
}

/// Pure `#![forbid(unsafe_code)]` ELF64 `.note.noble.proof` embedder.
///
/// Appends the non-ALLOC `SHT_NOTE` section, updated `.shstrtab`, and new section header table
/// at the end of the ELF file while keeping ALL existing sections (`.text`, `.dynsym`, `.dynstr`,
/// `.dynamic`, `.symtab`, `.strtab`, `PT_LOAD` segments, and every existing section index) intact.
pub fn embed_pcc_note_in_elf(
    elf_bytes: &[u8],
    note: &NoblePccProofNote,
) -> Result<Vec<u8>, PccElfError> {
    let elf = parse_elf64_full(elf_bytes)?;
    let note_payload = encode_pcc_note_payload(note)?;

    let mut shdrs: Vec<ShdrOwned> = elf
        .sections
        .iter()
        .map(|s| ShdrOwned {
            sh_name: s.sh_name,
            sh_type: s.sh_type,
            sh_flags: s.sh_flags,
            sh_addr: s.sh_addr,
            sh_offset: s.sh_offset,
            sh_size: s.sh_size,
            sh_link: s.sh_link,
            sh_info: s.sh_info,
            sh_addralign: s.sh_addralign,
            sh_entsize: s.sh_entsize,
        })
        .collect();

    let mut out = elf_bytes.to_vec();

    // Align and append the new `.note.noble.proof` payload.
    let note_off = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(note_off, 0);
    out.extend_from_slice(&note_payload);

    // Update existing `.note.noble.proof` section header in place, or append a new section.
    if let Some(existing_idx) = elf
        .sections
        .iter()
        .position(|s| s.name == PCC_NOTE_SECTION)
    {
        shdrs[existing_idx].sh_type = SHT_NOTE;
        shdrs[existing_idx].sh_flags = 0;
        shdrs[existing_idx].sh_addr = 0;
        shdrs[existing_idx].sh_offset = note_off as u64;
        shdrs[existing_idx].sh_size = note_payload.len() as u64;
        shdrs[existing_idx].sh_addralign = 4;
        shdrs[existing_idx].sh_entsize = 0;
    } else {
        // Copy `.shstrtab` to an aligned offset at the end and append `.note.noble.proof\0`.
        let mut new_shstrtab = elf.sections[elf.e_shstrndx].data.to_vec();
        if new_shstrtab.is_empty() {
            new_shstrtab.push(0);
        }
        let name_off = u32::try_from(new_shstrtab.len())
            .map_err(|_| PccElfError::new("E_PCC_NOTE_EMBED", ".shstrtab offset overflow"))?;
        new_shstrtab.extend_from_slice(PCC_NOTE_SECTION.as_bytes());
        new_shstrtab.push(0);

        let shstr_off = align_up(out.len(), 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
        out.resize(shstr_off, 0);
        out.extend_from_slice(&new_shstrtab);

        shdrs[elf.e_shstrndx].sh_offset = shstr_off as u64;
        shdrs[elf.e_shstrndx].sh_size = new_shstrtab.len() as u64;

        shdrs.push(ShdrOwned {
            sh_name: name_off,
            sh_type: SHT_NOTE,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: note_off as u64,
            sh_size: note_payload.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 0,
        });
    }

    // Write the updated section header table at an 8-byte aligned offset.
    let new_shoff = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(new_shoff, 0);

    let new_shnum = shdrs.len();
    if new_shnum >= usize::from(SHN_LORESERVE) {
        shdrs[0].sh_size = new_shnum as u64;
    }
    for s in &shdrs {
        write_shdr(&mut out, s, elf.e_shentsize);
    }

    // Patch e_shoff (bytes 40..48) and e_shnum (bytes 60..62) in the ELF64 header.
    out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
    let e_shnum_u16 = if new_shnum >= usize::from(SHN_LORESERVE) {
        0u16
    } else {
        new_shnum as u16
    };
    out[60..62].copy_from_slice(&e_shnum_u16.to_le_bytes());

    // Self-check round-trip before returning.
    let roundtrip = read_pcc_note_from_elf(&out)?;
    if &roundtrip != note {
        return Err(PccElfError::new(
            "E_PCC_NOTE_EMBED",
            "embedded .note.noble.proof failed internal round-trip check",
        ));
    }

    Ok(out)
}

// ============================================================================
// Pure-i64 `noble-ssa/0` Parser (12 ops: add/sub/mul/neg/xor/and/or/shl/shr/lt/eq/if)
// ============================================================================

#[derive(Clone, Debug)]
enum SsaOperand {
    Var(String),
    Int(i64),
}

fn tokenize_pcc_ssa(src: &str) -> Vec<String> {
    let mut toks = Vec::new();
    for line in src.lines() {
        let code = line.split("//").next().unwrap_or(line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && &code[i..i + 2] == "->" {
                toks.push("->".into());
                i += 2;
                continue;
            }
            if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
                toks.push(ch.to_string());
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_ascii_whitespace()
                    || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';')
                {
                    break;
                }
                if i + 1 < bytes.len() && &code[i..i + 2] == "->" {
                    break;
                }
                i += 1;
            }
            toks.push(code[start..i].to_string());
        }
    }
    toks
}

struct PccSsaParser<'a> {
    toks: &'a [String],
    pos: usize,
    defined: BTreeSet<String>,
    next_var_id: usize,
}

impl<'a> PccSsaParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<String, PccElfError> {
        let t = self
            .toks
            .get(self.pos)
            .ok_or_else(|| {
                PccElfError::new("E_PCC_SSA_PARSE", "unexpected end of noble-ssa/0 input")
            })?
            .clone();
        self.pos += 1;
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<(), PccElfError> {
        let got = self.next()?;
        if got != expected {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("expected `{expected}`, got `{got}`"),
            ));
        }
        Ok(())
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos += 1;
        }
    }

    fn define_var(&mut self, name: &str) -> Result<usize, PccElfError> {
        if !name.starts_with('%') {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("SSA variable `{name}` must start with `%`"),
            ));
        }
        if !self.defined.insert(name.to_string()) {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("SSA variable `{name}` defined more than once"),
            ));
        }
        let id = self.next_var_id;
        self.next_var_id += 1;
        Ok(id)
    }

    fn parse_operand(&mut self) -> Result<SsaOperand, PccElfError> {
        let tok = self.next()?;
        if tok.starts_with('%') {
            return Ok(SsaOperand::Var(tok));
        }
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16).map_err(|_| {
                PccElfError::new("E_PCC_SSA_PARSE", format!("invalid hex literal `{tok}`"))
            })?;
            return Ok(SsaOperand::Int(u as i64));
        }
        if let Ok(v) = tok.parse::<i64>() {
            return Ok(SsaOperand::Int(v));
        }
        Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("unsupported or invalid i64 operand `{tok}`"),
        ))
    }

    fn resolve_operand(
        op: &SsaOperand,
        env: &BTreeMap<String, usize>,
    ) -> Result<PccSsaOperand, PccElfError> {
        match op {
            SsaOperand::Int(v) => Ok(PccSsaOperand::Imm(*v)),
            SsaOperand::Var(name) => env
                .get(name)
                .copied()
                .map(PccSsaOperand::Var)
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SSA_PARSE",
                        format!("undefined SSA variable `{name}`"),
                    )
                }),
        }
    }

    fn parse_block(
        &mut self,
        parent_env: &BTreeMap<String, usize>,
        expect_yield: bool,
    ) -> Result<(Vec<PccSsaStmt>, PccSsaOperand), PccElfError> {
        self.expect("{")?;
        let mut env = parent_env.clone();
        let mut stmts = Vec::new();
        let mut result: Option<PccSsaOperand> = None;

        loop {
            self.skip_semis();
            match self.peek() {
                Some("}") => {
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    if !expect_yield {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `yield` outside `if` branch",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(Self::resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some("ret") => {
                    if expect_yield {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `ret` inside `if` branch (expected `yield`)",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(Self::resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some(tok) if tok.starts_with('%') => {
                    let dst = self.next()?;
                    let dst_id = self.define_var(&dst)?;
                    self.expect("=")?;
                    let stmt = match self.peek() {
                        Some("if") => {
                            self.next()?;
                            let cond_op = self.parse_operand()?;
                            let cond = Self::resolve_operand(&cond_op, &env)?;
                            let (then_stmts, then_yield) = self.parse_block(&env, true)?;
                            self.expect("else")?;
                            let (else_stmts, else_yield) = self.parse_block(&env, true)?;
                            PccSsaStmt::Ite {
                                dst: dst_id,
                                cond,
                                then_stmts,
                                then_yield,
                                else_stmts,
                                else_yield,
                            }
                        }
                        Some(_) => {
                            let op = self.next()?;
                            let mut args = vec![self.parse_operand()?];
                            while self.peek() == Some(",") {
                                self.next()?;
                                args.push(self.parse_operand()?);
                            }
                            match (op.as_str(), args.as_slice()) {
                                ("i64.neg", [a]) => PccSsaStmt::Neg {
                                    dst: dst_id,
                                    arg: Self::resolve_operand(a, &env)?,
                                },
                                (
                                    bin_name @ ("i64.add" | "i64.sub" | "i64.mul" | "i64.xor"
                                    | "i64.and" | "i64.or" | "i64.shl" | "i64.shr" | "i64.lt"
                                    | "i64.eq"),
                                    [a, b],
                                ) => {
                                    let bin_op = match bin_name {
                                        "i64.add" => PccBinOp::Add,
                                        "i64.sub" => PccBinOp::Sub,
                                        "i64.mul" => PccBinOp::Mul,
                                        "i64.xor" => PccBinOp::Xor,
                                        "i64.and" => PccBinOp::And,
                                        "i64.or" => PccBinOp::Or,
                                        "i64.shl" => PccBinOp::Shl,
                                        "i64.shr" => PccBinOp::Shr,
                                        "i64.lt" => PccBinOp::Lt,
                                        "i64.eq" => PccBinOp::Eq,
                                        _ => unreachable!(),
                                    };
                                    PccSsaStmt::Bin {
                                        dst: dst_id,
                                        op: bin_op,
                                        lhs: Self::resolve_operand(a, &env)?,
                                        rhs: Self::resolve_operand(b, &env)?,
                                    }
                                }
                                _ => {
                                    return Err(PccElfError::new(
                                        "E_PCC_UNSUPPORTED_SSA",
                                        format!(
                                            "unsupported noble-ssa/0 op `{op}` with {} arg(s)",
                                            args.len()
                                        ),
                                    ));
                                }
                            }
                        }
                        None => {
                            return Err(PccElfError::new(
                                "E_PCC_SSA_PARSE",
                                "unexpected EOF after `=`",
                            ));
                        }
                    };
                    env.insert(dst, dst_id);
                    stmts.push(stmt);
                }
                other => {
                    return Err(PccElfError::new(
                        "E_PCC_SSA_PARSE",
                        format!("unexpected token in noble-ssa/0 block: {other:?}"),
                    ));
                }
            }
        }

        let ret_op = result.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SSA_PARSE",
                if expect_yield {
                    "missing `yield` at end of `if` branch"
                } else {
                    "missing `ret` at end of function body"
                },
            )
        })?;
        Ok((stmts, ret_op))
    }

    fn parse_fn(&mut self) -> Result<PccSsaFunction, PccElfError> {
        self.defined.clear();
        self.next_var_id = 0;
        self.expect("fn")?;
        let name = self.next()?;
        self.expect("(")?;
        let mut params = Vec::new();
        let mut env = BTreeMap::new();
        while self.peek() != Some(")") {
            if self.peek() == Some("buf") {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "buffer parameters are outside the pure-i64 BTV subset",
                ));
            }
            let pname = self.next()?;
            let id = self.define_var(&pname)?;
            self.expect(":")?;
            let ty = self.next()?;
            if ty != "i64" {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    format!("unsupported parameter type `{ty}` (expected `i64`)"),
                ));
            }
            if id >= 4 {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "functions with >4 scalar i64 parameters are outside the 4-arg System V BTV subset",
                ));
            }
            env.insert(pname.clone(), id);
            params.push(pname);
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.next()?;
        if ret_ty != "i64" {
            return Err(PccElfError::new(
                "E_PCC_UNSUPPORTED_SSA",
                format!("unsupported return type `{ret_ty}` (expected `i64`)"),
            ));
        }
        let (stmts, ret) = self.parse_block(&env, false)?;
        Ok(PccSsaFunction {
            name,
            params,
            stmts,
            ret,
        })
    }
}

/// Parses a `noble-ssa/0` source string and selects the requested function `<fn_name>`,
/// enforcing the strict `MAX_PCC_SSA_BYTES` DoS cap.
pub fn parse_pcc_ssa_function(
    ssa_source: &str,
    expected_fn_name: &str,
) -> Result<PccSsaFunction, PccElfError> {
    if ssa_source.len() > MAX_PCC_SSA_BYTES {
        return Err(PccElfError::new(
            "E_PCC_SSA_TOO_LARGE",
            format!(
                "SSA source ({} bytes) exceeds maximum allowed {MAX_PCC_SSA_BYTES} bytes",
                ssa_source.len()
            ),
        ));
    }
    let toks = tokenize_pcc_ssa(ssa_source);
    if toks.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            "empty noble-ssa/0 source",
        ));
    }
    let mut parser = PccSsaParser {
        toks: &toks,
        pos: 0,
        defined: BTreeSet::new(),
        next_var_id: 0,
    };
    let mut found = Vec::new();
    while parser.peek().is_some() {
        parser.skip_semis();
        if parser.peek().is_none() {
            break;
        }
        found.push(parser.parse_fn()?);
    }
    let matches: Vec<PccSsaFunction> = found
        .into_iter()
        .filter(|f| f.name == expected_fn_name)
        .collect();
    match matches.len() {
        0 => Err(PccElfError::new(
            "E_PCC_SSA_FN_MISMATCH",
            format!("function `{expected_fn_name}` not found in noble-ssa/0 source"),
        )),
        1 => Ok(matches.into_iter().next().unwrap()),
        _ => Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("duplicate function `{expected_fn_name}` in noble-ssa/0 source"),
        )),
    }
}

// ============================================================================
// Consumer-Owned Lean 4.35 Code Generation, Sandboxed Execution & Meta Audit
// ============================================================================

fn emit_lean_operand(op: &PccSsaOperand) -> String {
    match op {
        PccSsaOperand::Var(id) => format!("(.var {id})"),
        PccSsaOperand::Imm(v) => {
            let bits = *v as u64;
            format!("(.imm {bits}#64)")
        }
    }
}

fn emit_lean_stmt(stmt: &PccSsaStmt) -> String {
    match stmt {
        PccSsaStmt::Bin { dst, op, lhs, rhs } => format!(
            "(.bin {dst} {} {} {})",
            op.lean_ctor(),
            emit_lean_operand(lhs),
            emit_lean_operand(rhs)
        ),
        PccSsaStmt::Neg { dst, arg } => format!("(.un {dst} .neg {})", emit_lean_operand(arg)),
        PccSsaStmt::Ite {
            dst,
            cond,
            then_stmts,
            then_yield,
            else_stmts,
            else_yield,
        } => {
            let ts: Vec<String> = then_stmts.iter().map(emit_lean_stmt).collect();
            let es: Vec<String> = else_stmts.iter().map(emit_lean_stmt).collect();
            format!(
                "(.ite {dst} {} [{}] {} [{}] {})",
                emit_lean_operand(cond),
                ts.join(", "),
                emit_lean_operand(then_yield),
                es.join(", "),
                emit_lean_operand(else_yield)
            )
        }
    }
}

/// Renders a `PccSsaFunction` into a Lean 4.35 `NobleSsaSem.Program` literal.
pub fn emit_lean_ssa_program(ssa_fn: &PccSsaFunction) -> String {
    let stmts: Vec<String> = ssa_fn.stmts.iter().map(emit_lean_stmt).collect();
    format!(
        "({{ stmts := [{}], ret := {} }} : NobleSsaSem.Program)",
        stmts.join(", "),
        emit_lean_operand(&ssa_fn.ret)
    )
}

/// Renders raw `.text` machine bytes as a Lean `List UInt8` literal.
pub fn emit_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

/// Constructs the 100% consumer-owned Lean 4.35 verification module from ONLY typed raw `.text`
/// bytes and parsed `NobleSsaSem.Program` constructors (ZERO untrusted strings, ZERO tactics from
/// the producer!).
///
/// Emits:
/// 1. Full universally quantified System V AMD64 ABI + poison-flag theorem:
///    `theorem noble_btv_sound (init : X86_64Sem.AbiInitState) : X86_64Sem.abiRefines [...] ... init := by btv_reduce; all_goals bv_decide`
/// 2. Programmatic `Lean.Elab.Command` / `Lean.Meta` environment verification tail calling
///    `Lean.collectAxioms ``_root_.noble_btv_sound` AND verifying `ConstantInfo.type` + `.thmInfo`
///    in the Lean kernel environment (NO `#print axioms` stdout scraping!).
pub fn render_btv_lean_module(text_bytes: &[u8], ssa_fn: &PccSsaFunction) -> String {
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_ssa_program(ssa_fn);

    [
        "import Lean".to_string(),
        "import Std.Tactic.BVDecide".to_string(),
        "import NobleSsaSem".to_string(),
        "import X86_64Sem".to_string(),
        String::new(),
        format!("theorem {PCC_THEOREM_NAME} (init : X86_64Sem.AbiInitState) :"),
        format!("    X86_64Sem.abiRefines {byte_list} {prog_term} init := by"),
        "  btv_reduce".to_string(),
        "  all_goals bv_decide".to_string(),
        String::new(),
        "section NoblePccAudit".to_string(),
        "open Lean Elab Command Meta in".to_string(),
        "#eval show CommandElabM Unit from do".to_string(),
        "  if (← get).messages.hasErrors then".to_string(),
        "    throwError \"E_PCC_PRIOR_ERRORS: refusing audit after elaboration errors\"".to_string(),
        "  let env ← getEnv".to_string(),
        format!("  let thmName := ``_root_.{PCC_THEOREM_NAME}"),
        "  let some cinfo := env.find? thmName".to_string(),
        "    | throwError \"E_PCC_MISSING_THEOREM: constant not found\"".to_string(),
        "  match cinfo with".to_string(),
        "  | .thmInfo val =>".to_string(),
        "      if !val.levelParams.isEmpty then".to_string(),
        "        throwError \"E_PCC_TYPE_MISMATCH: theorem must have empty universe parameters\""
            .to_string(),
        "  | _ => throwError \"E_PCC_NOT_THEOREM: constant is not a kernel theorem\"".to_string(),
        "  let expectedType ← liftTermElabM do".to_string(),
        format!(
            "    let stx ← `(∀ (init : X86_64Sem.AbiInitState), X86_64Sem.abiRefines {byte_list} {prog_term} init)"
        ),
        "    let e ← Term.elabType stx".to_string(),
        "    Term.synthesizeSyntheticMVarsNoPostponing".to_string(),
        "    instantiateMVars e".to_string(),
        "  let typeOk ← liftTermElabM do".to_string(),
        "    withReducible <| isDefEq cinfo.type expectedType".to_string(),
        "  if !typeOk then".to_string(),
        "    throwError \"E_PCC_TYPE_MISMATCH: ConstantInfo.type does not match consumer abiRefines proposition\""
            .to_string(),
        "  let axioms ← Lean.collectAxioms thmName".to_string(),
        "  let isIdentChar (c : Char) : Bool :=".to_string(),
        "    c.isAlphanum || c == '_' || c == '.'".to_string(),
        "  let allowed (ax : Name) : Bool :=".to_string(),
        "    let s := ax.toString".to_string(),
        format!("    let pfx := \"{PCC_THEOREM_NAME}._native.bv_decide.\""),
        "    s == \"propext\" || s == \"Classical.choice\" || s == \"Quot.sound\" ||".to_string(),
        "    (s.startsWith pfx && s.length > pfx.length && (s.toList.drop pfx.length).all isIdentChar)"
            .to_string(),
        "  let forbidden := axioms.filter (fun ax => !allowed ax)".to_string(),
        "  if !forbidden.isEmpty then".to_string(),
        "    let fStr := String.intercalate \", \" (forbidden.toList.map Name.toString)"
            .to_string(),
        "    throwError \"E_PCC_FORBIDDEN_AXIOM: [{fStr}]\"".to_string(),
        "  let axList := String.intercalate \",\" (axioms.toList.map Name.toString)".to_string(),
        format!("  IO.println s!\"{PCC_AUDIT_MARKER_PREFIX}{{axList}}]\""),
        "end NoblePccAudit".to_string(),
        String::new(),
    ]
    .join("\n")
}

/// Checks whether a single Lean axiom name is strictly in the GPU-HW-45C allowlist.
pub fn is_allowed_btv_axiom(axiom: &str, theorem_name: &str) -> bool {
    if matches!(axiom, "propext" | "Classical.choice" | "Quot.sound") {
        return true;
    }
    let native_prefix = format!("{theorem_name}._native.bv_decide.");
    if let Some(rest) = axiom.strip_prefix(&native_prefix) {
        return !rest.is_empty()
            && rest
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    }
    false
}

/// Parses the structured programmatic audit marker emitted by the consumer-owned Lean
/// `CommandElabM` tail (`NOBLE_PCC_AUDIT_OK:[...]`) and independently re-validates every axiom
/// against `is_allowed_btv_axiom`.
pub fn parse_and_validate_lean_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let mut parsed: Option<Vec<String>> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix(PCC_AUDIT_MARKER_PREFIX) {
            let inner = rest.strip_suffix(']').ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    format!("malformed programmatic Lean audit marker: `{line}`"),
                )
            })?;
            if parsed.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    "multiple programmatic Lean audit markers detected",
                ));
            }
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            parsed = Some(axioms);
        }
    }

    let axioms = parsed.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MISSING_AUDIT_SENTINEL",
            format!("Lean output missing programmatic `{PCC_AUDIT_MARKER_PREFIX}...]` audit sentinel"),
        )
    })?;

    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|ax| !is_allowed_btv_axiom(ax, theorem_name))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        let mut err = PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        );
        err.axioms = axioms;
        return Err(err);
    }

    Ok(axioms)
}

fn minimal_lean_env_path(lean_bin: &Path) -> String {
    lean_bin
        .parent()
        .map(|d| d.display().to_string())
        .unwrap_or_else(|| "/usr/bin:/bin".to_string())
}

#[cfg(unix)]
fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed setting permissions 0o{mode:o} on `{}`: {e}",
                path.display()
            ),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

struct SubprocessOutput {
    exit_code: Option<i32>,
    success: bool,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

/// Runs a subprocess with hard wall-clock timeout and non-blocking stdout/stderr pipe draining.
fn run_command_with_timeout(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<SubprocessOutput, PccElfError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed spawning `{label}`: {e}"),
        )
    })?;

    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let stdout_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stdout_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let stderr_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stderr_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });

    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed waiting on `{label}`: {e}"),
                ));
            }
        }
    };

    let elapsed_ms = start.elapsed().as_millis() as u64;
    let stdout_bytes = stdout_handle.join().unwrap_or_default();
    let stderr_bytes = stderr_handle.join().unwrap_or_default();
    let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
    let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

    let Some(st) = status else {
        let combined = format!("{stdout}{stderr}");
        return Err(PccElfError::new(
            "E_PCC_LEAN_TIMEOUT",
            format!("`{label}` exceeded hard timeout of {timeout_ms} ms"),
        )
        .with_lean_details(
            elapsed_ms,
            Vec::new(),
            if combined.is_empty() {
                None
            } else {
                Some(combined)
            },
        ));
    };

    Ok(SubprocessOutput {
        exit_code: st.code(),
        success: st.success(),
        stdout,
        stderr,
        elapsed_ms,
    })
}

struct LeanSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src_snapshot: PathBuf,
    build_stage: PathBuf,
    staged_base: PathBuf,
    out_olean: PathBuf,
}

/// Applies a minimal scrubbed child environment before EVERY `lean` / `leanexport` /
/// `leanchecker-paranoid` / `nanoda_bin` spawn:
/// calls `cmd.env_clear()` (stripping `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`, etc.)
/// and sets ONLY minimal `PATH` (lean bin dir only), `HOME` (ephemeral/read-only),
/// `TMPDIR`, `LANG`, optional `LEAN_SYSROOT`, `LEAN_ABORT_ON_PANIC=1`, and optional `LEAN_PATH`.
pub fn apply_scrubbed_lean_env_with_paths(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    lean_path_dirs: &[&Path],
) {
    cmd.current_dir(cwd)
        .env_clear()
        .env("PATH", minimal_lean_env_path(lean_bin))
        .env("HOME", home)
        .env("TMPDIR", tmp)
        .env("LANG", "C.UTF-8")
        .env("LEAN_ABORT_ON_PANIC", "1");
    if let Some(sysroot) = lean_bin.parent().and_then(|p| p.parent()) {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if !lean_path_dirs.is_empty() {
        if let Ok(joined) = std::env::join_paths(lean_path_dirs.iter().copied()) {
            cmd.env("LEAN_PATH", joined);
        }
    }
}

/// Applies a minimal scrubbed child environment before EVERY `lean` spawn:
/// calls `cmd.env_clear()` (stripping `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`, etc.)
/// and sets ONLY minimal `PATH` (lean bin dir only), `HOME` (ephemeral/read-only),
/// `TMPDIR`, `LANG`, `LEAN_SYSROOT`, `LEAN_ABORT_ON_PANIC=1`, and optional `LEAN_PATH`.
pub fn apply_scrubbed_lean_env(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    olean_dir: Option<&Path>,
) {
    if let Some(dir) = olean_dir {
        apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[dir]);
    } else {
        apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[]);
    }
}

impl LeanSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let root =
            create_unique_private_sandbox_root(&std::env::temp_dir(), &format!("noble_pcc_{tag}"))?;
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src_snapshot = root.join("src_snapshot");
        let build_stage = root.join("build_stage");
        let staged_base = root.join("staged_base");
        let out_olean = root.join("out_olean");
        let init_res: Result<(), PccElfError> = (|| {
            for dir in [
                &cwd,
                &home,
                &tmp,
                &src_snapshot,
                &build_stage,
                &staged_base,
                &out_olean,
            ] {
                create_exclusive_private_sandbox_dir(dir)?;
            }
            set_mode_checked(&cwd, 0o500)?;
            set_mode_checked(&home, 0o500)?;
            set_mode_checked(&tmp, 0o700)?;
            Ok(())
        })();
        if let Err(err) = init_res {
            for dir in [
                &cwd,
                &home,
                &src_snapshot,
                &build_stage,
                &staged_base,
                &out_olean,
                &root,
            ] {
                let _ = set_mode_checked(dir, 0o700);
            }
            let _ = fs::remove_dir_all(&root);
            return Err(err);
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src_snapshot,
            build_stage,
            staged_base,
            out_olean,
        })
    }

    fn apply_sanitized_env(&self, cmd: &mut Command, lean_bin: &Path, olean_dir: Option<&Path>) {
        apply_scrubbed_lean_env(cmd, lean_bin, &self.cwd, &self.home, &self.tmp, olean_dir);
    }
}

impl Drop for LeanSandbox {
    fn drop(&mut self) {
        for dir in [
            &self.cwd,
            &self.home,
            &self.src_snapshot,
            &self.build_stage,
            &self.staged_base,
            &self.out_olean,
            &self.root,
        ] {
            let _ = set_mode_checked(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

// ============================================================================
// GPU-HW-49B: Pure Safe Rust SHA-256 + Pinned Lean Binary & Anchor Verification
// ============================================================================

/// Pure safe Rust (`#![forbid(unsafe_code)]`, zero external deps) FIPS 180-4 SHA-256.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let compress = |state: &mut [u32; 8], block: &[u8; 64]| {
        let mut w = [0u32; 64];
        for (i, chunk) in block.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(hh);
    };

    let mut chunks = data.chunks_exact(64);
    for chunk in &mut chunks {
        let mut blk = [0u8; 64];
        blk.copy_from_slice(chunk);
        compress(&mut h, &blk);
    }

    let rem = chunks.remainder();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total_tail = if rem.len() + 1 + 8 <= 64 { 64 } else { 128 };
    tail[total_tail - 8..total_tail].copy_from_slice(&bit_len.to_be_bytes());
    let mut b0 = [0u8; 64];
    b0.copy_from_slice(&tail[0..64]);
    compress(&mut h, &b0);
    if total_tail == 128 {
        let mut b1 = [0u8; 64];
        b1.copy_from_slice(&tail[64..128]);
        compress(&mut h, &b1);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    bytes_to_hex(&sha256_bytes(data))
}

pub fn hash_file_sha256_hex(path: &Path) -> Result<String, PccElfError> {
    let bytes = fs::read(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed reading Lean executable `{}` for SHA-256 verification: {e}", path.display()),
        )
    })?;
    Ok(sha256_hex(&bytes))
}

pub fn normalize_hash_64_hex(raw: &str, flag_name: &str) -> Result<String, PccElfError> {
    let trimmed = raw.trim().to_ascii_lowercase();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(PccElfError::new(
            "E_USAGE",
            format!("invalid {flag_name} `{raw}` (expected 64 lowercase/uppercase hex characters)"),
        ));
    }
    Ok(trimmed)
}

/// Parses `--expected-olean-blake3 <ModA=hex,ModB=hex,...>` into a canonical map.
pub fn parse_expected_olean_blake3_csv(raw: &str) -> Result<BTreeMap<String, String>, PccElfError> {
    let mut map = BTreeMap::new();
    for entry in raw.split(',') {
        let item = entry.trim();
        if item.is_empty() {
            continue;
        }
        let Some((mod_name, hex)) = item.split_once('=') else {
            return Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "invalid --expected-olean-blake3 entry `{item}` (expected `<Module>=<64-hex>`)"
                ),
            ));
        };
        let m = mod_name.trim();
        if m.is_empty()
            || !m
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        {
            return Err(PccElfError::new(
                "E_USAGE",
                format!("invalid module name `{m}` in --expected-olean-blake3"),
            ));
        }
        let norm_hex = normalize_hash_64_hex(hex, "--expected-olean-blake3")?;
        map.insert(m.to_string(), norm_hex);
    }
    if map.is_empty() {
        return Err(PccElfError::new(
            "E_USAGE",
            "--expected-olean-blake3 requires at least one `<Module>=<64-hex>` pair",
        ));
    }
    Ok(map)
}

fn resolve_lean_executable_path(lean_bin: &Path) -> Result<PathBuf, PccElfError> {
    let has_separator = lean_bin.components().count() > 1 || lean_bin.is_absolute();
    if has_separator {
        if lean_bin.exists() {
            return Ok(lean_bin.to_path_buf());
        }
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("Lean executable `{}` does not exist", lean_bin.display()),
        ));
    }
    let path_env = std::env::var_os("PATH").unwrap_or_default();
    for dir in std::env::split_paths(&path_env) {
        let candidate = dir.join(lean_bin);
        if candidate.is_file() {
            return Ok(candidate);
        }
    }
    Err(PccElfError::new(
        "E_PCC_LEAN_UNAVAILABLE",
        format!(
            "Lean executable `{}` not found on PATH",
            lean_bin.display()
        ),
    ))
}

/// Verified Lean 4.35 toolchain closure: executable binary + sibling `../lib/lean/libleanshared.so`
/// + sibling `../lib/lean/libInit_shared.so` + `/nix/store/` path anchoring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLeanToolchain {
    pub lean_bin: PathBuf,
    pub lean_binary_sha256: String,
    pub libleanshared_path: Option<PathBuf>,
    pub libleanshared_sha256: String,
    pub libinit_shared_path: Option<PathBuf>,
    pub libinit_shared_sha256: String,
    pub nix_store_anchored: bool,
}

/// Verified pinned independent Lean kernel replay tools (`leanexport`, `nanoda_bin`,
/// `con-ron`, `leanchecker-paranoid`), all path-anchored inside immutable `/nix/store/`
/// and SHA-256 pinned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedIndependentKernelTools {
    pub leanexport_bin: PathBuf,
    pub leanexport_sha256: String,
    pub nanoda_bin: PathBuf,
    pub nanoda_sha256: String,
    pub con_ron_bin: PathBuf,
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_bin: PathBuf,
    pub leanchecker_paranoid_sha256: String,
}

fn sibling_lean_lib_path(lean_bin: &Path, filename: &str) -> Option<PathBuf> {
    lean_bin
        .parent()
        .and_then(|bin_dir| bin_dir.parent())
        .map(|prefix| prefix.join("lib").join("lean").join(filename))
}

fn sibling_libleanshared_path(lean_bin: &Path) -> Option<PathBuf> {
    sibling_lean_lib_path(lean_bin, "libleanshared.so")
}

fn sibling_libinit_shared_path(lean_bin: &Path) -> Option<PathBuf> {
    sibling_lean_lib_path(lean_bin, "libInit_shared.so")
}

/// Verifies that BOTH `path` itself AND its canonicalized target reside inside the immutable
/// read-only Nix store prefix (`expected_prefix`, e.g. `PINNED_LEAN_435_STORE_PREFIX` or `/nix/store/`).
/// Defeats Fable's relocation attack (copying or symlinking real `lean` + `libleanshared.so` into
/// a writable dir beside a forged prelude `Init.olean`) fail-closed with `E_PCC_LEAN_UNANCHORED_PATH`.
pub fn verify_nix_store_anchored_path(
    path: &Path,
    expected_prefix: &str,
    label: &str,
) -> Result<PathBuf, PccElfError> {
    let raw_str = path.to_string_lossy();
    if !raw_str.starts_with(expected_prefix) {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNANCHORED_PATH",
            format!(
                "refusing unanchored {label} path `{}` outside immutable Nix store prefix `{expected_prefix}` (defeats relocated prelude/toolchain attacks; pass --allow-unpinned-lean to opt out)",
                path.display()
            ),
        ));
    }
    let canon = fs::canonicalize(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNANCHORED_PATH",
            format!(
                "failed canonicalizing {label} path `{}` for Nix store anchoring: {e}",
                path.display()
            ),
        )
    })?;
    let canon_str = canon.to_string_lossy();
    if !canon_str.starts_with(expected_prefix) {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNANCHORED_PATH",
            format!(
                "refusing unanchored canonical {label} path `{}` (from `{}`) outside immutable Nix store prefix `{expected_prefix}`",
                canon.display(),
                path.display()
            ),
        ));
    }
    Ok(canon)
}

/// Resolves the `lean` executable, sibling `../lib/lean/libleanshared.so`, and sibling
/// `../lib/lean/libInit_shared.so` on disk, enforces SHA-256 pinning AND immutable `/nix/store/`
/// path anchoring BEFORE spawning `lean`:
/// - Rejects mismatched `lean` binary with `E_PCC_LEAN_BINARY_MISMATCH`.
/// - Rejects missing or mismatched `libleanshared.so` with `E_PCC_LIBLEANSHARED_MISMATCH`.
/// - Rejects any relocated copy or symlink outside immutable `/nix/store/` (even with matching
///   SHA-256!) with `E_PCC_LEAN_UNANCHORED_PATH` unless `--allow-unpinned-lean`.
/// - Rejects missing or mismatched sibling `libInit_shared.so` with `E_PCC_LIBINIT_SHARED_MISMATCH`.
pub fn resolve_and_verify_lean_toolchain(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
) -> Result<VerifiedLeanToolchain, PccElfError> {
    let resolved = resolve_lean_executable_path(lean_bin)?;
    let actual_sha256 = hash_file_sha256_hex(&resolved)?;
    let expected_opt: Option<String> = if let Some(explicit) = &trust.expected_lean_sha256 {
        Some(normalize_hash_64_hex(explicit, "--expected-lean-sha256")?)
    } else if !trust.allow_unpinned_lean {
        Some(PINNED_LEAN_435_BINARY_SHA256.to_string())
    } else {
        None
    };
    if let Some(expected) = expected_opt {
        if actual_sha256 != expected {
            return Err(PccElfError::new(
                "E_PCC_LEAN_BINARY_MISMATCH",
                format!(
                    "refusing unauthenticated Lean binary `{}`: SHA-256 {} != pinned expected {} (pass --expected-lean-sha256 or --allow-unpinned-lean to override)",
                    resolved.display(),
                    actual_sha256,
                    expected
                ),
            ));
        }
    }

    let using_pinned_435 = trust.expected_lean_sha256.is_none()
        || actual_sha256 == PINNED_LEAN_435_BINARY_SHA256;

    let expected_lib_opt: Option<String> = if let Some(explicit) = &trust.expected_libleanshared_sha256 {
        Some(normalize_hash_64_hex(
            explicit,
            "--expected-libleanshared-sha256",
        )?)
    } else if !trust.allow_unpinned_lean && using_pinned_435 {
        Some(PINNED_LIBLEANSHARED_435_SHA256.to_string())
    } else {
        None
    };

    // Collect sibling `../lib/lean/libleanshared.so` relative to both `resolved` and its canonical
    // target (if symlinked) so neither copied-binary nor symlink sibling swaps can slip past.
    let mut candidate_lib_paths: Vec<PathBuf> = Vec::new();
    if let Some(sib) = sibling_libleanshared_path(&resolved) {
        candidate_lib_paths.push(sib);
    }
    if let Ok(canon) = fs::canonicalize(&resolved) {
        if let Some(canon_sib) = sibling_libleanshared_path(&canon) {
            if !candidate_lib_paths.iter().any(|p| p == &canon_sib) {
                candidate_lib_paths.push(canon_sib);
            }
        }
    }

    let existing_libs: Vec<PathBuf> = candidate_lib_paths
        .iter()
        .filter(|p| p.exists())
        .cloned()
        .collect();

    let (libleanshared_path, libleanshared_sha256) = if let Some(expected_lib) = expected_lib_opt {
        if existing_libs.is_empty() {
            let searched = candidate_lib_paths
                .iter()
                .map(|p| p.display().to_string())
                .collect::<Vec<_>>()
                .join(", ");
            return Err(PccElfError::new(
                "E_PCC_LIBLEANSHARED_MISMATCH",
                format!(
                    "refusing Lean binary `{}`: sibling `../lib/lean/libleanshared.so` missing (searched: [{searched}]; expected SHA-256 {expected_lib})",
                    resolved.display()
                ),
            ));
        }
        let mut verified_sha = String::new();
        for lib_path in &existing_libs {
            let bytes = fs::read(lib_path).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LIBLEANSHARED_MISMATCH",
                    format!(
                        "failed reading sibling libleanshared.so `{}` for SHA-256 verification: {e}",
                        lib_path.display()
                    ),
                )
            })?;
            let actual_lib_sha = sha256_hex(&bytes);
            if actual_lib_sha != expected_lib {
                return Err(PccElfError::new(
                    "E_PCC_LIBLEANSHARED_MISMATCH",
                    format!(
                        "refusing unauthenticated sibling libleanshared.so `{}`: SHA-256 {} != pinned expected {} (pass --expected-libleanshared-sha256 or --allow-unpinned-lean to override)",
                        lib_path.display(),
                        actual_lib_sha,
                        expected_lib
                    ),
                ));
            }
            verified_sha = actual_lib_sha;
        }
        (existing_libs.into_iter().next(), verified_sha)
    } else if let Some(first_lib) = existing_libs.into_iter().next() {
        let sha = fs::read(&first_lib)
            .map(|b| sha256_hex(&b))
            .unwrap_or_default();
        (Some(first_lib), sha)
    } else {
        (None, String::new())
    };

    // Enforce immutable read-only `/nix/store/` path anchoring on BOTH `lean_bin` AND
    // `libleanshared.so` (closing Fable's relocation attack where real binaries with matching
    // SHA-256 are copied into a writable dir beside forged prelude `.olean`s!).
    let (final_lean_bin, final_lib_path, nix_store_anchored) = if !trust.allow_unpinned_lean {
        let required_prefix = if using_pinned_435 {
            PINNED_LEAN_435_STORE_PREFIX
        } else {
            "/nix/store/"
        };
        let anchored_lean =
            verify_nix_store_anchored_path(&resolved, required_prefix, "lean")?;
        let anchored_lib = match &libleanshared_path {
            Some(lp) => Some(verify_nix_store_anchored_path(
                lp,
                required_prefix,
                "libleanshared.so",
            )?),
            None => None,
        };
        (anchored_lean, anchored_lib, true)
    } else {
        (resolved, libleanshared_path, false)
    };

    // Also SHA-256-pin sibling `../lib/lean/libInit_shared.so` (full runtime shared closure).
    let (libinit_shared_path, libinit_shared_sha256) = if !trust.allow_unpinned_lean && using_pinned_435 {
        let Some(init_path) = sibling_libinit_shared_path(&final_lean_bin) else {
            return Err(PccElfError::new(
                "E_PCC_LIBINIT_SHARED_MISMATCH",
                format!(
                    "refusing Lean binary `{}`: unable to resolve sibling ../lib/lean/libInit_shared.so",
                    final_lean_bin.display()
                ),
            ));
        };
        if !init_path.exists() {
            return Err(PccElfError::new(
                "E_PCC_LIBINIT_SHARED_MISMATCH",
                format!(
                    "refusing Lean binary `{}`: sibling `{}` missing (expected SHA-256 {PINNED_LIBINIT_SHARED_435_SHA256})",
                    final_lean_bin.display(),
                    init_path.display()
                ),
            ));
        }
        let anchored_init = verify_nix_store_anchored_path(
            &init_path,
            PINNED_LEAN_435_STORE_PREFIX,
            "libInit_shared.so",
        )?;
        let init_bytes = fs::read(&anchored_init).map_err(|e| {
            PccElfError::new(
                "E_PCC_LIBINIT_SHARED_MISMATCH",
                format!(
                    "failed reading sibling libInit_shared.so `{}`: {e}",
                    anchored_init.display()
                ),
            )
        })?;
        let init_sha = sha256_hex(&init_bytes);
        if init_sha != PINNED_LIBINIT_SHARED_435_SHA256 {
            return Err(PccElfError::new(
                "E_PCC_LIBINIT_SHARED_MISMATCH",
                format!(
                    "refusing unauthenticated sibling libInit_shared.so `{}`: SHA-256 {init_sha} != pinned expected {PINNED_LIBINIT_SHARED_435_SHA256}",
                    anchored_init.display()
                ),
            ));
        }
        (Some(anchored_init), init_sha)
    } else if let Some(init_path) = sibling_libinit_shared_path(&final_lean_bin).filter(|p| p.exists()) {
        let sha = fs::read(&init_path)
            .map(|b| sha256_hex(&b))
            .unwrap_or_default();
        (Some(init_path), sha)
    } else {
        (None, String::new())
    };

    Ok(VerifiedLeanToolchain {
        lean_bin: final_lean_bin,
        lean_binary_sha256: actual_sha256,
        libleanshared_path: final_lib_path,
        libleanshared_sha256,
        libinit_shared_path,
        libinit_shared_sha256,
        nix_store_anchored,
    })
}

/// Resolves and cryptographically pins the independent Lean kernel replay suite
/// (`leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`) sibling to `lean_bin`,
/// enforcing `/nix/store/` path anchoring (`E_PCC_LEAN_UNANCHORED_PATH`) and exact SHA-256 digests
/// (`E_PCC_INDEPENDENT_KERNEL_FAILED`) before spawning any independent kernel binary.
pub fn resolve_and_verify_independent_kernel_tools(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    let bin_dir = lean_bin.parent().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "cannot resolve sibling independent kernel binaries from `{}`",
                lean_bin.display()
            ),
        )
    })?;

    let verify_tool =
        |name: &str, expected_sha: &str| -> Result<(PathBuf, String), PccElfError> {
            let p = bin_dir.join(name);
            if !p.is_file() {
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("missing required independent kernel tool `{}`", p.display()),
                ));
            }
            let bytes = fs::read(&p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("failed reading `{}` for SHA-256 verification: {e}", p.display()),
                )
            })?;
            let actual_sha = sha256_hex(&bytes);
            if !trust.allow_unpinned_lean {
                if actual_sha != expected_sha {
                    return Err(PccElfError::new(
                        "E_PCC_INDEPENDENT_KERNEL_FAILED",
                        format!(
                            "refusing unauthenticated `{name}` binary `{}`: SHA-256 {actual_sha} != pinned expected {expected_sha}",
                            p.display()
                        ),
                    ));
                }
                let anchored = verify_nix_store_anchored_path(
                    &p,
                    PINNED_LEAN_435_STORE_PREFIX,
                    name,
                )?;
                Ok((anchored, actual_sha))
            } else {
                Ok((p, actual_sha))
            }
        };

    let (leanexport_bin, leanexport_sha256) =
        verify_tool("leanexport", PINNED_LEANEXPORT_435_SHA256)?;
    let (nanoda_bin, nanoda_sha256) = verify_tool("nanoda_bin", PINNED_NANODA_435_SHA256)?;
    let (con_ron_bin, con_ron_sha256) = verify_tool("con-ron", PINNED_CON_RON_435_SHA256)?;
    let (leanchecker_paranoid_bin, leanchecker_paranoid_sha256) =
        verify_tool("leanchecker-paranoid", PINNED_LEANCHECKER_PARANOID_435_SHA256)?;

    Ok(VerifiedIndependentKernelTools {
        leanexport_bin,
        leanexport_sha256,
        nanoda_bin,
        nanoda_sha256,
        con_ron_bin,
        con_ron_sha256,
        leanchecker_paranoid_bin,
        leanchecker_paranoid_sha256,
    })
}

/// Resolves the actual `lean` executable file on disk, hashes its raw bytes (plus sibling
/// `../lib/lean/libleanshared.so`) with SHA-256, and enforces fail-closed pinning BEFORE spawning
/// `lean` (`E_PCC_LEAN_BINARY_MISMATCH` / `E_PCC_LIBLEANSHARED_MISMATCH`).
///
/// Defeats `PATH`-swapped fake `lean` scripts/binaries and sibling `libleanshared.so` hijacks.
pub fn resolve_and_verify_lean_binary(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
) -> Result<(PathBuf, String), PccElfError> {
    let tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    Ok((tc.lean_bin, tc.lean_binary_sha256))
}

// ============================================================================
// GPU-HW-48B: Shared Hardened Private 0700 BLAKE3 `.olean` Cache,
// Cryptographic Nonce, Carrier Grammar Sanitizer & TCB Disclosure Helpers
// ============================================================================

/// Candid Trusted Computing Base (TCB) disclosure embedded in every PCC JSON receipt.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TcbDisclosure {
    pub schema: String,
    pub lean_kernel: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub lean_binary_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libleanshared_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libinit_shared_sha256: String,
    #[serde(default)]
    pub nix_store_anchored: bool,
    pub source_closure_anchored: bool,
    pub olean_manifest_pinned: bool,
    pub bv_decide_native_checker: String,
    pub isa_semantics_model: String,
    pub rust_verifier_frontend: String,
    pub host_wx_execution_harness: String,
    pub olean_cache_trust_model: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<String>,
}

#[allow(clippy::too_many_arguments)]
pub fn build_mem_tcb_disclosure(
    lean_version: &str,
    lean_binary_sha256: &str,
    libleanshared_sha256: &str,
    libinit_shared_sha256: &str,
    nix_store_anchored: bool,
    source_closure_anchored: bool,
    olean_manifest_pinned: bool,
    cold_verify: bool,
    unbounded: bool,
    avx2_pure_kernel: bool,
    avx512_pure_kernel: bool,
    independent_kernel_verified: bool,
) -> TcbDisclosure {
    let pure_kernel = avx2_pure_kernel || avx512_pure_kernel;
    TcbDisclosure {
        schema: PCC_TCB_DISCLOSURE_SCHEMA.to_string(),
        lean_kernel: format!(
            "{lean_version} kernel typechecker (lean SHA-256 {lean_binary_sha256}, libleanshared.so SHA-256 {libleanshared_sha256}, libInit_shared.so SHA-256 {libinit_shared_sha256}, nix_store_anchored={nix_store_anchored}, scrubbed env)"
        ),
        lean_binary_sha256: lean_binary_sha256.to_string(),
        libleanshared_sha256: libleanshared_sha256.to_string(),
        libinit_shared_sha256: libinit_shared_sha256.to_string(),
        nix_store_anchored,
        source_closure_anchored,
        olean_manifest_pinned,
        bv_decide_native_checker: if pure_kernel {
            "NONE (100% pure Lean 4.35 kernel proofs ONLY: [propext, Classical.choice, Quot.sound], ZERO bv_decide/ofReduceBool native axioms!)".to_string()
        } else if unbounded {
            "Lean 4.35 ofReduceBool native LRAT proof checker + Lean C/LLVM native codegen for consumer-theorem bv_decide ONLY (ZERO library native axioms allowed)".to_string()
        } else {
            "Lean 4.35 ofReduceBool native LRAT proof checker + Lean C/LLVM native codegen for bv_decide (audited strictly against exact enumerated theorem and library axioms)".to_string()
        },
        isa_semantics_model: if avx512_pure_kernel {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv + X86_64Avx2Sem 512-bit ZMM AVX-512BW + k-mask + POPCNT full-u8 (0..255) decoder, ISA semantics, and pure-kernel arbitrary-n nibble-LUT BTV tactic (silicon-fuzzed against host Zen 5 CPU)".to_string()
        } else if avx2_pure_kernel {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv + X86_64Avx2Sem 256-bit YMM AVX2 + POPCNT decoder, ISA semantics, and pure-kernel arbitrary-n nibble-LUT BTV tactic (silicon-fuzzed against host Zen 5 CPU)".to_string()
        } else if unbounded {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv x86_64 decoder, ISA semantics, and arbitrary-n inductive loop-invariant soundness lemmas (silicon-fuzzed against host x86_64 CPU)".to_string()
        } else {
            "NobleMemSem + X86_64MemSem x86_64 decoder and ISA semantics (silicon-fuzzed against host x86_64 CPU)".to_string()
        },
        rust_verifier_frontend: "Pure safe Rust (#![forbid(unsafe_code)]) pcc_mem.rs + pcc_elf.rs loader-view ELF64 parser, strict carrier grammar sanitizer, SSA parser, immutable /nix/store/ path-anchored lean + libleanshared.so + libInit_shared.so + leanexport + nanoda_bin + leanchecker-paranoid SHA-256 pinning, env_clear() child scrubbing, unified BLAKE3 text hash domain, and nonce-bound Lean audit verifier".to_string(),
        host_wx_execution_harness: "Zero-dlopen post-mprotect(RX) reusable opaque checked handle (CPUID+XGETBV -> mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX) -> BLAKE3 directly on finalized RX page -> live hardware rsp/scope/disjointness checked invoke)".to_string(),
        olean_cache_trust_model: if cold_verify {
            "--cold-verify: zero pre-existing .olean reuse; compiled fresh inside ephemeral 0700 directory".to_string()
        } else if olean_manifest_pinned {
            "Private 0700 user-owned directory with atomic publication, per-file BLAKE3 manifest authentication, AND pinned external/compiled-in .olean BLAKE3 verification (fail-closed E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED / E_PCC_OLEAN_CACHE_TAMPERED)".to_string()
        } else {
            "Private 0700 user-owned directory ($NOBLE_PCC_CACHE_DIR -> $XDG_CACHE_HOME/noble-pcc-olean -> $HOME/.cache/noble-pcc-olean) with atomic publication and mandatory per-file BLAKE3 manifest authentication (fail-closed E_PCC_OLEAN_CACHE_TAMPERED on mismatch)".to_string()
        },
        independent_kernel_recheck: if independent_kernel_verified {
            Some("Verified by independent third-party Rust Lean 4 kernel (`leanexport` -> `nanoda_bin` with permitted_axioms=[propext,Classical.choice,Quot.sound] & unpermitted_axiom_hard_error=true) AND `leanchecker-paranoid --fresh`".to_string())
        } else {
            None
        },
    }
}

/// Cryptographic manifest pinning every cached `.olean` file inside a private `0700` directory.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct OleanCacheManifest {
    pub schema: String,
    pub lean_version: String,
    #[serde(default)]
    pub lean_binary_sha256: String,
    pub source_blake3_closure: String,
    pub module_olean_blake3: BTreeMap<String, String>,
}

/// Verified `.olean` bundle handle; holds in-memory `VerifiedOleanBytes` (ZERO re-read from
/// external cache directories!) and stages ONLY explicitly enumerated modules into a private
/// `0o500` `staged_base/` directory for Lean / `leanchecker-paranoid` / `leanexport` imports.
#[derive(Debug)]
pub struct AuthenticatedOleanDir {
    pub path: PathBuf,
    pub cache_mode: &'static str,
    pub module_olean_blake3: BTreeMap<String, String>,
    pub verified_oleans: BTreeMap<String, crate::pcc_linked::VerifiedOleanBytes>,
    pub manifest_pinned: bool,
    /// `true` iff every base `.olean` was either cold-compiled directly from the pinned
    /// in-memory `src_snapshot/` OR authenticated on warm hit against complete explicit
    /// per-module `--require-pinned-oleans --expected-olean-blake3` digests.
    pub base_oleans_authenticated: bool,
    ephemeral_cleanup: Option<PathBuf>,
}

impl AuthenticatedOleanDir {
    /// Stage ONLY the explicitly enumerated `ordered_modules` from in-memory `VerifiedOleanBytes`
    /// into a private `0o500` directory (`0o400` files) — NEVER placing raw cache directories on
    /// `LEAN_PATH` and NEVER re-reading external `.olean` files from disk!
    pub fn stage_into_private_dir(
        &self,
        ordered_modules: &[&str],
        staged_base_dir: &Path,
    ) -> Result<(), PccElfError> {
        set_mode_checked(staged_base_dir, 0o700)?;
        for &mod_name in ordered_modules {
            let verified = self.verified_oleans.get(mod_name).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!("verified `.olean` bundle missing required module `{mod_name}`"),
                )
            })?;
            let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
            fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed staging verified `{mod_name}.olean`: {e}"),
                )
            })?;
            set_mode_checked(&staged_path, 0o400)?;
        }
        set_mode_checked(staged_base_dir, 0o500)?;
        Ok(())
    }
}

impl Drop for AuthenticatedOleanDir {
    fn drop(&mut self) {
        if let Some(dir) = &self.ephemeral_cleanup {
            let _ = set_mode_checked(dir, 0o700);
            let _ = fs::remove_dir_all(dir);
        }
    }
}

/// Returns the current process effective UID using pure safe Rust (`#![forbid(unsafe_code)]`).
#[cfg(unix)]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                let mut parts = rest.split_whitespace();
                let _real = parts.next();
                if let Some(euid_str) = parts.next() {
                    if let Ok(euid) = euid_str.parse::<u32>() {
                        return Ok(euid);
                    }
                }
            }
        }
    }
    fs::metadata("/proc/self")
        .map(|m| m.uid())
        .map_err(|e| {
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("unable to determine current effective UID: {e}"),
            )
        })
}

#[cfg(not(unix))]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
    Ok(0)
}

/// Generates a fresh 128-bit cryptographic random hex nonce (32 lowercase hex chars)
/// by reading 16 bytes from `/dev/urandom` in pure safe Rust.
pub fn generate_audit_nonce_hex() -> Result<String, PccElfError> {
    let mut raw = [0u8; 16];
    let mut f = fs::File::open("/dev/urandom").map_err(|e| {
        PccElfError::new(
            "E_PCC_ENTROPY_UNAVAILABLE",
            format!("failed opening /dev/urandom for audit nonce: {e}"),
        )
    })?;
    f.read_exact(&mut raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_ENTROPY_UNAVAILABLE",
            format!("failed reading 16 bytes from /dev/urandom: {e}"),
        )
    })?;
    let mut hex = String::with_capacity(32);
    for b in raw {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    Ok(hex)
}

/// Exclusively creates a brand-new private `0o700` sandbox directory using `DirBuilder::create`
/// (NEVER `create_dir_all`, NEVER ignores `AlreadyExists`!).
///
/// Fails closed if `dir` already exists (directory, file, or symlink) or if `0o700` permissions
/// cannot be enforced via `set_mode_checked`.
pub(crate) fn create_exclusive_private_sandbox_dir(dir: &Path) -> Result<(), PccElfError> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(dir).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "refusing pre-existing path/symlink while exclusively creating private 0700 sandbox dir {}: {e}",
                    dir.display()
                ),
            )
        } else {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed exclusively creating private 0700 sandbox dir {}: {e}",
                    dir.display()
                ),
            )
        }
    })?;
    if let Err(err) = set_mode_checked(dir, 0o700) {
        let _ = fs::remove_dir(dir);
        return Err(err);
    }
    Ok(())
}

/// Creates a brand-new exclusive private `0o700` sandbox root under `parent` using a unique
/// `PID + nanos + atomic seq` nonce. Retries ONLY by generating a fresh unique name on collision;
/// NEVER reuses an existing directory or symlink.
pub(crate) fn create_unique_private_sandbox_root(
    parent: &Path,
    prefix: &str,
) -> Result<PathBuf, PccElfError> {
    let pid = std::process::id();
    for _ in 0..16 {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!("{prefix}_{pid}_{nanos}_{seq}"));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        match builder.create(&candidate) {
            Ok(()) => {
                if let Err(err) = set_mode_checked(&candidate, 0o700) {
                    let _ = fs::remove_dir(&candidate);
                    return Err(err);
                }
                return Ok(candidate);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed exclusively creating private 0700 sandbox root {}: {e}",
                        candidate.display()
                    ),
                ));
            }
        }
    }
    Err(PccElfError::new(
        "E_PCC_TEMP_IO",
        format!(
            "exhausted unique nonce attempts creating exclusive private 0700 sandbox root under {}",
            parent.display()
        ),
    ))
}

/// Ensures a persistent external cache directory exists (allowing concurrent `AlreadyExists`
/// races strictly for external cache roots; the caller MUST immediately verify ownership,
/// non-symlink type, and `0o700` permissions via `verify_private_cache_dir`).
/// NEVER use this for private build/consumer sandboxes!
fn ensure_existing_cache_dir(dir: &Path) -> Result<(), PccElfError> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    match builder.create(dir) {
        Ok(()) => {
            set_mode_checked(dir, 0o700)?;
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
        Err(e) => Err(PccElfError::new(
            "E_PCC_CACHE_IO",
            format!("failed creating private 0700 cache dir {}: {e}", dir.display()),
        )),
    }
}

/// Verifies `path` is a real directory (NEVER a symlink), owned by `expected_uid`,
/// with `mode & 0o077 == 0` (`0700` or stricter).
pub fn verify_private_cache_dir(path: &Path, expected_uid: u32) -> Result<(), PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_CACHE_IO",
            format!("failed inspecting cache directory {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_SYMLINK_FORBIDDEN",
            format!(
                "refusing symlinked PCC `.olean` cache directory: {}",
                path.display()
            ),
        ));
    }
    if !meta.is_dir() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_INSECURE_PERMS",
            format!(
                "PCC `.olean` cache path is not a regular directory: {}",
                path.display()
            ),
        ));
    }
    #[cfg(unix)]
    {
        if meta.uid() != expected_uid {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "PCC `.olean` cache directory {} owned by uid {} (expected current uid {expected_uid})",
                    path.display(),
                    meta.uid()
                ),
            ));
        }
        let mode = meta.mode() & 0o7777;
        if (mode & 0o077) != 0 {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "PCC `.olean` cache directory {} has insecure mode {:04o} (must satisfy mode & 0o077 == 0, e.g. 0700)",
                    path.display(),
                    mode
                ),
            ));
        }
    }
    Ok(())
}

/// Verifies `path` is a regular file (NEVER a symlink), owned by `expected_uid`,
/// with `mode & 0o022 == 0` (not group- or world-writable).
pub fn verify_private_cache_file(path: &Path, expected_uid: u32) -> Result<(), PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("missing or unreadable cached file {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_SYMLINK_FORBIDDEN",
            format!("refusing symlinked PCC `.olean` cache file: {}", path.display()),
        ));
    }
    if !meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("cached `.olean` entry is not a regular file: {}", path.display()),
        ));
    }
    #[cfg(unix)]
    {
        if meta.uid() != expected_uid {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "cached `.olean` file {} owned by uid {} (expected current uid {expected_uid})",
                    path.display(),
                    meta.uid()
                ),
            ));
        }
        let mode = meta.mode() & 0o7777;
        if (mode & 0o022) != 0 {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "cached `.olean` file {} has insecure writable mode {:04o} (must satisfy mode & 0o022 == 0)",
                    path.display(),
                    mode
                ),
            ));
        }
    }
    Ok(())
}

/// Resolves the private `0700` user-owned `.olean` cache root (NEVER `/tmp`!).
///
/// Priority:
/// 1. `$NOBLE_PCC_CACHE_DIR` (if set and non-empty; verified `0700`, `uid == euid`, not symlink!)
/// 2. `$XDG_CACHE_HOME/noble-pcc-olean`
/// 3. `$HOME/.cache/noble-pcc-olean`
pub fn resolve_private_olean_cache_root() -> Result<PathBuf, PccElfError> {
    let uid = current_effective_uid()?;
    let root = if let Some(explicit) = std::env::var_os("NOBLE_PCC_CACHE_DIR")
        .filter(|v| !v.is_empty())
    {
        PathBuf::from(explicit)
    } else if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(xdg).join("noble-pcc-olean")
    } else if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(home).join(".cache").join("noble-pcc-olean")
    } else {
        return Err(PccElfError::new(
            "E_PCC_CACHE_IO",
            "cannot resolve private 0700 .olean cache dir: set NOBLE_PCC_CACHE_DIR, XDG_CACHE_HOME, or HOME (shared /tmp cache is forbidden)",
        ));
    };

    match fs::symlink_metadata(&root) {
        Ok(_) => {
            // Existing directory: NEVER silently chmod; fail closed on symlink or bad perms!
            verify_private_cache_dir(&root, uid)?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if let Some(parent) = root.parent() {
                if !parent.as_os_str().is_empty() && !parent.exists() {
                    fs::create_dir_all(parent).map_err(|ce| {
                        PccElfError::new(
                            "E_PCC_CACHE_IO",
                            format!(
                                "failed creating parent dir {} for private .olean cache: {ce}",
                                parent.display()
                            ),
                        )
                    })?;
                }
            }
            ensure_existing_cache_dir(&root)?;
            verify_private_cache_dir(&root, uid)?;
        }
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed inspecting cache root {}: {e}", root.display()),
            ));
        }
    }

    Ok(root)
}

struct VerifyOleanEntryParams<'a> {
    entry_dir: &'a Path,
    expected_uid: u32,
    expected_lean_version: &'a str,
    expected_lean_binary_sha256: &'a str,
    expected_source_closure: &'a str,
    modules: &'a [(&'a str, PathBuf)],
    expected_olean_blake3: &'a BTreeMap<String, String>,
    require_pinned_oleans: bool,
}

/// Cryptographically authenticates every `.olean` in `entry_dir` against `manifest.json`
/// (and optional external/compiled-in `expected_olean_blake3` pins) via BLAKE3 +
/// `symlink_metadata` ownership/permission checks.
///
/// Fails closed with:
/// - `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED` when `expected_olean_blake3` is supplied (or
///   `require_pinned_oleans` is set) and `manifest.json` omits or disagrees with a pinned
///   `.olean` hash (defeating a same-UID attacker who co-edits BOTH `.olean` AND `manifest.json`!)
/// - `E_PCC_OLEAN_CACHE_TAMPERED` on any file/manifest mismatch (never silently rebuilds!).
#[allow(clippy::too_many_arguments)]
pub fn verify_authenticated_olean_entry(
    entry_dir: &Path,
    expected_uid: u32,
    expected_lean_version: &str,
    expected_lean_binary_sha256: &str,
    expected_source_closure: &str,
    modules: &[(&str, PathBuf)],
    expected_olean_blake3: &BTreeMap<String, String>,
    require_pinned_oleans: bool,
) -> Result<BTreeMap<String, String>, PccElfError> {
    let verified = verify_authenticated_olean_entry_into_verified_bytes(&VerifyOleanEntryParams {
        entry_dir,
        expected_uid,
        expected_lean_version,
        expected_lean_binary_sha256,
        expected_source_closure,
        modules,
        expected_olean_blake3,
        require_pinned_oleans,
    })?;
    Ok(verified
        .into_iter()
        .map(|(m, v)| (m, v.blake3().to_string()))
        .collect())
}

/// Same authentication as `verify_authenticated_olean_entry`, reading each `.olean` file ONCE
/// into memory and wrapping its authenticated bytes in `VerifiedOleanBytes` (zero TOCTOU).
fn verify_authenticated_olean_entry_into_verified_bytes(
    params: &VerifyOleanEntryParams<'_>,
) -> Result<BTreeMap<String, crate::pcc_linked::VerifiedOleanBytes>, PccElfError> {
    let VerifyOleanEntryParams {
        entry_dir,
        expected_uid,
        expected_lean_version,
        expected_lean_binary_sha256,
        expected_source_closure,
        modules,
        expected_olean_blake3,
        require_pinned_oleans,
    } = *params;
    verify_private_cache_dir(entry_dir, expected_uid)?;

    if require_pinned_oleans && expected_olean_blake3.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required, but no expected .olean BLAKE3 pins were supplied",
        ));
    }

    let manifest_path = entry_dir.join("manifest.json");
    if fs::symlink_metadata(&manifest_path).is_err() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "missing cryptographic `.olean` cache manifest at {}",
                manifest_path.display()
            ),
        ));
    }
    verify_private_cache_file(&manifest_path, expected_uid)?;

    let manifest_raw = fs::read_to_string(&manifest_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "failed reading `.olean` cache manifest {}: {e}",
                manifest_path.display()
            ),
        )
    })?;
    let manifest: OleanCacheManifest = serde_json::from_str(&manifest_raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "corrupt `.olean` cache manifest JSON at {}: {e}",
                manifest_path.display()
            ),
        )
    })?;

    if manifest.schema != PCC_OLEAN_MANIFEST_SCHEMA
        || manifest.lean_version != expected_lean_version
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.source_blake3_closure != expected_source_closure
        || manifest.module_olean_blake3.len() != modules.len()
    {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "`.olean` cache manifest at {} failed metadata/version/binary/closure authentication",
                manifest_path.display()
            ),
        ));
    }

    let has_pins = !expected_olean_blake3.is_empty();
    let mut verified_map: BTreeMap<String, crate::pcc_linked::VerifiedOleanBytes> = BTreeMap::new();

    for (mod_name, _) in modules {
        let Some(manifest_hash) = manifest.module_olean_blake3.get(*mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "`.olean` cache manifest missing BLAKE3 digest for module `{mod_name}`"
                ),
            ));
        };
        if has_pins {
            let Some(pinned_hash) = expected_olean_blake3.get(*mod_name) else {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                    format!(
                        "pinned `.olean` table missing expected BLAKE3 for module `{mod_name}`"
                    ),
                ));
            };
            if manifest_hash != pinned_hash {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                    format!(
                        "`.olean` cache manifest digest for `{mod_name}` ({manifest_hash}) disagrees with pinned expected digest ({pinned_hash}); rejecting forged/unauthenticated manifest"
                    ),
                ));
            }
        }
        let olean_path = entry_dir.join(format!("{mod_name}.olean"));
        verify_private_cache_file(&olean_path, expected_uid)?;
        let bytes = fs::read(&olean_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("failed reading cached `{mod_name}.olean`: {e}"),
            )
        })?;
        let verified = crate::pcc_linked::VerifiedOleanBytes::from_authenticated_bytes(
            bytes,
            manifest_hash,
            "E_PCC_OLEAN_CACHE_TAMPERED",
            &format!("cached `{mod_name}.olean` BLAKE3 mismatch vs manifest"),
        )?;
        if let Some(pinned_hash) = expected_olean_blake3.get(*mod_name) {
            if verified.blake3() != pinned_hash {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!(
                        "cached `{mod_name}.olean` BLAKE3 mismatch vs pinned digest (pinned {pinned_hash}, got {})",
                        verified.blake3()
                    ),
                ));
            }
        }
        verified_map.insert((*mod_name).to_string(), verified);
    }

    Ok(verified_map)
}

/// Request parameters for `ensure_authenticated_oleans` (R14 P1 #1 zero-TOCTOU).
pub struct EnsureOleansRequest<'a> {
    pub cache_prefix: &'a str,
    pub modules: &'a [(&'a str, PathBuf)],
    /// In-memory `.lean` source bytes read ONCE by the caller (from which `source_blake3_closure`
    /// was computed). Cold compilation materializes strictly from these bytes into a private
    /// `0o500`/`0o400` `src_snapshot/` directory and NEVER re-opens external disk `.lean` paths.
    pub module_sources: &'a BTreeMap<String, Vec<u8>>,
    pub lean_bin: &'a Path,
    pub lean_version: &'a str,
    pub lean_binary_sha256: &'a str,
    pub source_blake3_closure: &'a str,
    pub expected_olean_blake3: &'a BTreeMap<String, String>,
    pub require_pinned_oleans: bool,
    pub allow_unpinned_base_cache: bool,
    pub cold_verify: bool,
    pub compile_timeout_ms: u64,
}

/// Compiles and cryptographically authenticates an ordered list of Lean modules using the
/// zero-TOCTOU snapshot pattern (R14 P1 #1):
/// - Materializes `module_sources` into a private `0o500`/`0o400` `src_snapshot/` dir and compiles
///   strictly with `-R <src_snapshot>` inside private `sandbox.build_stage`.
/// - Hashes cold-compiled `.olean` bytes into `VerifiedOleanBytes` BEFORE publishing copies to
///   any external cache via `write_unique_exclusive_tmp` (`create_new(true)`).
/// - On warm hit, requires complete explicit per-module `--require-pinned-oleans --expected-olean-blake3`
///   pins to earn `base_oleans_authenticated = true`; unpinned warm reuse fails closed pre-elaboration
///   (`E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN`) unless `allow_unpinned_base_cache` is passed (which
///   sets `base_oleans_authenticated = false`, downgrading `trust_model` to `"unpinned-dev"`).
pub fn ensure_authenticated_oleans(
    req: &EnsureOleansRequest<'_>,
) -> Result<AuthenticatedOleanDir, PccElfError> {
    let EnsureOleansRequest {
        cache_prefix,
        modules,
        module_sources,
        lean_bin,
        lean_version,
        lean_binary_sha256,
        source_blake3_closure,
        expected_olean_blake3,
        require_pinned_oleans,
        allow_unpinned_base_cache,
        cold_verify,
        compile_timeout_ms,
    } = *req;
    for (mod_name, _) in modules {
        if !module_sources.contains_key(*mod_name) {
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory source snapshot missing required module `{mod_name}`"),
            ));
        }
    }
    if module_sources.len() != modules.len() {
        return Err(PccElfError::new(
            "E_PCC_SOURCE_CLOSURE_MISMATCH",
            format!(
                "in-memory source snapshot has {} modules, expected {} enumerated modules",
                module_sources.len(),
                modules.len()
            ),
        ));
    }

    let uid = current_effective_uid()?;
    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let nonce = generate_audit_nonce_hex()?;
    let all_modules_externally_pinned = require_pinned_oleans
        && !modules.is_empty()
        && modules
            .iter()
            .all(|(m, _)| expected_olean_blake3.contains_key(*m));
    let manifest_pinned = !expected_olean_blake3.is_empty();

    // Compile strictly from the in-memory `module_sources` snapshot materialized into private
    // `0o500`/`0o400` `sandbox.src_snapshot/`, producing `VerifiedOleanBytes` inside private
    // `sandbox.build_stage` BEFORE any external cache publication!
    let compile_from_snapshot =
        || -> Result<BTreeMap<String, crate::pcc_linked::VerifiedOleanBytes>, PccElfError> {
            let sandbox = LeanSandbox::create("olean")?;
            set_mode_checked(&sandbox.src_snapshot, 0o700)?;
            for (mod_name, _) in modules {
                let src_bytes = module_sources.get(*mod_name).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_PROOF_LIB_MISSING",
                        format!("in-memory source snapshot missing `{mod_name}`"),
                    )
                })?;
                let snap_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
                fs::write(&snap_path, src_bytes).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed writing source snapshot `{mod_name}.lean`: {e}"),
                    )
                })?;
                set_mode_checked(&snap_path, 0o400)?;
            }
            set_mode_checked(&sandbox.src_snapshot, 0o500)?;

            let mut verified_map: BTreeMap<String, crate::pcc_linked::VerifiedOleanBytes> =
                BTreeMap::new();
            for (mod_name, _) in modules {
                let snap_src = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
                let private_tmp_olean = sandbox.build_stage.join(format!(
                    ".{mod_name}.olean.compile.{pid}.{}",
                    TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
                ));
                let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
                let mut cmd = Command::new(lean_bin);
                cmd.arg("-R")
                    .arg(&sandbox.src_snapshot)
                    .arg("-o")
                    .arg(&private_tmp_olean)
                    .arg(&snap_src);
                apply_scrubbed_lean_env_with_paths(
                    &mut cmd,
                    lean_bin,
                    &sandbox.cwd,
                    &sandbox.home,
                    &sandbox.tmp,
                    &[sandbox.build_stage.as_path()],
                );

                let out = run_command_with_timeout(cmd, compile_timeout_ms, mod_name)?;
                if !out.success || out.exit_code != Some(0) {
                    let _ = fs::remove_file(&private_tmp_olean);
                    let combined = format!("{}{}", out.stdout, out.stderr);
                    return Err(PccElfError::new(
                        "E_PCC_PROOF_LIB_COMPILE",
                        format!("failed compiling {mod_name}.lean from src_snapshot with pinned Lean: {combined}"),
                    ));
                }
                let verified =
                    crate::pcc_linked::VerifiedOleanBytes::from_private_sandbox_build(
                        &private_tmp_olean,
                    )?;
                if let Some(expected_hash) = expected_olean_blake3.get(*mod_name) {
                    if verified.blake3() != expected_hash {
                        let _ = fs::remove_file(&private_tmp_olean);
                        return Err(PccElfError::new(
                            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                            format!(
                                "cold-built `{mod_name}.olean` BLAKE3 ({}) disagrees with pinned expected BLAKE3 ({expected_hash})",
                                verified.blake3()
                            ),
                        ));
                    }
                }
                fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
                    let _ = fs::remove_file(&private_tmp_olean);
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging compiled dependency `{mod_name}.olean`: {e}"),
                    )
                })?;
                set_mode_checked(&build_stage_olean, 0o400)?;
                verified_map.insert((*mod_name).to_string(), verified);
            }
            Ok(verified_map)
        };

    if cold_verify {
        let verified_oleans = compile_from_snapshot()?;
        let module_olean_blake3 = verified_oleans
            .iter()
            .map(|(m, v)| (m.clone(), v.blake3().to_string()))
            .collect();
        return Ok(AuthenticatedOleanDir {
            path: PathBuf::new(),
            cache_mode: "cold_ephemeral",
            module_olean_blake3,
            verified_oleans,
            manifest_pinned,
            base_oleans_authenticated: true,
            ephemeral_cleanup: None,
        });
    }

    let cache_root = resolve_private_olean_cache_root()?;
    let mut key_buf = Vec::new();
    key_buf.extend_from_slice(lean_version.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(lean_binary_sha256.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(cache_prefix.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(source_blake3_closure.as_bytes());
    let key = blake3_domain("noble-pcc-olean-cache/v4", &key_buf);
    let entry_dir = cache_root.join(format!("{cache_prefix}-{}", &key[..24]));

    match fs::symlink_metadata(&entry_dir) {
        Ok(_) => {
            if !all_modules_externally_pinned && !allow_unpinned_base_cache {
                return Err(PccElfError::new(
                    "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                    format!(
                        "refusing unpinned warm .olean cache `{}` pre-elaboration (missing complete --require-pinned-oleans --expected-olean-blake3 pins); pass --cold-verify for a clean cold build from pinned src_snapshot, supply complete per-module pins, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                        entry_dir.display()
                    ),
                ));
            }
            let verified_oleans = verify_authenticated_olean_entry_into_verified_bytes(
                &VerifyOleanEntryParams {
                    entry_dir: &entry_dir,
                    expected_uid: uid,
                    expected_lean_version: lean_version,
                    expected_lean_binary_sha256: lean_binary_sha256,
                    expected_source_closure: source_blake3_closure,
                    modules,
                    expected_olean_blake3,
                    require_pinned_oleans,
                },
            )?;
            let module_olean_blake3 = verified_oleans
                .iter()
                .map(|(m, v)| (m.clone(), v.blake3().to_string()))
                .collect();
            return Ok(AuthenticatedOleanDir {
                path: entry_dir,
                cache_mode: if all_modules_externally_pinned {
                    "private_0700_pinned_blake3_authenticated"
                } else {
                    "private_0700_unpinned_diag_warm"
                },
                module_olean_blake3,
                verified_oleans,
                manifest_pinned,
                base_oleans_authenticated: all_modules_externally_pinned,
                ephemeral_cleanup: None,
            });
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!(
                    "failed inspecting .olean cache entry {}: {e}",
                    entry_dir.display()
                ),
            ));
        }
    }

    // Cold cache miss: compile in private `sandbox.build_stage` from `0o500`/`0o400` `src_snapshot/`
    // into `VerifiedOleanBytes` FIRST, then publish copies via `write_unique_exclusive_tmp`
    // (`create_new(true)`) into `staging_dir` and atomically rename into `entry_dir` — NEVER
    // re-reading from `entry_dir`!
    let verified_oleans = compile_from_snapshot()?;
    let module_olean_blake3: BTreeMap<String, String> = verified_oleans
        .iter()
        .map(|(m, v)| (m.clone(), v.blake3().to_string()))
        .collect();

    let staging_dir = cache_root.join(format!(
        ".staging-{cache_prefix}-{pid}-{seq}-{}",
        &nonce[..12]
    ));
    create_exclusive_private_sandbox_dir(&staging_dir)?;
    verify_private_cache_dir(&staging_dir, uid)?;

    let publish_res: Result<(), PccElfError> = (|| {
        for (mod_name, _) in modules {
            let verified = verified_oleans.get(*mod_name).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_CACHE_IO",
                    format!("missing verified `{mod_name}.olean` for cache publication"),
                )
            })?;
            let tmp_path = crate::pcc_store_world::write_unique_exclusive_tmp(
                &staging_dir,
                &format!("{mod_name}.olean"),
                verified.as_bytes(),
            )?;
            let dst_path = staging_dir.join(format!("{mod_name}.olean"));
            fs::rename(&tmp_path, &dst_path).map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                PccElfError::new(
                    "E_PCC_CACHE_IO",
                    format!("failed moving staged `{mod_name}.olean` into place: {e}"),
                )
            })?;
            set_mode_checked(&dst_path, 0o600)?;
        }
        let manifest = OleanCacheManifest {
            schema: PCC_OLEAN_MANIFEST_SCHEMA.to_string(),
            lean_version: lean_version.to_string(),
            lean_binary_sha256: lean_binary_sha256.to_string(),
            source_blake3_closure: source_blake3_closure.to_string(),
            module_olean_blake3: module_olean_blake3.clone(),
        };
        let manifest_bytes = serde_json::to_vec_pretty(&manifest).map_err(|e| {
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed serializing .olean cache manifest: {e}"),
            )
        })?;
        let tmp_manifest = crate::pcc_store_world::write_unique_exclusive_tmp(
            &staging_dir,
            "manifest.json",
            &manifest_bytes,
        )?;
        let manifest_path = staging_dir.join("manifest.json");
        fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_manifest);
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed moving staged manifest.json into place: {e}"),
            )
        })?;
        set_mode_checked(&manifest_path, 0o600)?;
        Ok(())
    })();

    if let Err(e) = publish_res {
        let _ = fs::remove_dir_all(&staging_dir);
        return Err(e);
    }

    if let Err(rename_err) = fs::rename(&staging_dir, &entry_dir) {
        let _ = fs::remove_dir_all(&staging_dir);
        if fs::symlink_metadata(&entry_dir).is_err() {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!(
                    "failed atomically publishing .olean cache entry {}: {rename_err}",
                    entry_dir.display()
                ),
            ));
        }
    }

    Ok(AuthenticatedOleanDir {
        path: entry_dir,
        cache_mode: if all_modules_externally_pinned {
            "private_0700_pinned_blake3_authenticated"
        } else {
            "private_0700_cold_built_from_snapshot"
        },
        module_olean_blake3,
        verified_oleans,
        manifest_pinned,
        base_oleans_authenticated: true,
        ephemeral_cleanup: None,
    })
}

/// Validates strict carrier grammar for function names (`^[A-Za-z_][A-Za-z0-9_]{0,63}$`).
/// Validates strict lowercase hex byte string (`^([0-9a-f]{2}){1,MAX_PCC_TEXT_BYTES}$`).
pub fn validate_carrier_hex_bytes(hex: &str, max_bytes: usize) -> Result<(), PccElfError> {
    if hex.is_empty() || !hex.len().is_multiple_of(2) || (hex.len() / 2) > max_bytes {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid carrier hex bytes length {} (must be non-empty even hex up to {} bytes)",
                hex.len(),
                max_bytes
            ),
        ));
    }
    if !hex
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "invalid carrier hex bytes: must contain only lowercase [0-9a-f] digits",
        ));
    }
    Ok(())
}

fn query_lean_version(lean_bin: &Path) -> Result<String, PccElfError> {
    let sandbox = LeanSandbox::create("ver")?;
    let mut cmd = Command::new(lean_bin);
    cmd.arg("--version");
    sandbox.apply_sanitized_env(&mut cmd, lean_bin, None);
    let out = run_command_with_timeout(cmd, LEAN_VERSION_TIMEOUT_MS, "lean --version")?;
    if !out.success || out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!(
                "`{}` --version exited with status {:?}",
                lean_bin.display(),
                out.exit_code
            ),
        ));
    }
    let ver = out.stdout.trim().to_string();
    if ver.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            "empty output from `lean --version`",
        ));
    }
    Ok(ver)
}

struct ScalarOleansRequest<'a> {
    proof_dir: &'a Path,
    module_sources: &'a BTreeMap<String, Vec<u8>>,
    lean_bin: &'a Path,
    lean_version: &'a str,
    lean_binary_sha256: &'a str,
    semantics_blake3: &'a str,
    cold_verify: bool,
    trust: &'a LeanTrustOptions,
}

/// Compiles `NobleSsaSem.lean` and `X86_64Sem.lean` from the in-memory `module_sources` snapshot
/// into a private `0700` BLAKE3-authenticated `.olean` cache keyed by
/// `blake3(lean_version || lean_binary_sha256 || semantics_blake3)` (never `/tmp`!).
fn ensure_proof_dir_oleans(
    req: &ScalarOleansRequest<'_>,
) -> Result<AuthenticatedOleanDir, PccElfError> {
    let modules = [
        ("NobleSsaSem", req.proof_dir.join("NobleSsaSem.lean")),
        ("X86_64Sem", req.proof_dir.join("X86_64Sem.lean")),
    ];
    ensure_authenticated_oleans(&EnsureOleansRequest {
        cache_prefix: "scalar-v2",
        modules: &modules,
        module_sources: req.module_sources,
        lean_bin: req.lean_bin,
        lean_version: req.lean_version,
        lean_binary_sha256: req.lean_binary_sha256,
        source_blake3_closure: req.semantics_blake3,
        expected_olean_blake3: &req.trust.expected_olean_blake3,
        require_pinned_oleans: req.trust.require_pinned_oleans,
        allow_unpinned_base_cache: req.trust.allow_unpinned_base_cache,
        cold_verify: req.cold_verify,
        compile_timeout_ms: OLEAN_COMPILE_TIMEOUT_MS,
    })
}

#[derive(Clone, Debug)]
struct LeanCheckResult {
    lean_version: String,
    lean_binary_sha256: String,
    semantics_blake3: String,
    lean_ms: u64,
    axioms: Vec<String>,
    base_oleans_authenticated: bool,
}

/// Enforces pre-elaboration scalar semantics source-closure pinning (`NobleSsaSem.lean` +
/// `X86_64Sem.lean`).
/// - If `--expected-source-closure` is explicitly supplied, requires exact match
///   (`E_PCC_SOURCE_CLOSURE_MISMATCH`).
/// - Otherwise, unless `--allow-unpinned-semantics` is passed, enforces the compiled-in
///   `PINNED_SCALAR_SEMANTICS_BLAKE3` pin BEFORE elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`).
fn enforce_scalar_source_closure_pin(
    semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    if let Some(expected_closure) = &trust.expected_source_closure {
        let norm = normalize_hash_64_hex(expected_closure, "--expected-source-closure")?;
        if semantics_blake3 != norm {
            return Err(PccElfError::new(
                "E_PCC_SOURCE_CLOSURE_MISMATCH",
                format!(
                    "Lean scalar semantics source closure {} != expected {}",
                    semantics_blake3, norm
                ),
            ));
        }
        return Ok(());
    }
    if !trust.allow_unpinned_semantics && semantics_blake3 != PINNED_SCALAR_SEMANTICS_BLAKE3 {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "Lean scalar semantics source closure {} != compiled-in pin {} (pass --allow-unpinned-semantics for downgraded unpinned-dev diagnostics)",
                semantics_blake3, PINNED_SCALAR_SEMANTICS_BLAKE3
            ),
        ));
    }
    Ok(())
}

/// Computes `(trust_model, assurance_tier)` for scalar `verify-elf-pcc` receipts,
/// downgrading honestly to `"unpinned-dev"` / diagnostic whenever base `.olean`s are
/// unauthenticated (`!base_oleans_authenticated`), `--allow-unpinned-base-cache` /
/// `--allow-unpinned-semantics` / `--allow-unpinned-lean` is active, or the Lean binary /
/// scalar semantics source closure differs from compiled-in pins.
pub fn compute_scalar_trust_and_assurance(
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    base_oleans_authenticated: bool,
    trust: &LeanTrustOptions,
) -> (String, String) {
    if !base_oleans_authenticated
        || trust.allow_unpinned_base_cache
        || trust.allow_unpinned_semantics
        || trust.allow_unpinned_lean
        || semantics_blake3 != PINNED_SCALAR_SEMANTICS_BLAKE3
        || lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256
    {
        (
            "unpinned-dev".to_string(),
            PCC_ASSURANCE_TIER_UNPINNED_DIAG.to_string(),
        )
    } else {
        (
            "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
            PCC_ASSURANCE_TIER.to_string(),
        )
    }
}

fn run_lean_btv_check(
    lean_source: &str,
    proof_dir: &Path,
    lean_bin: &Path,
    timeout_ms: u64,
    cold_verify: bool,
    trust: &LeanTrustOptions,
) -> Result<LeanCheckResult, PccElfError> {
    let (verified_lean_bin, lean_binary_sha256) =
        resolve_and_verify_lean_binary(lean_bin, trust)?;
    let (module_sources, semantics_blake3) = read_scalar_semantics_snapshot(proof_dir)?;
    enforce_scalar_source_closure_pin(&semantics_blake3, trust)?;
    let lean_version = query_lean_version(&verified_lean_bin)?;
    let olean_dir = ensure_proof_dir_oleans(&ScalarOleansRequest {
        proof_dir,
        module_sources: &module_sources,
        lean_bin: &verified_lean_bin,
        lean_version: &lean_version,
        lean_binary_sha256: &lean_binary_sha256,
        semantics_blake3: &semantics_blake3,
        cold_verify,
        trust,
    })?;

    let sandbox = LeanSandbox::create("btv")?;
    olean_dir.stage_into_private_dir(&["NobleSsaSem", "X86_64Sem"], &sandbox.staged_base)?;
    let tmp_lean = sandbox.root.join("Verify.lean");
    fs::write(&tmp_lean, lean_source).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing temporary Lean verification module: {e}"),
        )
    })?;
    set_mode_checked(&tmp_lean, 0o400)?;

    let mut cmd = Command::new(&verified_lean_bin);
    cmd.arg(&tmp_lean);
    apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        &verified_lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[sandbox.out_olean.as_path(), sandbox.staged_base.as_path()],
    );

    let out = run_command_with_timeout(cmd, timeout_ms, "lean")?;
    let lean_ms = out.elapsed_ms;
    set_mode_checked(&tmp_lean, 0o600)?;

    let combined = if out.stderr.is_empty() {
        out.stdout.clone()
    } else if out.stdout.is_empty() {
        out.stderr.clone()
    } else {
        format!("{}\n{}", out.stdout, out.stderr)
    };

    if !out.success || out.exit_code != Some(0) {
        let first_error_is_forbidden_axiom = combined
            .lines()
            .find(|line| line.contains(": error"))
            .is_some_and(|line| line.contains("E_PCC_FORBIDDEN_AXIOM:"));
        let code = if first_error_is_forbidden_axiom {
            "E_PCC_FORBIDDEN_AXIOM"
        } else {
            "E_PCC_LEAN_FAILED"
        };
        return Err(PccElfError::new(
            code,
            format!(
                "pinned Lean kernel rejected `{PCC_THEOREM_NAME}` (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(lean_ms, Vec::new(), Some(combined)));
    }

    let axioms = parse_and_validate_lean_axioms(&out.stdout, PCC_THEOREM_NAME).map_err(|err| {
        let found_axioms = err.axioms.clone();
        err.with_lean_details(lean_ms, found_axioms, Some(combined.clone()))
    })?;

    Ok(LeanCheckResult {
        lean_version,
        lean_binary_sha256,
        semantics_blake3,
        lean_ms,
        axioms,
        base_oleans_authenticated: olean_dir.base_oleans_authenticated,
    })
}

// ============================================================================
// Public Subcommand Entrypoints: `prove-elf-btv` & `verify-elf-pcc`
// ============================================================================

/// Producer: proves an ELF64 function's loader-view `.text` bytes satisfy the full universally
/// quantified System V ABI + poison-flag refinement (`X86_64Sem.abiRefines`) via pinned
/// Lean 4.35.0, and optionally embeds a data-only v2 `.note.noble.proof` into `--out-elf`.
pub fn run_prove_elf_btv(args: &ProveElfBtvArgs) -> Result<ProveElfBtvReceipt, PccElfError> {
    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading ELF {}: {e}", args.elf_path.display()),
        )
    })?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;

    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)?;
    let ssa_fn = parse_pcc_ssa_function(&ssa_source, &args.fn_name)?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn);
    let check = run_lean_btv_check(
        &lean_module,
        &args.proof_dir,
        &args.lean_bin,
        DEFAULT_LEAN_TIMEOUT_MS,
        args.cold_verify,
        &args.trust,
    )?;
    let proof_cache_key = compute_proof_cache_key(
        &ssa_blake3,
        &extracted.blake3,
        &check.semantics_blake3,
        &check.lean_version,
    );

    let note = NoblePccProofNote {
        schema: PCC_PROOF_SCHEMA.to_string(),
        fn_name: args.fn_name.clone(),
        text_bytes_hex: extracted.hex.clone(),
        text_blake3: extracted.blake3.clone(),
        ssa_source,
        ssa_blake3: ssa_blake3.clone(),
        lean_version: check.lean_version.clone(),
        verified_axioms: check.axioms.clone(),
        proof_cache_key: proof_cache_key.clone(),
        assurance_tier: PCC_ASSURANCE_TIER.to_string(),
        btv_proved: true,
    };

    let out_elf_path_str = if let Some(out_path) = &args.out_elf_path {
        let embedded_elf = embed_pcc_note_in_elf(&elf_bytes, &note)?;
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_IO",
                        format!("failed creating output dir {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        fs::write(out_path, &embedded_elf).map_err(|e| {
            PccElfError::new(
                "E_PCC_IO",
                format!("failed writing PCC ELF {}: {e}", out_path.display()),
            )
        })?;
        Some(out_path.display().to_string())
    } else {
        None
    };

    Ok(ProveElfBtvReceipt {
        status: "ok".to_string(),
        proved: true,
        schema: PCC_PROOF_SCHEMA.to_string(),
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        out_elf_path: out_elf_path_str,
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        text_bytes_hex: extracted.hex,
        text_blake3: extracted.blake3,
        ssa_blake3,
        semantics_blake3: check.semantics_blake3,
        proof_cache_key,
        assurance_tier: PCC_ASSURANCE_TIER.to_string(),
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        btv_proved: true,
    })
}

fn verify_fail(
    error: PccElfError,
    text_blake3: Option<String>,
    ssa_blake3: Option<String>,
) -> Box<VerifyElfPccFailure> {
    Box::new(VerifyElfPccFailure {
        error,
        text_blake3,
        ssa_blake3,
    })
}

/// Zero-trust Consumer: enforces mandatory `--expected-ssa`, loader-view ELF64 validation
/// (`PT_LOAD` + `PT_DYNAMIC` + `.dynsym` + relocation & W+X & init refusal), data-only v2 note
/// enforcement (ZERO untrusted tactics!), consumer-owned Lean 4.35 ABI theorem reconstruction,
/// sandboxed execution with 30s timeout, and programmatic Lean environment axiom & type audit.
pub fn run_verify_elf_pcc(
    args: &VerifyElfPccArgs,
) -> Result<VerifyElfPccReceipt, Box<VerifyElfPccFailure>> {
    if args.expected_ssa_path.as_os_str().is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                "verify-elf-pcc requires a non-empty --expected-ssa path",
            ),
            None,
            None,
        ));
    }

    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        verify_fail(
            PccElfError::new(
                "E_PCC_IO",
                format!("failed reading ELF {}: {e}", args.elf_path.display()),
            ),
            None,
            None,
        )
    })?;
    let expected_ssa = fs::read_to_string(&args.expected_ssa_path).map_err(|e| {
        verify_fail(
            PccElfError::new(
                "E_PCC_IO",
                format!(
                    "failed reading expected SSA {}: {e}",
                    args.expected_ssa_path.display()
                ),
            ),
            None,
            None,
        )
    })?;
    if expected_ssa.trim().is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                format!(
                    "expected SSA file {} is empty",
                    args.expected_ssa_path.display()
                ),
            ),
            None,
            None,
        ));
    }
    if expected_ssa.len() > MAX_PCC_SSA_BYTES {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_SSA_TOO_LARGE",
                format!(
                    "expected SSA ({} bytes) exceeds maximum allowed {MAX_PCC_SSA_BYTES} bytes",
                    expected_ssa.len()
                ),
            ),
            None,
            None,
        ));
    }

    let expected_ssa_blake3 = hash_pcc_ssa_source(&expected_ssa);

    // 1. Independently validate ELF64 loader view & extract raw machine bytes for `<fn_name>`.
    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)
        .map_err(|e| verify_fail(e, None, Some(expected_ssa_blake3.clone())))?;
    let actual_text_blake3 = extracted.blake3.clone();

    // 2. Read strictly data-only v2 `.note.noble.proof` and fail closed on any tamper/legacy/smuggling.
    let note = read_pcc_note_from_elf(&elf_bytes).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    if note.schema != PCC_PROOF_SCHEMA {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!(
                    "unexpected proof note schema `{}` (expected `{PCC_PROOF_SCHEMA}`)",
                    note.schema
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if !note.btv_proved {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_NOT_PROVED",
                "embedded .note.noble.proof reports btv_proved == false",
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.fn_name != args.fn_name {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_FN_MISMATCH",
                format!(
                    ".note.noble.proof fn_name `{}` != requested `{}`",
                    note.fn_name, args.fn_name
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.text_bytes_hex != extracted.hex || note.text_blake3 != actual_text_blake3 {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_TEXT_MISMATCH",
                format!(
                    "actual ELF `.text` for `{}` disagrees with `.note.noble.proof` (actual_blake3={}, note_blake3={})",
                    args.fn_name, actual_text_blake3, note.text_blake3
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.ssa_blake3 != expected_ssa_blake3 || note.ssa_source != expected_ssa {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_SPEC_MISMATCH",
                format!(
                    "expected SSA disagrees with `.note.noble.proof` (expected_blake3={}, note_blake3={})",
                    expected_ssa_blake3, note.ssa_blake3
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }

    // 3. Independently parse `--expected-ssa`.
    let ssa_fn = parse_pcc_ssa_function(&expected_ssa, &args.fn_name).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    // 4. Independently reconstruct the 100% consumer-owned Lean 4.35 ABI theorem & programmatic
    //    environment audit tail from `(actual_elf_text_bytes, expected_ssa)` and run pinned Lean
    //    from scratch inside an isolated sandbox with 30s timeout.
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn);
    let check = run_lean_btv_check(
        &lean_module,
        &args.proof_dir,
        &args.lean_bin,
        DEFAULT_LEAN_TIMEOUT_MS,
        args.cold_verify,
        &args.trust,
    )
    .map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    let proof_cache_key = compute_proof_cache_key(
        &expected_ssa_blake3,
        &actual_text_blake3,
        &check.semantics_blake3,
        &check.lean_version,
    );
    let (trust_model, assurance_tier) = compute_scalar_trust_and_assurance(
        &check.semantics_blake3,
        &check.lean_binary_sha256,
        check.base_oleans_authenticated,
        &args.trust,
    );

    Ok(VerifyElfPccReceipt {
        status: "verified".to_string(),
        verified: true,
        schema: PCC_PROOF_SCHEMA.to_string(),
        error_code: None,
        error: None,
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        verified_text_bytes_hex: extracted.hex.clone(),
        text_bytes_hex: extracted.hex,
        text_blake3: actual_text_blake3,
        ssa_blake3: expected_ssa_blake3,
        semantics_blake3: check.semantics_blake3,
        proof_cache_key,
        assurance_tier,
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        base_oleans_authenticated: check.base_oleans_authenticated,
        trust_model,
    })
}

#[cfg(test)]
pub(crate) fn build_synthetic_elf64_obj_for_test(fn_name: &str, text_bytes: &[u8]) -> Vec<u8> {
    tests::build_synthetic_elf64_obj(fn_name, text_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Synthesizes a minimal valid ELF64 x86_64 relocatable object (`.o`) containing
    /// `.text`, `.symtab`, `.strtab`, and `.shstrtab` for unit tests.
    pub(super) fn build_synthetic_elf64_obj(fn_name: &str, text_bytes: &[u8]) -> Vec<u8> {
        let mut shstrtab = Vec::new();
        shstrtab.push(0);
        let sh_text_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");

        let mut strtab = Vec::new();
        strtab.push(0);
        let sym_fn_name_off = strtab.len() as u32;
        strtab.extend_from_slice(fn_name.as_bytes());
        strtab.push(0);

        let mut symtab = vec![0u8; 24];
        symtab.extend_from_slice(&sym_fn_name_off.to_le_bytes());
        symtab.push((1u8 << 4) | 2u8); // STB_GLOBAL | STT_FUNC
        symtab.push(0u8);
        symtab.extend_from_slice(&1u16.to_le_bytes());
        symtab.extend_from_slice(&0u64.to_le_bytes());
        symtab.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&5u16.to_le_bytes());
        elf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let text_off = elf.len() as u64;
        elf.extend_from_slice(text_bytes);
        let pad1 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad1, 0);

        let symtab_off = elf.len() as u64;
        elf.extend_from_slice(&symtab);
        let pad2 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad2, 0);

        let strtab_off = elf.len() as u64;
        elf.extend_from_slice(&strtab);
        let pad3 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad3, 0);

        let shstrtab_off = elf.len() as u64;
        elf.extend_from_slice(&shstrtab);
        let shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(shoff, 0);
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());

        let shdrs = [
            ShdrOwned {
                sh_name: 0,
                sh_type: 0,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 0,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_EXECINSTR | 0x2,
                sh_addr: 0,
                sh_offset: text_off,
                sh_size: text_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 16,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_symtab_name,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: symtab_off,
                sh_size: symtab.len() as u64,
                sh_link: 3,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: 24,
            },
            ShdrOwned {
                sh_name: sh_strtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: strtab_off,
                sh_size: strtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_shstrtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shstrtab_off,
                sh_size: shstrtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
        ];
        for s in &shdrs {
            write_shdr(&mut elf, s, ELF64_SHDR_MIN_SIZE);
        }
        elf
    }

    #[allow(clippy::too_many_arguments)]
    fn write_phdr(
        out: &mut Vec<u8>,
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_filesz: u64,
        p_memsz: u64,
        p_align: u64,
    ) {
        out.extend_from_slice(&p_type.to_le_bytes());
        out.extend_from_slice(&p_flags.to_le_bytes());
        out.extend_from_slice(&p_offset.to_le_bytes());
        out.extend_from_slice(&p_vaddr.to_le_bytes());
        out.extend_from_slice(&p_vaddr.to_le_bytes()); // p_paddr
        out.extend_from_slice(&p_filesz.to_le_bytes());
        out.extend_from_slice(&p_memsz.to_le_bytes());
        out.extend_from_slice(&p_align.to_le_bytes());
    }

    /// Synthesizes a minimal valid ELF64 `ET_DYN` shared library with `PT_LOAD` (R, R+X, R+W),
    /// `PT_DYNAMIC`, `.dynsym`, `.dynstr`, `.text`, `.symtab`, `.strtab`, and `.shstrtab`.
    #[derive(Clone)]
    struct SyntheticDynOpts {
        wx_text: bool,
        add_textrel: bool,
        add_dt_init: bool,
        add_dt_needed: bool,
        add_dt_fini: bool,
        add_dt_fini_array: bool,
        add_fini_section: bool,
        add_dt_relr: bool,
        add_sht_relr: bool,
        split_dt_symtab: bool,
        split_dt_strtab: bool,
        omit_dt_symtab: bool,
        omit_dt_syment: bool,
        dt_syment_override: Option<u64>,
        omit_dt_null: bool,
        overlapping_pt_load: bool,
        multiple_exec_segments: bool,
        exec_gnu_stack: bool,
        add_pt_tls: bool,
        sym_info: u8,
        duplicate_dynsym: bool,
        split_symtab_vaddr: bool,
        split_text_sh_offset: bool,
        reloc_in_fn: bool,
        /// Custom `(r_offset, r_info)` entries emitted in `.rela.dyn` (`SHT_RELA`, and `DT_RELA` when `publish_dt_rela`).
        rela_dyn_entries: Vec<(u64, u64)>,
        publish_dt_rela: bool,
        /// Custom `(r_offset, r_info)` `Elf64_Rela` entries emitted in `DT_JMPREL` (mapped in RW `PT_LOAD`, NOT in `SHT_RELA`).
        dt_jmprel_entries: Vec<(u64, u64)>,
        /// Custom `(r_offset, r_info)` `Elf64_Rel` entries emitted in `DT_REL` (mapped in RW `PT_LOAD`, NOT in `SHT_REL`).
        dt_rel_entries: Vec<(u64, u64)>,
        /// Extra non-target symbols `(name, st_info, st_shndx, st_value, st_size)` appended to `.dynsym` (and `.dynstr`).
        extra_dynsym_entries: Vec<(String, u8, u16, u64, u64)>,
        /// Optional override for `.rela.dyn` `sh_entsize` (defaults to 24).
        rela_sh_entsize_override: Option<u64>,
        /// Optional override for `DT_RELAENT` (defaults to 24).
        dt_relaent_override: Option<u64>,
        /// Optional raw bytes override for `.rela.dyn` (e.g., to test noncanonical 32-byte stride records).
        rela_raw_bytes_override: Option<Vec<u8>>,
        /// Optional override for `.dynsym` `sh_entsize` (defaults to 24).
        dynsym_sh_entsize_override: Option<u64>,
        /// Optional override for `.symtab` `sh_entsize` (defaults to 24).
        symtab_sh_entsize_override: Option<u64>,
        /// Extra `(d_tag, d_val)` dynamic entries appended before `DT_NULL`.
        extra_dyn_entries: Vec<(i64, u64)>,
        /// Optional second `PT_DYNAMIC` header `(prepend_before_main, entries)` mapped in RW `PT_LOAD`.
        second_pt_dynamic: Option<(bool, Vec<(i64, u64)>)>,
        /// Optional overrides for the executable `PT_LOAD` (`p_offset`, `p_filesz`/`p_memsz`, `p_align`).
        text_load_offset_override: Option<u64>,
        text_load_size_override: Option<u64>,
        text_load_align_override: Option<u64>,
        /// Extra `PT_LOAD` program headers `(p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)`.
        extra_pt_loads: Vec<(u32, u64, u64, u64, u64, u64)>,
        /// Omit the default SysV `DT_HASH` table (for testing missing hash or `DT_GNU_HASH`-only ELFs).
        omit_dt_hash: bool,
        /// Optional raw bytes override for SysV `DT_HASH` mapped in the RO `PT_LOAD` segment.
        dt_hash_raw_override: Option<Vec<u8>>,
        /// Optional raw bytes for `DT_GNU_HASH` mapped in the RO `PT_LOAD` segment.
        dt_gnu_hash_raw_override: Option<Vec<u8>>,
        /// Optional raw bytes appended immediately after `.dynsym` in RO `PT_LOAD` without growing `SHT_DYNSYM.sh_size`.
        dynsym_trailing_hidden_bytes: Vec<u8>,
        /// Target symbol `st_other` visibility byte in `.dynsym` (defaults to `STV_DEFAULT = 0`).
        sym_other: u8,
        /// Optional override for target symbol `(st_info, st_other)` in `.symtab`.
        symtab_target_info_other: Option<(u8, u8)>,
        /// Omit `DT_STRSZ` from `PT_DYNAMIC`.
        omit_dt_strsz: bool,
        /// Override the `d_val` emitted for `DT_STRSZ` (defaults to `dynstr.len()`).
        dt_strsz_override: Option<u64>,
        /// Extra raw `.dynsym` entries `(st_name, st_info, st_other, st_shndx, st_value, st_size)` appended verbatim without mutating `.dynstr`.
        extra_raw_dynsym_entries: Vec<(u32, u8, u8, u16, u64, u64)>,
        /// Append raw bytes (without trailing NUL) to `.dynstr` (e.g. for testing unterminated `st_name`).
        dynstr_append_raw_bytes: Vec<u8>,
        /// Optional GNU version section type (`SHT_GNU_VERSYM` / `SHT_GNU_VERDEF` / `SHT_GNU_VERNEED`) to emit.
        add_version_section_type: Option<u32>,
        /// Omit the default non-executable `PT_GNU_STACK` program header (tests `E_PCC_MISSING_NONEXEC_STACK`).
        omit_gnu_stack: bool,
        /// Extra raw program headers `(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)`.
        extra_phdrs: Vec<(u32, u32, u64, u64, u64, u64, u64)>,
        /// Optional override for `PT_DYNAMIC.p_flags` (defaults to `PF_R | PF_W`).
        pt_dynamic_flags_override: Option<u32>,
        /// Optional override for the RW `PT_LOAD.p_flags` containing `PT_DYNAMIC` (defaults to `PF_R | PF_W`).
        rw_load_flags_override: Option<u32>,
    }

    impl Default for SyntheticDynOpts {
        fn default() -> Self {
            Self {
                wx_text: false,
                add_textrel: false,
                add_dt_init: false,
                add_dt_needed: false,
                add_dt_fini: false,
                add_dt_fini_array: false,
                add_fini_section: false,
                add_dt_relr: false,
                add_sht_relr: false,
                split_dt_symtab: false,
                split_dt_strtab: false,
                omit_dt_symtab: false,
                omit_dt_syment: false,
                dt_syment_override: None,
                omit_dt_null: false,
                overlapping_pt_load: false,
                multiple_exec_segments: false,
                exec_gnu_stack: false,
                add_pt_tls: false,
                sym_info: (1u8 << 4) | 2u8, // STB_GLOBAL | STT_FUNC
                duplicate_dynsym: false,
                split_symtab_vaddr: false,
                split_text_sh_offset: false,
                reloc_in_fn: false,
                rela_dyn_entries: Vec::new(),
                publish_dt_rela: false,
                dt_jmprel_entries: Vec::new(),
                dt_rel_entries: Vec::new(),
                extra_dynsym_entries: Vec::new(),
                rela_sh_entsize_override: None,
                dt_relaent_override: None,
                rela_raw_bytes_override: None,
                dynsym_sh_entsize_override: None,
                symtab_sh_entsize_override: None,
                extra_dyn_entries: Vec::new(),
                second_pt_dynamic: None,
                text_load_offset_override: None,
                text_load_size_override: None,
                text_load_align_override: None,
                extra_pt_loads: Vec::new(),
                omit_dt_hash: false,
                dt_hash_raw_override: None,
                dt_gnu_hash_raw_override: None,
                dynsym_trailing_hidden_bytes: Vec::new(),
                sym_other: STV_DEFAULT,
                symtab_target_info_other: None,
                omit_dt_strsz: false,
                dt_strsz_override: None,
                extra_raw_dynsym_entries: Vec::new(),
                dynstr_append_raw_bytes: Vec::new(),
                add_version_section_type: None,
                omit_gnu_stack: false,
                extra_phdrs: Vec::new(),
                pt_dynamic_flags_override: None,
                rw_load_flags_override: None,
            }
        }
    }

    /// Dedicated writable non-executable `.got`/`.data` scratch slot inside the RW `PT_LOAD`
    /// segment `[0x2000, 0x2600)` of `build_synthetic_elf64_dyn`, strictly disjoint from
    /// `PT_DYNAMIC`, `.rela.dyn`, `DT_JMPREL`, and `DT_REL`.
    const SYNTHETIC_GOT_VADDR: u64 = 0x2400;

    fn build_synthetic_elf64_dyn(
        fn_name: &str,
        text_bytes: &[u8],
        opts: &SyntheticDynOpts,
    ) -> Vec<u8> {
        let mut shstrtab = vec![0u8];
        let sh_dynsym_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynsym\0");
        let sh_dynstr_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynstr\0");
        let sh_text_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_dynamic_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynamic\0");
        let sh_rela_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".rela.dyn\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let sh_fini_array_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".fini_array\0");
        let sh_relr_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".relr.dyn\0");
        let sh_versym_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".gnu.version\0");

        let mut dynstr = vec![0u8];
        let fn_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(fn_name.as_bytes());
        dynstr.push(0);

        let text_vaddr: u64 = 0x1000;
        let mut dynsym = vec![0u8; 24];
        dynsym.extend_from_slice(&fn_name_off.to_le_bytes());
        dynsym.push(opts.sym_info);
        dynsym.push(opts.sym_other);
        dynsym.extend_from_slice(&3u16.to_le_bytes()); // section 3 = .text
        dynsym.extend_from_slice(&text_vaddr.to_le_bytes());
        dynsym.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
        if opts.duplicate_dynsym {
            dynsym.extend_from_slice(&fn_name_off.to_le_bytes());
            dynsym.push(opts.sym_info);
            dynsym.push(opts.sym_other);
            dynsym.extend_from_slice(&3u16.to_le_bytes());
            dynsym.extend_from_slice(&text_vaddr.to_le_bytes());
            dynsym.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
        }
        for (extra_name, st_info, st_shndx, st_value, st_size) in &opts.extra_dynsym_entries {
            let extra_off = dynstr.len() as u32;
            dynstr.extend_from_slice(extra_name.as_bytes());
            dynstr.push(0);
            dynsym.extend_from_slice(&extra_off.to_le_bytes());
            dynsym.push(*st_info);
            dynsym.push(0);
            dynsym.extend_from_slice(&st_shndx.to_le_bytes());
            dynsym.extend_from_slice(&st_value.to_le_bytes());
            dynsym.extend_from_slice(&st_size.to_le_bytes());
        }
        for &(st_name, st_info, st_other, st_shndx, st_value, st_size) in
            &opts.extra_raw_dynsym_entries
        {
            dynsym.extend_from_slice(&st_name.to_le_bytes());
            dynsym.push(st_info);
            dynsym.push(st_other);
            dynsym.extend_from_slice(&st_shndx.to_le_bytes());
            dynsym.extend_from_slice(&st_value.to_le_bytes());
            dynsym.extend_from_slice(&st_size.to_le_bytes());
        }
        if !opts.dynstr_append_raw_bytes.is_empty() {
            dynstr.extend_from_slice(&opts.dynstr_append_raw_bytes);
        }

        let mut symtab = vec![0u8; 24];
        let (symtab_info, symtab_other) = opts
            .symtab_target_info_other
            .unwrap_or(((1u8 << 4) | 2u8, 0));
        symtab.extend_from_slice(&fn_name_off.to_le_bytes());
        symtab.push(symtab_info);
        symtab.push(symtab_other);
        symtab.extend_from_slice(&3u16.to_le_bytes());
        let symtab_vaddr = if opts.split_symtab_vaddr {
            text_vaddr + 1
        } else {
            text_vaddr
        };
        symtab.extend_from_slice(&symtab_vaddr.to_le_bytes());
        symtab.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let mut rela_dyn: Vec<u8> = if let Some(raw) = &opts.rela_raw_bytes_override {
            raw.clone()
        } else {
            let mut buf = Vec::new();
            if opts.reloc_in_fn {
                buf.extend_from_slice(&text_vaddr.to_le_bytes()); // r_offset inside fn!
                buf.extend_from_slice(&8u64.to_le_bytes()); // r_info = R_X86_64_RELATIVE
                buf.extend_from_slice(&0i64.to_le_bytes()); // r_addend
            }
            for &(r_offset, r_info) in &opts.rela_dyn_entries {
                buf.extend_from_slice(&r_offset.to_le_bytes());
                buf.extend_from_slice(&r_info.to_le_bytes());
                buf.extend_from_slice(&0i64.to_le_bytes());
            }
            buf
        };
        let _ = &mut rela_dyn;
        let mut jmprel_bytes: Vec<u8> = Vec::new();
        for &(r_offset, r_info) in &opts.dt_jmprel_entries {
            jmprel_bytes.extend_from_slice(&r_offset.to_le_bytes());
            jmprel_bytes.extend_from_slice(&r_info.to_le_bytes());
            jmprel_bytes.extend_from_slice(&0i64.to_le_bytes());
        }
        let mut dt_rel_bytes: Vec<u8> = Vec::new();
        for &(r_offset, r_info) in &opts.dt_rel_entries {
            dt_rel_bytes.extend_from_slice(&r_offset.to_le_bytes());
            dt_rel_bytes.extend_from_slice(&r_info.to_le_bytes());
        }

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        let phoff = ELF64_EHDR_SIZE as u64;
        let mut phnum: u16 = if opts.omit_gnu_stack { 4 } else { 5 }; // PT_LOAD(R), PT_LOAD(RX), PT_LOAD(RW), PT_DYNAMIC[, PT_GNU_STACK]
        if opts.multiple_exec_segments {
            phnum += 1;
        }
        if opts.add_pt_tls {
            phnum += 1;
        }
        if opts.second_pt_dynamic.is_some() {
            phnum += 1;
        }
        phnum += u16::try_from(opts.extra_pt_loads.len()).unwrap();
        phnum += u16::try_from(opts.extra_phdrs.len()).unwrap();
        elf.resize(ELF64_EHDR_SIZE + (phnum as usize) * ELF64_PHDR_MIN_SIZE, 0);

        let dynsym_off = align_up(elf.len(), 8).unwrap();
        elf.resize(dynsym_off, 0);
        elf.extend_from_slice(&dynsym);
        if !opts.dynsym_trailing_hidden_bytes.is_empty() {
            elf.extend_from_slice(&opts.dynsym_trailing_hidden_bytes);
        }

        let dynstr_off = elf.len();
        elf.extend_from_slice(&dynstr);

        let dt_hash_off = if let Some(raw) = &opts.dt_hash_raw_override {
            let off = align_up(elf.len(), 4).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(raw);
            Some(off)
        } else if !opts.omit_dt_hash {
            let nchain = (dynsym.len() / ELF64_SYM_SIZE) as u32;
            let nbucket: u32 = 1;
            let mut hash_buf = Vec::with_capacity(8 + ((nbucket + nchain) as usize) * 4);
            hash_buf.extend_from_slice(&nbucket.to_le_bytes());
            hash_buf.extend_from_slice(&nchain.to_le_bytes());
            let first_sym: u32 = if nchain > 1 { 1 } else { 0 };
            hash_buf.extend_from_slice(&first_sym.to_le_bytes());
            for i in 0..nchain {
                let next: u32 = if i == 0 || i + 1 >= nchain { 0 } else { i + 1 };
                hash_buf.extend_from_slice(&next.to_le_bytes());
            }
            let off = align_up(elf.len(), 4).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(&hash_buf);
            Some(off)
        } else {
            None
        };

        let dt_gnu_hash_off = opts.dt_gnu_hash_raw_override.as_ref().map(|raw| {
            let off = align_up(elf.len(), 8).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(raw);
            off
        });

        let ro_filesz = elf.len() as u64;

        // Place .text at offset 0x1000 matching vaddr 0x1000
        let text_off = 0x1000usize;
        elf.resize(text_off, 0);
        elf.extend_from_slice(text_bytes);
        // Optional decoy copy for split_text_sh_offset attack
        let decoy_off = align_up(elf.len(), 16).unwrap();
        elf.resize(decoy_off, 0);
        elf.extend_from_slice(text_bytes);

        // Place .dynamic at offset 0x2000 matching vaddr 0x2000
        let dynamic_off = 0x2000usize;
        elf.resize(dynamic_off, 0);
        let mut dyn_entries: Vec<(i64, u64)> = Vec::new();
        if !opts.omit_dt_symtab {
            let symtab_dt = if opts.split_dt_symtab {
                (dynsym_off as u64) + 8
            } else {
                dynsym_off as u64
            };
            dyn_entries.push((DT_SYMTAB, symtab_dt));
        }
        if !opts.omit_dt_syment {
            dyn_entries.push((
                DT_SYMENT,
                opts.dt_syment_override.unwrap_or(ELF64_SYM_SIZE as u64),
            ));
        }
        let strtab_dt = if opts.split_dt_strtab {
            (dynstr_off as u64) + 1
        } else {
            dynstr_off as u64
        };
        dyn_entries.push((DT_STRTAB, strtab_dt));
        if !opts.omit_dt_strsz {
            dyn_entries.push((
                DT_STRSZ,
                opts.dt_strsz_override.unwrap_or(dynstr.len() as u64),
            ));
        }
        if let Some(hash_off) = dt_hash_off {
            dyn_entries.push((DT_HASH, hash_off as u64));
        }
        if let Some(gnu_hash_off) = dt_gnu_hash_off {
            dyn_entries.push((DT_GNU_HASH, gnu_hash_off as u64));
        }
        if opts.add_dt_needed {
            dyn_entries.push((DT_NEEDED, 1));
        }
        if opts.add_textrel {
            dyn_entries.push((DT_TEXTREL, 0));
        }
        if opts.add_dt_init {
            dyn_entries.push((DT_INIT, text_vaddr));
        }
        if opts.add_dt_fini {
            dyn_entries.push((DT_FINI, text_vaddr));
        }
        if opts.add_dt_fini_array {
            dyn_entries.push((DT_FINI_ARRAY, 0x2000));
            dyn_entries.push((DT_FINI_ARRAYSZ, 8));
        }
        if opts.add_dt_relr {
            dyn_entries.push((DT_RELR, 0x2000));
            dyn_entries.push((DT_RELRSZ, 8));
            dyn_entries.push((DT_RELRENT, 8));
        }
        let dyn_rela_slot = if opts.publish_dt_rela && !rela_dyn.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_RELA, 0));
            dyn_entries.push((DT_RELASZ, rela_dyn.len() as u64));
            dyn_entries.push((
                DT_RELAENT,
                opts.dt_relaent_override.unwrap_or(ELF64_RELA_SIZE as u64),
            ));
            Some(idx)
        } else {
            None
        };
        let dyn_jmprel_slot = if !jmprel_bytes.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_JMPREL, 0));
            dyn_entries.push((DT_PLTRELSZ, jmprel_bytes.len() as u64));
            dyn_entries.push((DT_PLTREL, DT_RELA as u64));
            Some(idx)
        } else {
            None
        };
        let dyn_rel_slot = if !dt_rel_bytes.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_REL, 0));
            dyn_entries.push((DT_RELSZ, dt_rel_bytes.len() as u64));
            dyn_entries.push((DT_RELENT, ELF64_REL_SIZE as u64));
            Some(idx)
        } else {
            None
        };
        for &(tag, val) in &opts.extra_dyn_entries {
            dyn_entries.push((tag, val));
        }
        if !opts.omit_dt_null {
            dyn_entries.push((DT_NULL, 0));
        }
        let dyn_byte_len = dyn_entries.len() * ELF64_DYN_SIZE;
        elf.resize(dynamic_off + dyn_byte_len, 0);

        let rela_off = align_up(elf.len(), 8).unwrap();
        elf.resize(rela_off, 0);
        elf.extend_from_slice(&rela_dyn);
        if let Some(idx) = dyn_rela_slot {
            dyn_entries[idx].1 = rela_off as u64;
        }

        let jmprel_off = align_up(elf.len(), 8).unwrap();
        elf.resize(jmprel_off, 0);
        elf.extend_from_slice(&jmprel_bytes);
        if let Some(idx) = dyn_jmprel_slot {
            dyn_entries[idx].1 = jmprel_off as u64;
        }

        let dt_rel_off = align_up(elf.len(), 8).unwrap();
        elf.resize(dt_rel_off, 0);
        elf.extend_from_slice(&dt_rel_bytes);
        if let Some(idx) = dyn_rel_slot {
            dyn_entries[idx].1 = dt_rel_off as u64;
        }

        let mut dyn_bytes = Vec::with_capacity(dyn_byte_len);
        for (tag, val) in dyn_entries {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }
        elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);

        let second_dyn_span: Option<(bool, usize, usize)> =
            opts.second_pt_dynamic.as_ref().map(|(prepend, entries)| {
                let sec_off = align_up(elf.len(), 8).unwrap();
                elf.resize(sec_off, 0);
                let mut sec_bytes = Vec::with_capacity(entries.len() * ELF64_DYN_SIZE);
                for &(tag, val) in entries {
                    sec_bytes.extend_from_slice(&tag.to_le_bytes());
                    sec_bytes.extend_from_slice(&val.to_le_bytes());
                }
                elf.extend_from_slice(&sec_bytes);
                (*prepend, sec_off, sec_bytes.len())
            });
        // Reserve a dedicated writable non-exec `.got`/`.data` scratch region at
        // `[SYNTHETIC_GOT_VADDR, 0x2600)` inside the RW `PT_LOAD` segment, strictly disjoint
        // from `PT_DYNAMIC`, `.rela.dyn`, `DT_JMPREL`, and `DT_REL`.
        if elf.len() < 0x2600 {
            elf.resize(0x2600, 0);
        }
        let rw_filesz = (elf.len() - dynamic_off) as u64;

        let fini_off = align_up(elf.len(), 8).unwrap();
        elf.resize(fini_off, 0);
        let fini_bytes = if opts.add_fini_section {
            text_vaddr.to_le_bytes().to_vec()
        } else {
            Vec::new()
        };
        elf.extend_from_slice(&fini_bytes);

        let relr_off = align_up(elf.len(), 8).unwrap();
        elf.resize(relr_off, 0);
        let relr_bytes = if opts.add_sht_relr {
            0x2000u64.to_le_bytes().to_vec()
        } else {
            Vec::new()
        };
        elf.extend_from_slice(&relr_bytes);

        let symtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(symtab_off, 0);
        elf.extend_from_slice(&symtab);

        let strtab_off = elf.len();
        elf.extend_from_slice(&dynstr);

        let shstrtab_off = elf.len();
        elf.extend_from_slice(&shstrtab);

        let shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(shoff, 0);

        // Write program headers
        let mut ph_buf = Vec::new();
        let ro_memsz = if opts.overlapping_pt_load {
            text_vaddr + 8
        } else {
            ro_filesz
        };
        write_phdr(&mut ph_buf, PT_LOAD, 4, 0, 0, ro_filesz, ro_memsz, 0x1000);
        let text_flags = if opts.wx_text { 4 | PF_W | PF_X } else { 4 | PF_X };
        let text_load_off = opts.text_load_offset_override.unwrap_or(text_off as u64);
        let text_load_sz = opts
            .text_load_size_override
            .unwrap_or(text_bytes.len() as u64);
        let text_load_align = opts.text_load_align_override.unwrap_or(0x1000);
        write_phdr(
            &mut ph_buf,
            PT_LOAD,
            text_flags,
            text_load_off,
            text_vaddr,
            text_load_sz,
            text_load_sz,
            text_load_align,
        );
        for &(p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_pt_loads {
            write_phdr(
                &mut ph_buf,
                PT_LOAD,
                p_flags,
                p_offset,
                p_vaddr,
                p_filesz,
                p_memsz,
                p_align,
            );
        }
        let rw_load_flags = opts.rw_load_flags_override.unwrap_or(PF_R | PF_W);
        write_phdr(
            &mut ph_buf,
            PT_LOAD,
            rw_load_flags,
            dynamic_off as u64,
            dynamic_off as u64,
            rw_filesz,
            rw_filesz,
            0x1000,
        );
        if opts.multiple_exec_segments {
            write_phdr(
                &mut ph_buf,
                PT_LOAD,
                PF_R | PF_X,
                text_off as u64,
                0x3000,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000,
            );
        }
        let dyn_flags = opts.pt_dynamic_flags_override.unwrap_or(PF_R | PF_W);
        if let Some((true, sec_off, sec_len)) = second_dyn_span {
            write_phdr(
                &mut ph_buf,
                PT_DYNAMIC,
                dyn_flags,
                sec_off as u64,
                sec_off as u64,
                sec_len as u64,
                sec_len as u64,
                8,
            );
        }
        write_phdr(
            &mut ph_buf,
            PT_DYNAMIC,
            dyn_flags,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            dyn_bytes.len() as u64,
            8,
        );
        if let Some((false, sec_off, sec_len)) = second_dyn_span {
            write_phdr(
                &mut ph_buf,
                PT_DYNAMIC,
                dyn_flags,
                sec_off as u64,
                sec_off as u64,
                sec_len as u64,
                sec_len as u64,
                8,
            );
        }
        if !opts.omit_gnu_stack {
            let stack_flags = if opts.exec_gnu_stack {
                PF_R | PF_W | PF_X
            } else {
                PF_R | PF_W
            };
            write_phdr(&mut ph_buf, PT_GNU_STACK, stack_flags, 0, 0, 0, 0, 0x10);
        }
        if opts.add_pt_tls {
            write_phdr(&mut ph_buf, PT_TLS, PF_R, 0, 0x4000, 0, 8, 8);
        }
        for &(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_phdrs {
            write_phdr(
                &mut ph_buf,
                p_type,
                p_flags,
                p_offset,
                p_vaddr,
                p_filesz,
                p_memsz,
                p_align,
            );
        }
        elf[ELF64_EHDR_SIZE..ELF64_EHDR_SIZE + ph_buf.len()].copy_from_slice(&ph_buf);

        let text_sh_off = if opts.split_text_sh_offset {
            decoy_off as u64
        } else {
            text_off as u64
        };
        let mut shdrs = vec![
            ShdrOwned {
                sh_name: 0,
                sh_type: 0,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 0,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_dynsym_name,
                sh_type: SHT_DYNSYM,
                sh_flags: 0x2,
                sh_addr: dynsym_off as u64,
                sh_offset: dynsym_off as u64,
                sh_size: dynsym.len() as u64,
                sh_link: 2,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: opts.dynsym_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_dynstr_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0x2,
                sh_addr: dynstr_off as u64,
                sh_offset: dynstr_off as u64,
                sh_size: dynstr.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_EXECINSTR | 0x2,
                sh_addr: text_vaddr,
                sh_offset: text_sh_off,
                sh_size: text_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 16,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_dynamic_name,
                sh_type: SHT_DYNAMIC,
                sh_flags: 0x3,
                sh_addr: dynamic_off as u64,
                sh_offset: dynamic_off as u64,
                sh_size: dyn_bytes.len() as u64,
                sh_link: 2,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 16,
            },
            ShdrOwned {
                sh_name: sh_rela_name,
                sh_type: SHT_RELA,
                sh_flags: 0x2,
                sh_addr: rela_off as u64,
                sh_offset: rela_off as u64,
                sh_size: rela_dyn.len() as u64,
                sh_link: 1,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: opts.rela_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_symtab_name,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: symtab_off as u64,
                sh_size: symtab.len() as u64,
                sh_link: 7,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: opts.symtab_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_strtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: strtab_off as u64,
                sh_size: dynstr.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_shstrtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shstrtab_off as u64,
                sh_size: shstrtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
        ];
        if opts.add_fini_section {
            shdrs.push(ShdrOwned {
                sh_name: sh_fini_array_name,
                sh_type: SHT_FINI_ARRAY,
                sh_flags: 0x3,
                sh_addr: 0x2080,
                sh_offset: fini_off as u64,
                sh_size: fini_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 8,
            });
        }
        if opts.add_sht_relr {
            shdrs.push(ShdrOwned {
                sh_name: sh_relr_name,
                sh_type: SHT_RELR,
                sh_flags: 0x2,
                sh_addr: 0x2090,
                sh_offset: relr_off as u64,
                sh_size: relr_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 8,
            });
        }
        if let Some(ver_sh_type) = opts.add_version_section_type {
            shdrs.push(ShdrOwned {
                sh_name: sh_versym_name,
                sh_type: ver_sh_type,
                sh_flags: 0x2,
                sh_addr: 0x20a0,
                sh_offset: relr_off as u64,
                sh_size: 0,
                sh_link: 1,
                sh_info: 0,
                sh_addralign: 2,
                sh_entsize: 2,
            });
        }

        // Patch ELF header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&phoff.to_le_bytes());
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&(ELF64_PHDR_MIN_SIZE as u16).to_le_bytes());
        elf[56..58].copy_from_slice(&phnum.to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&(shdrs.len() as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&8u16.to_le_bytes());

        for s in &shdrs {
            write_shdr(&mut elf, s, ELF64_SHDR_MIN_SIZE);
        }
        elf
    }

    fn encode_raw_note_json(raw_json: &str) -> Vec<u8> {
        let owner = b"NOBLE\0";
        let mut desc = raw_json.as_bytes().to_vec();
        desc.push(0);
        let mut out = Vec::new();
        out.extend_from_slice(&(owner.len() as u32).to_le_bytes());
        out.extend_from_slice(&(desc.len() as u32).to_le_bytes());
        out.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
        out.extend_from_slice(owner);
        while out.len() % 4 != 0 {
            out.push(0);
        }
        out.extend_from_slice(&desc);
        while out.len() % 4 != 0 {
            out.push(0);
        }
        out
    }

    #[test]
    fn elf_symbol_text_extraction_and_v2_note_roundtrip() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3]; // leaq (%rdi,%rsi), %rax; retq
        let elf = build_synthetic_elf64_obj("sum_ab", &code);

        let extracted = extract_elf_symbol_text(&elf, "sum_ab").unwrap();
        assert_eq!(extracted.bytes, code);
        assert_eq!(extracted.hex, "488d0437c3");
        assert_eq!(extracted.section_name, ".text");
        assert_eq!(extracted.file_offset, 64);

        // Missing symbol fails closed
        let missing = extract_elf_symbol_text(&elf, "nonexistent").unwrap_err();
        assert_eq!(missing.code, "E_PCC_SYMBOL_MISSING");

        // Empty symbol fails closed
        let empty_elf = build_synthetic_elf64_obj("empty_fn", &[]);
        let empty_err = extract_elf_symbol_text(&empty_elf, "empty_fn").unwrap_err();
        assert_eq!(empty_err.code, "E_PCC_SYMBOL_EMPTY");

        // Oversized .text fails closed
        let huge_code = vec![0x90u8; MAX_PCC_TEXT_BYTES + 1];
        let huge_elf = build_synthetic_elf64_obj("huge_fn", &huge_code);
        assert_eq!(
            extract_elf_symbol_text(&huge_elf, "huge_fn").unwrap_err().code,
            "E_PCC_TEXT_TOO_LARGE"
        );

        // Embed v2 data-only `.note.noble.proof` and verify `.text` stays byte-identical
        let ssa = "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n";
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: ssa.to_string(),
            ssa_blake3: hash_pcc_ssa_source(ssa),
            lean_version: "Lean (version 4.35.0)".to_string(),
            verified_axioms: vec!["propext".to_string()],
            proof_cache_key: "abc123".to_string(),
            assurance_tier: PCC_ASSURANCE_TIER.to_string(),
            btv_proved: true,
        };
        let embedded = embed_pcc_note_in_elf(&elf, &note).unwrap();
        let extracted_after = extract_elf_symbol_text(&embedded, "sum_ab").unwrap();
        assert_eq!(extracted_after.bytes, code);
        assert_eq!(extracted_after.file_offset, extracted.file_offset);
        assert_eq!(read_pcc_note_from_elf(&embedded).unwrap(), note);
    }

    #[test]
    fn loader_view_elf_hardening_rejects_all_tamper_classes() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Clean ET_DYN passes loader-view binding
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let ex = extract_elf_symbol_text(&clean, "sum_ab").unwrap();
        assert_eq!(ex.bytes, code);
        assert_eq!(ex.file_offset, 0x1000);
        assert_eq!(ex.vaddr, 0x1000);

        // Missing dynsym symbol -> E_PCC_DYNSYM_MISSING
        assert_eq!(
            extract_elf_symbol_text(&clean, "other_fn").unwrap_err().code,
            "E_PCC_DYNSYM_MISSING"
        );

        // W+X PT_LOAD -> E_PCC_WX_SEGMENT
        let wx = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                wx_text: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&wx, "sum_ab").unwrap_err().code,
            "E_PCC_WX_SEGMENT"
        );

        // DT_TEXTREL -> E_PCC_TEXTREL_FORBIDDEN
        let textrel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_textrel: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&textrel, "sum_ab").unwrap_err().code,
            "E_PCC_TEXTREL_FORBIDDEN"
        );

        // DT_INIT -> E_PCC_UNVERIFIED_INIT_ARRAY
        let dt_init = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_init: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_init, "sum_ab").unwrap_err().code,
            "E_PCC_UNVERIFIED_INIT_ARRAY"
        );

        // STT_GNU_IFUNC -> E_PCC_IFUNC_FORBIDDEN
        let ifunc = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                sym_info: (1u8 << 4) | STT_GNU_IFUNC,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&ifunc, "sum_ab").unwrap_err().code,
            "E_PCC_IFUNC_FORBIDDEN"
        );

        // STB_WEAK -> E_PCC_WEAK_SYMBOL_FORBIDDEN
        let weak = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                sym_info: (STB_WEAK << 4) | 2u8,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&weak, "sum_ab").unwrap_err().code,
            "E_PCC_WEAK_SYMBOL_FORBIDDEN"
        );

        // Duplicate symbol in .dynsym -> E_PCC_DUPLICATE_SYMBOL
        let dup = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                duplicate_dynsym: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup, "sum_ab").unwrap_err().code,
            "E_PCC_DUPLICATE_SYMBOL"
        );

        // .symtab vs .dynsym split -> E_PCC_LOADER_VIEW_MISMATCH
        let split_sym = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_symtab_vaddr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_sym, "sum_ab").unwrap_err().code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // PT_LOAD vs .text section offset split -> E_PCC_LOADER_VIEW_MISMATCH
        let split_sec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_text_sh_offset: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_sec, "sum_ab").unwrap_err().code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // .rela.dyn targeting function bytes -> E_PCC_RELOC_IN_FUNC
        let reloc = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                reloc_in_fn: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&reloc, "sum_ab").unwrap_err().code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // DT_NEEDED -> E_PCC_DT_NEEDED_FORBIDDEN
        let dt_needed = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_needed: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_needed, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_DT_NEEDED_FORBIDDEN"
        );

        // DT_FINI -> E_PCC_UNVERIFIED_FINI_ARRAY
        let dt_fini = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_fini: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_fini, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // DT_FINI_ARRAY / DT_FINI_ARRAYSZ -> E_PCC_UNVERIFIED_FINI_ARRAY
        let dt_fini_arr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_fini_array: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_fini_arr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // .fini_array section -> E_PCC_UNVERIFIED_FINI_ARRAY
        let fini_sec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_fini_section: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&fini_sec, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // DT_RELR / DT_RELRSZ / DT_RELRENT -> E_PCC_RELR_FORBIDDEN
        let dt_relr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_relr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_relr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELR_FORBIDDEN"
        );

        // SHT_RELR section -> E_PCC_RELR_FORBIDDEN
        let sht_relr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_sht_relr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sht_relr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELR_FORBIDDEN"
        );

        // DT_SYMTAB != SHT_DYNSYM -> E_PCC_LOADER_VIEW_MISMATCH
        let split_dt_symtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_dt_symtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_dt_symtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // DT_STRTAB != .dynstr -> E_PCC_LOADER_VIEW_MISMATCH
        let split_dt_strtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_dt_strtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_dt_strtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // Missing required DT_SYMTAB -> E_PCC_LOADER_VIEW_MISMATCH
        let omit_dt_symtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_symtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&omit_dt_symtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // Overlapping PT_LOAD ranges -> E_PCC_OVERLAPPING_PT_LOAD
        let overlap_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                overlapping_pt_load: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&overlap_load, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_OVERLAPPING_PT_LOAD"
        );

        // Multiple executable PF_X PT_LOAD segments -> E_PCC_MULTIPLE_EXEC_SEGMENTS
        let multi_exec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                multiple_exec_segments: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&multi_exec, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_MULTIPLE_EXEC_SEGMENTS"
        );

        // Executable PT_GNU_STACK -> E_PCC_EXEC_STACK_FORBIDDEN
        let exec_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                exec_gnu_stack: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&exec_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_EXEC_STACK_FORBIDDEN"
        );

        // PT_TLS segment -> E_PCC_TLS_FORBIDDEN
        let pt_tls = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_pt_tls: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&pt_tls, "sum_ab").unwrap_err().code,
            "E_PCC_TLS_FORBIDDEN"
        );
    }

    #[test]
    fn data_only_v2_note_forbids_legacy_tactics_and_oversized_notes() {
        // Legacy v1 note with lean_proof_tactic -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v1_json = serde_json::json!({
            "schema": "noble-pcc-btv/v1",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "lean_proof_tactic": "exact True.intro",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v1_json))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // v2 note smuggling lean_proof_tactic -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v2_smuggle = serde_json::json!({
            "schema": "noble-pcc-btv/v2",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "lean_proof_tactic": "sorry",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v2_smuggle))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // v2 note smuggling extra unknown field -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v2_extra = serde_json::json!({
            "schema": "noble-pcc-btv/v2",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "extra_script": "#print axioms",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v2_extra))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // Oversized note payload (>64 KiB) -> E_PCC_NOTE_TOO_LARGE
        let oversized = vec![0u8; MAX_PCC_NOTE_BYTES + 4];
        assert_eq!(
            parse_pcc_note_payload(&oversized).unwrap_err().code,
            "E_PCC_NOTE_TOO_LARGE"
        );
    }

    #[test]
    fn r37_p2_2_rejects_duplicate_json_keys_in_elf_proof_note() {
        // 1. Duplicate top-level `schema` key (smuggling legacy v1 before v2) -> E_PCC_DUPLICATE_JSON_KEY
        let dup_schema_json = r#"{"schema":"noble-pcc-btv/v1","schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let err_schema = parse_pcc_note_payload(&encode_raw_note_json(dup_schema_json))
            .expect_err("duplicate top-level `schema` key in .note.noble.proof MUST fail closed");
        assert_eq!(err_schema.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 2. Duplicate top-level `fn_name` key -> E_PCC_DUPLICATE_JSON_KEY
        let dup_fn_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"evil_fn","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let err_fn = parse_pcc_note_payload(&encode_raw_note_json(dup_fn_json))
            .expect_err("duplicate top-level `fn_name` key in .note.noble.proof MUST fail closed");
        assert_eq!(err_fn.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 3. Duplicate key inside nested JSON object -> E_PCC_DUPLICATE_JSON_KEY
        let dup_nested_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[{"k":1,"k":2}],"btv_proved":true}"#;
        let err_nested = parse_pcc_note_payload(&encode_raw_note_json(dup_nested_json))
            .expect_err("duplicate nested key in .note.noble.proof MUST fail closed");
        assert_eq!(err_nested.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 4. Non-object JSON root and malformed JSON preserve E_PCC_INVALID_NOTE
        let err_non_obj = parse_pcc_note_payload(&encode_raw_note_json(r#"["noble-pcc-btv/v2"]"#))
            .expect_err("non-object .note.noble.proof payload MUST fail closed");
        assert_eq!(err_non_obj.code, "E_PCC_INVALID_NOTE");

        let err_malformed = parse_pcc_note_payload(&encode_raw_note_json(r#"{"schema":"#))
            .expect_err("malformed JSON in .note.noble.proof MUST fail closed");
        assert_eq!(err_malformed.code, "E_PCC_INVALID_NOTE");
    }

    #[test]
    fn r37_p2_3_scans_entire_proof_note_section_and_requires_exact_uniqueness() {
        let valid_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let valid_note = encode_raw_note_json(valid_json);

        // 0. Sanity: single valid note succeeds cleanly.
        let ok = parse_pcc_note_payload(&valid_note).expect("single valid note must parse");
        assert_eq!(ok.fn_name, "sum_ab");

        // 1. Two `"NOBLE\0"` proof notes in the same `.note.noble.proof` section -> E_PCC_DUPLICATE_PROOF_NOTE.
        let mut dup_notes = valid_note.clone();
        dup_notes.extend_from_slice(&valid_note);
        let err_dup = parse_pcc_note_payload(&dup_notes)
            .expect_err("duplicate NOBLE proof notes in one section MUST fail closed");
        assert_eq!(err_dup.code, "E_PCC_DUPLICATE_PROOF_NOTE");

        // 2. Valid note followed by malformed/truncated trailing bytes -> E_PCC_INVALID_NOTE.
        for trailing in [vec![0xde, 0xad, 0xbe], vec![0x06, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]] {
            let mut with_garbage = valid_note.clone();
            with_garbage.extend_from_slice(&trailing);
            let err_trail = parse_pcc_note_payload(&with_garbage)
                .expect_err("malformed/truncated trailing bytes after valid note MUST fail closed");
            assert_eq!(err_trail.code, "E_PCC_INVALID_NOTE");
        }

        // 3. Zero matching proof notes (empty section or only non-NOBLE note) -> E_PCC_MISSING_PROOF_NOTE.
        let err_empty = parse_pcc_note_payload(&[])
            .expect_err("empty .note.noble.proof section MUST fail closed");
        assert_eq!(err_empty.code, "E_PCC_MISSING_PROOF_NOTE");

        let mut other_note = Vec::new();
        other_note.extend_from_slice(&4u32.to_le_bytes()); // namesz = 4 ("GNU\0")
        other_note.extend_from_slice(&4u32.to_le_bytes()); // descsz = 4
        other_note.extend_from_slice(&3u32.to_le_bytes()); // NT_GNU_BUILD_ID
        other_note.extend_from_slice(b"GNU\0");
        other_note.extend_from_slice(&[1, 2, 3, 4]);
        let err_missing = parse_pcc_note_payload(&other_note)
            .expect_err("section without NOBLE proof note MUST fail closed");
        assert_eq!(err_missing.code, "E_PCC_MISSING_PROOF_NOTE");

        // 4. Positive control: one valid `"NOBLE\0"` proof note + one well-formed non-NOBLE note passes!
        let mut mixed = valid_note;
        mixed.extend_from_slice(&other_note);
        let ok_mixed = parse_pcc_note_payload(&mixed)
            .expect("single valid NOBLE proof note plus well-formed non-NOBLE note must pass");
        assert_eq!(ok_mixed.fn_name, "sum_ab");
    }

    #[test]
    fn ssa_parser_all_12_ops_and_nested_if_to_lean() {
        let src = r#"
fn clamp_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %t0 = i64.add %a, %b
  %t1 = i64.sub %t0, %c
  %t2 = i64.mul %t1, 3
  %t3 = i64.neg %t2
  %t4 = i64.xor %t3, %d
  %t5 = i64.and %t4, 255
  %t6 = i64.or %t5, 1
  %t7 = i64.shl %t6, 2
  %t8 = i64.shr %t7, 1
  %c0 = i64.lt %t8, 0
  %out = if %c0 {
    yield 0
  } else {
    %c1 = i64.eq %a, %b
    %inner = if %c1 {
      yield 64
    } else {
      yield %t8
    }
    yield %inner
  }
  ret %out
}
"#;
        let parsed = parse_pcc_ssa_function(src, "clamp_mix").unwrap();
        assert_eq!(parsed.name, "clamp_mix");
        assert_eq!(parsed.params, vec!["%a", "%b", "%c", "%d"]);
        let lean_prog = emit_lean_ssa_program(&parsed);
        for needle in [
            ".add",
            ".sub",
            ".mul",
            ".un ",
            ".neg",
            ".xor",
            ".and",
            ".or",
            ".shl",
            ".shr",
            ".lt",
            ".eq",
            ".ite",
            ".var 0",
            ".var 3",
            ".imm 64#64",
            "NobleSsaSem.Program",
        ] {
            assert!(
                lean_prog.contains(needle),
                "expected `{needle}` in Lean Program: {lean_prog}"
            );
        }

        // Consumer-owned rendered module uses AbiInitState + abiRefines + fail-closed programmatic audit
        let rendered = render_btv_lean_module(&[0x48, 0x8d, 0x04, 0x37, 0xc3], &parsed);
        assert!(rendered.contains("X86_64Sem.AbiInitState"));
        assert!(rendered.contains("X86_64Sem.abiRefines"));
        assert!(rendered.contains("Lean.collectAxioms"));
        assert!(rendered.contains("E_PCC_PRIOR_ERRORS"));
        assert!(rendered.contains("NOBLE_PCC_AUDIT_OK:["));
        assert!(!rendered.contains("if (← get).messages.hasErrors then\n    return"));
        assert!(!rendered.contains("#print axioms"));
    }

    #[test]
    fn programmatic_axiom_audit_and_allowlist_enforcement() {
        let ok1 = "NOBLE_PCC_AUDIT_OK:[propext,Classical.choice,Quot.sound,noble_btv_sound._native.bv_decide.ax_1_5]\n";
        let axs = parse_and_validate_lean_axioms(ok1, PCC_THEOREM_NAME).unwrap();
        assert_eq!(axs.len(), 4);

        let ok0 = "NOBLE_PCC_AUDIT_OK:[]\n";
        assert!(parse_and_validate_lean_axioms(ok0, PCC_THEOREM_NAME)
            .unwrap()
            .is_empty());

        let bad_sorry = "NOBLE_PCC_AUDIT_OK:[propext,sorryAx,Classical.choice]\n";
        let err_sorry = parse_and_validate_lean_axioms(bad_sorry, PCC_THEOREM_NAME).unwrap_err();
        assert_eq!(err_sorry.code, "E_PCC_FORBIDDEN_AXIOM");
        assert!(err_sorry.axioms.contains(&"sorryAx".to_string()));

        let bad_custom = "NOBLE_PCC_AUDIT_OK:[propext,evil]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(bad_custom, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_FORBIDDEN_AXIOM"
        );

        let bad_rb = "NOBLE_PCC_AUDIT_OK:[Lean.ofReduceBool]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(bad_rb, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_FORBIDDEN_AXIOM"
        );

        // Old `#print axioms` output or empty output without positive sentinel MUST fail closed
        let spoofed_print = "'noble_btv_sound' depends on axioms: [propext]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(spoofed_print, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_MISSING_AUDIT_SENTINEL"
        );
        assert_eq!(
            parse_and_validate_lean_axioms("", PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_MISSING_AUDIT_SENTINEL"
        );
    }

    #[test]
    fn verify_elf_pcc_fail_closed_metadata_and_tamper_checks() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let ssa = "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n";
        let other_ssa =
            "fn diff_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.sub %a, %b\n  ret %o\n}\n";

        let base_elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let extracted = extract_elf_symbol_text(&base_elf, "sum_ab").unwrap();

        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_unit_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let ssa_path = tmp.join("sum_ab.nssa");
        let other_ssa_path = tmp.join("diff_ab.nssa");
        let empty_ssa_path = tmp.join("empty.nssa");
        fs::write(&ssa_path, ssa).unwrap();
        fs::write(&other_ssa_path, other_ssa).unwrap();
        fs::write(&empty_ssa_path, "   \n").unwrap();

        // 0. Empty --expected-ssa -> E_PCC_MISSING_EXPECTED_SSA
        let no_note_path = tmp.join("no_note.so");
        fs::write(&no_note_path, &base_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: no_note_path.clone(),
            expected_ssa_path: empty_ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_MISSING_EXPECTED_SSA");

        // 1. Missing `.note.noble.proof` -> E_PCC_NOTE_MISSING
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: no_note_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_NOTE_MISSING");

        // Build ELF with embedded v2 note
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: ssa.to_string(),
            ssa_blake3: hash_pcc_ssa_source(ssa),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: vec!["propext".to_string()],
            proof_cache_key: "deadbeef".to_string(),
            assurance_tier: PCC_ASSURANCE_TIER.to_string(),
            btv_proved: true,
        };
        let proved_elf = embed_pcc_note_in_elf(&base_elf, &note).unwrap();

        // 2. 1-byte bitflip inside `.text` -> E_PCC_TEXT_MISMATCH
        let mut flipped_elf = proved_elf.clone();
        flipped_elf[extracted.file_offset as usize] ^= 0x01;
        let flipped_path = tmp.join("flipped.so");
        fs::write(&flipped_path, &flipped_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: flipped_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_TEXT_MISMATCH");

        // 3. Spec swap -> E_PCC_SPEC_MISMATCH
        let proved_path = tmp.join("proved.so");
        fs::write(&proved_path, &proved_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: proved_path,
            expected_ssa_path: other_ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_SPEC_MISMATCH");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn sha256_fips_vectors_and_pinned_lean_binary_fail_closed() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );

        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_lean_pin_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let fake_lean = tmp.join("fake_lean");
        fs::write(&fake_lean, b"#!/bin/sh\necho 'NOBLE_PCC_AUDIT_OK:[propext]'\n").unwrap();

        // Default strict policy MUST reject fake lean BEFORE spawning!
        let err = resolve_and_verify_lean_binary(&fake_lean, &LeanTrustOptions::default())
            .unwrap_err();
        assert_eq!(err.code, "E_PCC_LEAN_BINARY_MISMATCH");

        // Explicit --expected-lean-sha256 on a writable /tmp binary WITHOUT --allow-unpinned-lean
        // MUST fail closed with E_PCC_LEAN_UNANCHORED_PATH (closes Fable's relocation attack!).
        let fake_sha = hash_file_sha256_hex(&fake_lean).unwrap();
        let unanchored_err = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_sha.clone()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(unanchored_err.code, "E_PCC_LEAN_UNANCHORED_PATH");

        // With explicit --allow-unpinned-lean + matching --expected-lean-sha256, it succeeds;
        // wrong hash STILL fails closed with E_PCC_LEAN_BINARY_MISMATCH!
        let (resolved, got_sha) = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_sha.clone()),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(resolved, fake_lean);
        assert_eq!(got_sha, fake_sha);

        let bad_override = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some("0".repeat(64)),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(bad_override.code, "E_PCC_LEAN_BINARY_MISMATCH");

        // Explicit --allow-unpinned-lean opts out of default pin
        let (_, opt_out_sha) = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(opt_out_sha, fake_sha);

        // CSV parser for --expected-olean-blake3
        let csv = format!("NobleMemSem={},X86_64LoopInv={}", "a".repeat(64), "B".repeat(64));
        let parsed = parse_expected_olean_blake3_csv(&csv).unwrap();
        assert_eq!(parsed.get("NobleMemSem").map(String::as_str), Some("a".repeat(64).as_str()));
        assert_eq!(parsed.get("X86_64LoopInv").map(String::as_str), Some("b".repeat(64).as_str()));
        assert!(parse_expected_olean_blake3_csv("NobleMemSem=short").is_err());

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn hw50_libleanshared_pin_and_env_scrub_fail_closed() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_hw50_lib_pin_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let bin_dir = tmp.join("bin");
        let lib_dir = tmp.join("lib").join("lean");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(&lib_dir).unwrap();

        let fake_lean = bin_dir.join("lean");
        let fake_lib = lib_dir.join("libleanshared.so");
        fs::write(&fake_lean, b"#!/bin/sh\necho lean\n").unwrap();
        fs::write(&fake_lib, b"FAKE_LIBLEANSHARED_PAYLOAD_V1").unwrap();
        let fake_lean_sha = hash_file_sha256_hex(&fake_lean).unwrap();
        let fake_lib_sha = hash_file_sha256_hex(&fake_lib).unwrap();

        // 1. Tampered libleanshared.so against expected hash MUST fail closed with E_PCC_LIBLEANSHARED_MISMATCH!
        let err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(PINNED_LIBLEANSHARED_435_SHA256.to_string()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(err.code, "E_PCC_LIBLEANSHARED_MISMATCH");

        // 2. Exact matching --expected-libleanshared-sha256 in /tmp WITHOUT --allow-unpinned-lean
        //    MUST fail closed with E_PCC_LEAN_UNANCHORED_PATH!
        let reloc_err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(fake_lib_sha.clone()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(reloc_err.code, "E_PCC_LEAN_UNANCHORED_PATH");

        // 2b. With explicit --allow-unpinned-lean + matching hashes, it succeeds and records SHA-256
        let ok_tc = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(fake_lib_sha.clone()),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(ok_tc.lean_binary_sha256, fake_lean_sha);
        assert_eq!(ok_tc.libleanshared_sha256, fake_lib_sha);
        assert!(!ok_tc.nix_store_anchored);

        // 3. Missing sibling libleanshared.so when pinned MUST fail closed with E_PCC_LIBLEANSHARED_MISMATCH!
        fs::remove_file(&fake_lib).unwrap();
        let missing_err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha),
                expected_libleanshared_sha256: Some(fake_lib_sha),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(missing_err.code, "E_PCC_LIBLEANSHARED_MISMATCH");

        // 4. If real pinned Lean 4.35 exists on host, verify FULL closure (lean + libleanshared.so +
        //    libInit_shared.so + leanexport + nanoda_bin + leanchecker-paranoid + /nix/store/ anchor)!
        let default_lean = Path::new(DEFAULT_LEAN_BIN);
        if default_lean.exists() {
            let real_tc =
                resolve_and_verify_lean_toolchain(default_lean, &LeanTrustOptions::default())
                    .unwrap();
            assert_eq!(real_tc.lean_binary_sha256, PINNED_LEAN_435_BINARY_SHA256);
            assert_eq!(real_tc.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
            assert_eq!(real_tc.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
            assert!(real_tc.nix_store_anchored);

            let ind_tools = resolve_and_verify_independent_kernel_tools(
                &real_tc.lean_bin,
                &LeanTrustOptions::default(),
            )
            .unwrap();
            assert_eq!(ind_tools.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
            assert_eq!(ind_tools.nanoda_sha256, PINNED_NANODA_435_SHA256);
            assert_eq!(ind_tools.con_ron_sha256, PINNED_CON_RON_435_SHA256);
            assert!(ind_tools
                .con_ron_bin
                .to_string_lossy()
                .starts_with(PINNED_LEAN_435_STORE_PREFIX));
            assert_eq!(
                ind_tools.leanchecker_paranoid_sha256,
                PINNED_LEANCHECKER_PARANOID_435_SHA256
            );

            // Fable relocation attack: symlink real lean + libleanshared.so into /tmp -> E_PCC_LEAN_UNANCHORED_PATH!
            #[cfg(unix)]
            {
                let reloc_dir = tmp.join("reloc");
                let reloc_bin = reloc_dir.join("bin");
                let reloc_lib = reloc_dir.join("lib").join("lean");
                fs::create_dir_all(&reloc_bin).unwrap();
                fs::create_dir_all(&reloc_lib).unwrap();
                let reloc_lean = reloc_bin.join("lean");
                let reloc_so = reloc_lib.join("libleanshared.so");
                fs::copy(default_lean, &reloc_lean).unwrap();
                std::os::unix::fs::symlink(
                    real_tc.libleanshared_path.as_ref().unwrap(),
                    &reloc_so,
                )
                .unwrap();
                let reloc_fail = resolve_and_verify_lean_toolchain(
                    &reloc_lean,
                    &LeanTrustOptions::default(),
                )
                .unwrap_err();
                assert_eq!(reloc_fail.code, "E_PCC_LEAN_UNANCHORED_PATH");
            }
        }

        // 5. Verify apply_scrubbed_lean_env strips LD_PRELOAD, LD_LIBRARY_PATH, LD_AUDIT completely!
        let sandbox = LeanSandbox::create("env_scrub_test").unwrap();
        let mut cmd = Command::new("/bin/sh");
        cmd.env("LD_PRELOAD", "/tmp/evil_hijack.so")
            .env("LD_LIBRARY_PATH", "/tmp/evil_lib")
            .env("LD_AUDIT", "/tmp/evil_audit.so")
            .arg("-c")
            .arg("printf 'LD_PRELOAD=%s|LD_LIBRARY_PATH=%s|LD_AUDIT=%s|PATH=%s|LEAN_PATH=%s' \"$LD_PRELOAD\" \"$LD_LIBRARY_PATH\" \"$LD_AUDIT\" \"$PATH\" \"$LEAN_PATH\"");
        let fake_olean_dir = tmp.join("oleans");
        apply_scrubbed_lean_env(
            &mut cmd,
            &fake_lean,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            Some(&fake_olean_dir),
        );
        let out = cmd.output().unwrap();
        assert!(out.status.success());
        let stdout = String::from_utf8_lossy(&out.stdout);
        let expected = format!(
            "LD_PRELOAD=|LD_LIBRARY_PATH=|LD_AUDIT=|PATH={}|LEAN_PATH={}",
            bin_dir.display(),
            fake_olean_dir.display()
        );
        assert_eq!(stdout, expected);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn pt_dynamic_loader_view_mismatch_fails_closed() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        // Baseline synthetic ET_DYN passes.
        assert_eq!(extract_elf_symbol_text(&base, "sum_ab").unwrap().bytes, code);

        // Locate PT_DYNAMIC program header inside `base` (phoff = 64, phentsize = 56, phnum = 5).
        let phoff = u64::from_le_bytes(base[32..40].try_into().unwrap()) as usize;
        let phentsize = u16::from_le_bytes(base[54..56].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(base[56..58].try_into().unwrap()) as usize;
        let mut pt_dyn_base = None;
        for i in 0..phnum {
            let off = phoff + i * phentsize;
            let p_type = u32::from_le_bytes(base[off..off + 4].try_into().unwrap());
            if p_type == PT_DYNAMIC {
                pt_dyn_base = Some(off);
                break;
            }
        }
        let dyn_ph = pt_dyn_base.expect("PT_DYNAMIC phdr must exist");
        let dyn_file_off = u64::from_le_bytes(base[dyn_ph + 8..dyn_ph + 16].try_into().unwrap()) as usize;
        let dyn_vaddr = u64::from_le_bytes(base[dyn_ph + 16..dyn_ph + 24].try_into().unwrap());
        let dyn_filesz = u64::from_le_bytes(base[dyn_ph + 32..dyn_ph + 40].try_into().unwrap()) as usize;

        // Attack A: Dual-view PT_DYNAMIC smuggling!
        // Keep benign dynamic table at a non-PT_LOAD file offset pointed to by `PT_DYNAMIC.p_offset`,
        // while overwriting the PT_LOAD-mapped bytes at `PT_DYNAMIC.p_vaddr` with a malicious `DT_INIT`!
        let mut split_dyn = base.clone();
        let benign_copy_off = split_dyn.len();
        let benign_dyn_bytes = split_dyn[dyn_file_off..dyn_file_off + dyn_filesz].to_vec();
        split_dyn.extend_from_slice(&benign_dyn_bytes);
        // Point PT_DYNAMIC.p_offset at the benign copy while PT_DYNAMIC.p_vaddr still points into PT_LOAD.
        split_dyn[dyn_ph + 8..dyn_ph + 16].copy_from_slice(&(benign_copy_off as u64).to_le_bytes());
        // Mutate the PT_LOAD-mapped dynamic table (e.g., inject DT_INIT at the first entry).
        split_dyn[dyn_file_off..dyn_file_off + 8].copy_from_slice(&DT_INIT.to_le_bytes());
        split_dyn[dyn_file_off + 8..dyn_file_off + 16].copy_from_slice(&0x1000u64.to_le_bytes());

        let err_split = extract_elf_symbol_text(&split_dyn, "sum_ab")
            .expect_err("PT_DYNAMIC file slice vs PT_LOAD mapped bytes mismatch must fail closed");
        assert_eq!(err_split.code, "E_PCC_LOADER_VIEW_MISMATCH");

        // Attack B: PT_DYNAMIC p_memsz != p_filesz -> E_PCC_LOADER_VIEW_MISMATCH
        let mut bad_memsz = base.clone();
        bad_memsz[dyn_ph + 40..dyn_ph + 48]
            .copy_from_slice(&((dyn_filesz as u64) + 16).to_le_bytes());
        let err_memsz = extract_elf_symbol_text(&bad_memsz, "sum_ab")
            .expect_err("PT_DYNAMIC p_memsz != p_filesz must fail closed");
        assert_eq!(err_memsz.code, "E_PCC_LOADER_VIEW_MISMATCH");

        // Attack C: PT_DYNAMIC p_vaddr outside any PT_LOAD segment -> E_PCC_LOADER_VIEW_MISMATCH
        let mut unmapped_dyn = base.clone();
        unmapped_dyn[dyn_ph + 16..dyn_ph + 24]
            .copy_from_slice(&(dyn_vaddr + 0x90000).to_le_bytes());
        let err_unmapped = extract_elf_symbol_text(&unmapped_dyn, "sum_ab")
            .expect_err("unmapped PT_DYNAMIC p_vaddr must fail closed");
        assert_eq!(err_unmapped.code, "E_PCC_LOADER_VIEW_MISMATCH");
    }

    #[test]
    fn r14_loader_view_only_rejects_et_rel() {
        let obj = build_synthetic_elf64_obj("rel_fn", &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]);
        // Permissive extractor still accepts ET_REL for legacy .o callers.
        let ok = extract_elf_symbol_text_with_max_bytes(&obj, "rel_fn", MAX_PCC_LINKED_TEXT_BYTES)
            .expect("permissive extractor accepts ET_REL");
        assert_eq!(ok.bytes, vec![0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]);

        // Strict loader-view-only extractor MUST reject ET_REL fail-closed!
        let err = extract_elf_dynamic_symbol_text_loader_view_only(
            &obj,
            "rel_fn",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect_err("loader-view-only extractor MUST reject ET_REL");
        assert_eq!(err.code, "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW");
    }

    #[test]
    fn r15_create_exclusive_private_sandbox_dir_fails_closed_on_preexisting_dir_and_symlink() {
        let base = create_unique_private_sandbox_root(
            &std::env::temp_dir(),
            "noble_pcc_r15_exclusive_test",
        )
        .expect("fresh unique sandbox root must succeed");

        // 1. Fresh child path succeeds exclusively with 0o700 mode.
        let fresh = base.join("fresh_child");
        create_exclusive_private_sandbox_dir(&fresh)
            .expect("brand-new private sandbox child must succeed");
        #[cfg(unix)]
        {
            let mode = fs::symlink_metadata(&fresh).unwrap().mode() & 0o7777;
            assert_eq!(mode, 0o700, "exclusive sandbox dir must have 0o700 mode");
        }

        // 2. Pre-existing directory MUST fail closed (NEVER silently reused!).
        let err_existing = create_exclusive_private_sandbox_dir(&fresh)
            .expect_err("pre-existing directory MUST fail closed");
        assert_eq!(err_existing.code, "E_PCC_TEMP_IO");
        assert!(
            err_existing.message.contains("refusing pre-existing"),
            "unexpected error message: {}",
            err_existing.message
        );

        // 3. Pre-existing symlink MUST fail closed (NEVER followed or reused!).
        #[cfg(unix)]
        {
            let symlink_path = base.join("symlink_child");
            std::os::unix::fs::symlink(&fresh, &symlink_path).expect("create symlink");
            let err_sym = create_exclusive_private_sandbox_dir(&symlink_path)
                .expect_err("pre-existing symlink MUST fail closed");
            assert_eq!(err_sym.code, "E_PCC_TEMP_IO");
            assert!(
                err_sym.message.contains("refusing pre-existing"),
                "unexpected error message: {}",
                err_sym.message
            );
        }

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn r15_scalar_source_closure_pin_matches_head_and_enforces_pre_elaboration() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join(DEFAULT_PROOF_DIR);
        let head_digest = compute_semantics_blake3(&proof_dir)
            .expect("compute scalar semantics closure against HEAD");
        assert_eq!(
            head_digest, PINNED_SCALAR_SEMANTICS_BLAKE3,
            "PINNED_SCALAR_SEMANTICS_BLAKE3 out of sync with HEAD"
        );

        let default_trust = LeanTrustOptions::default();
        enforce_scalar_source_closure_pin(&head_digest, &default_trust)
            .expect("matching scalar semantics pin must pass pre-elaboration");

        let tampered = "ff".repeat(32);
        let err_mismatch = enforce_scalar_source_closure_pin(&tampered, &default_trust)
            .expect_err("mismatched scalar semantics must fail closed pre-elaboration");
        assert_eq!(err_mismatch.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        let allow_unpinned = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        enforce_scalar_source_closure_pin(&tampered, &allow_unpinned)
            .expect("explicit --allow-unpinned-semantics permits diagnostic override");

        let explicit_match = LeanTrustOptions {
            expected_source_closure: Some(tampered.clone()),
            ..LeanTrustOptions::default()
        };
        enforce_scalar_source_closure_pin(&tampered, &explicit_match)
            .expect("explicit --expected-source-closure matching digest must pass");

        let explicit_mismatch = LeanTrustOptions {
            expected_source_closure: Some("aa".repeat(32)),
            ..LeanTrustOptions::default()
        };
        let err_explicit = enforce_scalar_source_closure_pin(&tampered, &explicit_mismatch)
            .expect_err("mismatched --expected-source-closure must fail closed");
        assert_eq!(err_explicit.code, "E_PCC_SOURCE_CLOSURE_MISMATCH");
    }

    #[test]
    fn r15_scalar_receipt_discloses_base_oleans_authenticated_and_downgrades_unpinned() {
        let default_trust = LeanTrustOptions::default();

        // 1. Authenticated base .oleans + pinned scalar semantics + pinned Lean 4.35 -> authenticated label.
        let (tm_ok, tier_ok) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &default_trust,
        );
        assert_eq!(
            tm_ok,
            "data_only_v2_loader_view_consumer_reconstructed_lean_kernel"
        );
        assert_eq!(tier_ok, PCC_ASSURANCE_TIER);

        // 2. Unauthenticated base .oleans (`base_oleans_authenticated = false`) -> downgraded to unpinned-dev + diagnostic tier!
        let (tm_unauth, tier_unauth) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            false,
            &default_trust,
        );
        assert_eq!(tm_unauth, "unpinned-dev");
        assert_eq!(tier_unauth, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 3. Explicit `--allow-unpinned-base-cache` -> downgraded even if base_oleans_authenticated were true!
        let diag_cache_trust = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };
        let (tm_diag, tier_diag) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &diag_cache_trust,
        );
        assert_eq!(tm_diag, "unpinned-dev");
        assert_eq!(tier_diag, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 4. Explicit `--allow-unpinned-semantics` or unpinned Lean SHA -> downgraded.
        let unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let (tm_sem, tier_sem) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &unpinned_sem,
        );
        assert_eq!(tm_sem, "unpinned-dev");
        assert_eq!(tier_sem, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 5. VerifyElfPccReceipt JSON explicitly serializes `base_oleans_authenticated`.
        let receipt = VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "sum_ab".to_string(),
            elf_path: "sum_ab.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1000,
            text_size_bytes: 4,
            text_bytes_hex: "01f789f8".to_string(),
            verified_text_bytes_hex: "01f789f8".to_string(),
            text_blake3: "11".repeat(32),
            ssa_blake3: "22".repeat(32),
            semantics_blake3: PINNED_SCALAR_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: "33".repeat(32),
            assurance_tier: tier_unauth.clone(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: false,
            trust_model: tm_unauth.clone(),
        };
        let json: serde_json::Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json["base_oleans_authenticated"], serde_json::json!(false));
        assert_eq!(json["trust_model"], serde_json::json!("unpinned-dev"));
        assert_eq!(
            json["assurance_tier"],
            serde_json::json!(PCC_ASSURANCE_TIER_UNPINNED_DIAG)
        );
    }

    #[test]
    fn r17_p1_5_rejects_irelative_and_unsupported_relocs_outside_certified_fn() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        // Certified function sits at [0x1000, 0x1005); place relocation targets completely outside
        // (at SYNTHETIC_GOT_VADDR in RW data, disjoint from loader metadata) so overlap checks
        // would NOT catch them!
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;
        let irelative_info: u64 = (5u64 << 32) | u64::from(R_X86_64_IRELATIVE);

        // (a1) R_X86_64_IRELATIVE in SHT_RELA (`.rela.dyn`) pointing outside fn -> REJECT!
        let irel_sht_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, irelative_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&irel_sht_rela, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_sht_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );

        // (a2) Loader-view DT_JMPREL (`.rela.plt`) is now unconditionally forbidden under R30 P1-A
        //      (`E_PCC_ELF_FORBIDDEN_PLT_GOT`) before relocation scanning even begins.
        let irel_jmprel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(outside_vaddr, u64::from(R_X86_64_IRELATIVE))],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_jmprel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );

        // (a3) R_X86_64_IRELATIVE in loader-view DT_REL (`Elf64_Rel`) pointing outside fn -> REJECT!
        let irel_dt_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, irelative_info)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_dt_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );

        // (b) Unknown / non-allowlisted relocation type (e.g. 99 or TLS R_X86_64_DTPMOD64=16)
        //     pointing outside fn -> E_PCC_ELF_UNSUPPORTED_RELOCATION!
        for bad_type in [16u32, 38u32, 99u32] {
            let bad_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, u64::from(bad_type))],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_UNSUPPORTED_RELOCATION",
                "expected E_PCC_ELF_UNSUPPORTED_RELOCATION for r_type={bad_type}"
            );
        }

        // (c) Benign self-contained R_X86_64_RELATIVE (8, r_sym=0) and R_X86_64_NONE (0) pointing
        //     completely outside the certified function in writable non-exec data are accepted cleanly;
        //     symbol-referencing R_X86_64_GLOB_DAT is rejected fail-closed (R30 P1-E).
        let benign_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, u64::from(R_X86_64_RELATIVE)),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &benign_elf,
            "sum_ab",
            MAX_PCC_TEXT_BYTES,
        )
        .expect("benign outside R_X86_64_RELATIVE (r_sym=0) and R_X86_64_NONE must be accepted");
        assert_eq!(extracted.bytes, code);
        assert_eq!(extracted.vaddr, 0x1000);
    }

    #[test]
    fn r18_p1_3_rejects_non_target_ifunc_bad_reloc_stride_and_oob_reloc_sym() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;
        let ifunc_info: u8 = (1u8 << 4) | STT_GNU_IFUNC; // STB_GLOBAL | STT_GNU_IFUNC

        // (a) Non-target `STT_GNU_IFUNC` symbol (index 2 in `.dynsym`) referenced by
        //     `R_X86_64_GLOB_DAT`, `R_X86_64_JUMP_SLOT`, and `R_X86_64_64` completely outside
        //     the certified function MUST be rejected fail-closed!
        for reloc_type in [R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_64] {
            let r_info = (2u64 << 32) | u64::from(reloc_type);
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dynsym_entries: vec![(
                        "evil_resolver".to_string(),
                        ifunc_info,
                        3,
                        0x1000,
                        code.len() as u64,
                    )],
                    rela_dyn_entries: vec![(outside_vaddr, r_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            let err = extract_elf_dynamic_symbol_text_loader_view_only(
                &elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES,
            )
            .unwrap_err();
            assert!(
                err.code == "E_PCC_ELF_IFUNC_FORBIDDEN"
                    || err.code == "E_PCC_ELF_RESOLVER_RELOCATION",
                "non-target IFUNC referenced by r_type={reloc_type} must fail closed, got {}",
                err.code
            );

            // Independently verify `scan_reloc_table` itself rejects the IFUNC symbol reference
            // with `E_PCC_ELF_RESOLVER_RELOCATION` even without the whole-table pre-scan!
            let parsed = parse_elf64_full(&elf).unwrap();
            let dynsym_sec = parsed
                .sections
                .iter()
                .find(|s| s.sh_type == SHT_DYNSYM)
                .unwrap();
            let mut rela_entry = Vec::with_capacity(ELF64_RELA_SIZE);
            rela_entry.extend_from_slice(&outside_vaddr.to_le_bytes());
            rela_entry.extend_from_slice(&r_info.to_le_bytes());
            rela_entry.extend_from_slice(&0i64.to_le_bytes());
            let mut reloc_budget = RelocScanBudget::new(parsed.file_len);
            let scan_err = scan_reloc_table(
                &rela_entry,
                ELF64_RELA_SIZE,
                ELF64_RELA_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym_sec),
                    fn_overlap: None,
                    policy: RelocTablePolicy::Relocatable,
                    relative_prefix: None,
                },
                &mut reloc_budget,
                ".rela.dyn",
            )
            .unwrap_err();
            assert_eq!(scan_err.code, "E_PCC_ELF_RESOLVER_RELOCATION");
        }

        // (b) Unreferenced non-target `STT_GNU_IFUNC` in `.dynsym` (no relocations at all)
        //     MUST be rejected fail-closed with `E_PCC_ELF_IFUNC_FORBIDDEN`!
        let unref_ifunc_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dynsym_entries: vec![(
                    "unreferenced_ifunc".to_string(),
                    ifunc_info,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&unref_ifunc_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unref_ifunc_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );

        // (c1) Noncanonical `SHT_RELA` stride (`sh_entsize = 32` with 32-byte padded entry)
        //      MUST be rejected fail-closed with `E_PCC_ELF_BAD_RELOC_STRIDE`!
        let mut padded_32 = Vec::with_capacity(32);
        padded_32.extend_from_slice(&outside_vaddr.to_le_bytes());
        padded_32.extend_from_slice(&u64::from(R_X86_64_RELATIVE).to_le_bytes());
        padded_32.extend_from_slice(&0i64.to_le_bytes());
        padded_32.extend_from_slice(&0u64.to_le_bytes()); // 8 bytes padding -> 32-byte stride!

        let bad_sht_stride = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_raw_bytes_override: Some(padded_32.clone()),
                rela_sh_entsize_override: Some(32),
                publish_dt_rela: false,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_sht_stride,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_STRIDE"
        );

        // (c2) Noncanonical `DT_RELAENT = 32` MUST be rejected fail-closed with
        //      `E_PCC_ELF_BAD_RELOC_STRIDE`!
        let bad_dt_stride = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_raw_bytes_override: Some(padded_32),
                rela_sh_entsize_override: Some(24),
                publish_dt_rela: true,
                dt_relaent_override: Some(32),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_dt_stride,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_STRIDE"
        );

        // (d) Symbol-referencing relocation (`R_X86_64_GLOB_DAT` / `R_X86_64_JUMP_SLOT`) with
        //     out-of-bounds `r_sym`:
        //     - In `ET_DYN`, `R_X86_64_GLOB_DAT` fails closed with `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`
        //       and `DT_JMPREL` fails closed with `E_PCC_ELF_FORBIDDEN_PLT_GOT`.
        //     - In `RelocTablePolicy::Relocatable` (`ET_REL`), out-of-bounds `r_sym` fails closed
        //       with `E_PCC_ELF_BAD_RELOC_SYMBOL`.
        let oob_r_info = (99u64 << 32) | u64::from(R_X86_64_GLOB_DAT);
        let oob_sym_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, oob_r_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_sym_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
        let parsed_oob = parse_elf64_full(&oob_sym_elf).unwrap();
        let dynsym_oob = parsed_oob
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let mut oob_rela_entry = Vec::with_capacity(ELF64_RELA_SIZE);
        oob_rela_entry.extend_from_slice(&outside_vaddr.to_le_bytes());
        oob_rela_entry.extend_from_slice(&oob_r_info.to_le_bytes());
        oob_rela_entry.extend_from_slice(&0i64.to_le_bytes());
        let mut oob_reloc_budget = RelocScanBudget::new(parsed_oob.file_len);
        assert_eq!(
            scan_reloc_table(
                &oob_rela_entry,
                ELF64_RELA_SIZE,
                ELF64_RELA_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym_oob),
                    fn_overlap: None,
                    policy: RelocTablePolicy::Relocatable,
                    relative_prefix: None,
                },
                &mut oob_reloc_budget,
                ".rela.text",
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_SYMBOL"
        );

        let oob_jmprel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(
                    outside_vaddr,
                    (42u64 << 32) | u64::from(R_X86_64_JUMP_SLOT),
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_jmprel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );
    }

    #[test]
    fn r19_p1_5_and_r18_p1_3_reloc_write_interval_copy_rejection_and_strict_sym_stride() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        // Certified function sits at [0x1000, 0x1005) and `text_section_start == 0x1000`.
        let fn_start: u64 = 0x1000;
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;

        // (a1) Relocation starting BEFORE `text_section_start` (`fn_start - 4 = 0x0ffc`) with an
        //      8-byte `R_X86_64_RELATIVE` writes [0x0ffc, 0x1004), spilling 4 bytes into
        //      [0x1000, 0x1005) -> MUST be rejected fail-closed with `E_PCC_RELOC_IN_FUNC`!
        let spill_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(fn_start - 4, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&spill_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELOC_IN_FUNC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // Loader-view `DT_JMPREL` is unconditionally rejected fail-closed (`E_PCC_ELF_FORBIDDEN_PLT_GOT`).
        let spill_jmprel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(
                    fn_start - 4,
                    (1u64 << 32) | u64::from(R_X86_64_JUMP_SLOT),
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_jmprel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );

        // (a2) 4-byte `R_X86_64_PC32` at `fn_start - 3` writes [0x0ffd, 0x1001) -> overlaps -> REJECT!
        let spill_4b_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(
                    fn_start - 3,
                    (1u64 << 32) | u64::from(R_X86_64_PC32),
                )],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_4b_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // (a3) 8-byte `R_X86_64_RELATIVE` at `fn_start - 8` writes [0x0ff8, 0x1000) -> strictly disjoint
        //      from `[fn_start, fn_end)` (does NOT trigger `E_PCC_RELOC_IN_FUNC`), and is rejected
        //      as a non-writable destination (`E_PCC_ELF_RELOC_NONWRITABLE_DEST`); while an 8-byte
        //      `R_X86_64_RELATIVE` (`r_sym == 0`) targeting writable `.got`/`.data` (`outside_vaddr`)
        //      succeeds (and symbol-referencing `R_X86_64_PC32` outside fn fails with
        //      `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`).
        let disjoint_unmapped_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(fn_start - 8, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_unmapped_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("8-byte reloc at unmapped [fn_start-8, fn_start) must fail as non-writable")
            .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
        let disjoint_writable_pc32_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(
                    outside_vaddr,
                    (1u64 << 32) | u64::from(R_X86_64_PC32),
                )],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_writable_pc32_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("symbol-referencing R_X86_64_PC32 in ET_DYN must fail closed")
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
        let disjoint_writable_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_writable_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("disjoint R_X86_64_RELATIVE in writable .got/.data must be accepted")
            .bytes,
            code
        );

        // (a4) Overflowing write interval (`r_offset = u64::MAX - 3` with 8-byte reloc) MUST fail
        //      closed with `E_PCC_ELF_RELOC_OVERFLOW`!
        let overflow_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(u64::MAX - 3, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overflow_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RELOC_OVERFLOW"
        );

        // (b) `R_X86_64_COPY` (5) MUST be rejected fail-closed with `E_PCC_ELF_UNSUPPORTED_RELOCATION`!
        let copy_r_info = (1u64 << 32) | u64::from(R_X86_64_COPY);
        let copy_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, copy_r_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&copy_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_UNSUPPORTED_RELOCATION"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &copy_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_UNSUPPORTED_RELOCATION"
        );

        // (c) Symbol tables (`.dynsym` AND `.symtab`) declaring `sh_entsize == 0` or
        //     `sh_entsize == 32` MUST be rejected fail-closed with `E_PCC_ELF_BAD_SYM_STRIDE`!
        for bad_entsize in [0u64, 32u64] {
            let bad_dynsym_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dynsym_sh_entsize_override: Some(bad_entsize),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_dynsym_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .dynsym sh_entsize={bad_entsize}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dynsym_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .dynsym sh_entsize={bad_entsize}"
            );

            let bad_symtab_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    symtab_sh_entsize_override: Some(bad_entsize),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_symtab_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .symtab sh_entsize={bad_entsize}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_symtab_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .symtab sh_entsize={bad_entsize}"
            );
        }
    }

    #[test]
    fn r21_pt_dynamic_requires_dt_null_terminator_and_mandatory_dt_syment() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 0. Valid baseline with DT_SYMTAB + DT_SYMENT(24) + DT_STRTAB + DT_NULL succeeds.
        let valid_elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_symbol_text(&valid_elf, "sum_ab")
                .expect("valid ET_DYN with DT_SYMENT=24 and DT_NULL must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid loader-view ET_DYN with DT_SYMENT=24 and DT_NULL must succeed")
            .bytes,
            code
        );

        // 1. R20 P1 #5: PT_DYNAMIC exhausting without explicit DT_NULL (0) terminator MUST fail
        //    closed with `E_PCC_ELF_DYNAMIC_UNTERMINATED`!
        let unterminated_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_null: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&unterminated_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_DYNAMIC_UNTERMINATED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unterminated_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_UNTERMINATED"
        );

        // 2. R18 residual: PT_DYNAMIC with DT_SYMTAB + DT_STRTAB + DT_NULL but missing DT_SYMENT
        //    MUST fail closed with `E_PCC_ELF_MISSING_DT_SYMENT`!
        let missing_syment_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_syment_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MISSING_DT_SYMENT"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_syment_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MISSING_DT_SYMENT"
        );

        // 3. Noncanonical DT_SYMENT (0, 16, 32) continues to fail closed with `E_PCC_ELF_BAD_SYM_STRIDE`.
        for bad_syment in [0u64, 16u64, 32u64] {
            let bad_syment_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_syment_override: Some(bad_syment),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_syment_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for DT_SYMENT={bad_syment}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_syment_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for DT_SYMENT={bad_syment}"
            );
        }
    }

    #[test]
    fn r21_p1_2_rejects_multiple_pt_dynamic_headers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Case A (Astra P1-2 PoC): first PT_DYNAMIC supplies DT_SYMENT=24 + DT_NULL,
        // second PT_DYNAMIC carries DT_SYMTAB + DT_STRTAB without DT_SYMENT.
        // Must fail closed with `E_PCC_ELF_MULTIPLE_PT_DYNAMIC` rather than merging tags.
        let split_syment_before = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                second_pt_dynamic: Some((
                    true,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_syment_before, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &split_syment_before,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );

        // Case B (reversed order): first PT_DYNAMIC omits DT_SYMENT, second supplies DT_SYMENT=24.
        // Counting PT_DYNAMIC headers first guarantees `E_PCC_ELF_MULTIPLE_PT_DYNAMIC` regardless of order.
        let split_syment_after = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                second_pt_dynamic: Some((
                    false,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_syment_after, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &split_syment_after,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );

        // Case C: even two individually well-formed PT_DYNAMIC headers must fail closed.
        let two_valid_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                second_pt_dynamic: Some((
                    false,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &two_valid_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
    }

    #[test]
    fn r21_p1_3_rejects_page_rounded_pt_load_overlap_and_page_incongruence() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // (a) Two PT_LOAD segments with strictly disjoint byte ranges:
        //     - [0x1000..0x1200) (PF_R | PF_X, p_offset=0x1000)
        //     - [0x1200..0x1400) (PF_R | PF_W, p_offset=0x1200)
        //     Both are 4 KiB page-congruent and byte-disjoint, yet share 4 KiB page 0x1000
        //     ([0x1000..0x2000)). Must be rejected fail-closed with `E_PCC_ELF_PAGE_OVERLAP`!
        let same_page_overlap = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x200),
                extra_pt_loads: vec![(4 | PF_W, 0x1200, 0x1200, 0x200, 0x200, 0x1000)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&same_page_overlap, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PAGE_OVERLAP"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &same_page_overlap,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_OVERLAP"
        );

        // (b) PT_LOAD with p_offset=0x1080, p_vaddr=0x1000 violates 4 KiB page congruence
        //     ((0x1080 & 0xfff) = 0x80 != (0x1000 & 0xfff) = 0x0).
        //     Must be rejected fail-closed with `E_PCC_ELF_PAGE_CONGRUENCE`!
        let bad_page_congruence = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_offset_override: Some(0x1080),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_page_congruence, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_page_congruence,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );

        // (c1) Non-power-of-two p_align (0x3000) on PT_LOAD -> `E_PCC_ELF_PAGE_CONGRUENCE`.
        let bad_non_pow2_align = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_align_override: Some(0x3000),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_non_pow2_align,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );

        // (c2) 4 KiB page-congruent (both 0 mod 0x1000) but violates p_align=0x2000 congruence
        //      (p_offset=0x1000 % 0x2000 == 0x1000 != p_vaddr=0x4000 % 0x2000 == 0).
        let bad_p_align_congruence = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_pt_loads: vec![(4, 0x1000, 0x4000, 0x100, 0x100, 0x2000)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_p_align_congruence,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );
    }

    #[test]
    fn r21_p1_4_rejects_forbidden_dynamic_dependency_and_audit_tags() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        for (tag_name, tag_val) in [
            ("DT_FILTER", DT_FILTER),
            ("DT_AUXILIARY", DT_AUXILIARY),
            ("DT_AUDIT", DT_AUDIT),
            ("DT_DEPAUDIT", DT_DEPAUDIT),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 1)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
                "expected E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP for {tag_name} (0x{tag_val:x})"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
                "expected E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP in loader-view-only mode for {tag_name} (0x{tag_val:x})"
            );
        }
    }

    #[test]
    fn r22_p1_1_rejects_zero_memsz_pt_load_headers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Reject ANY `PT_LOAD` program header with `p_memsz == 0 && p_filesz == 0` at both
        // page-aligned (`0x2000`, `0x4000`) and non-page-aligned (`0x1080`) addresses, since
        // glibc 2.40 computes `[align_down(vaddr), align_up(vaddr + filesz))` which still maps
        // a page at a non-page-aligned vaddr even when `p_memsz == 0 && p_filesz == 0`.
        for (label, p_offset, p_vaddr) in [
            ("page-aligned 0x2000", 0x2000u64, 0x2000u64),
            ("page-aligned 0x4000", 0x2000u64, 0x4000u64),
            ("non-page-aligned 0x1080", 0x1080u64, 0x1080u64),
            ("non-page-aligned 0x1080 offset=0", 0x0u64, 0x1080u64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_pt_loads: vec![(4 | PF_W, p_offset, p_vaddr, 0, 0, 0x1000)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_EMPTY_PT_LOAD",
                "expected E_PCC_ELF_EMPTY_PT_LOAD for {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_EMPTY_PT_LOAD",
                "expected E_PCC_ELF_EMPTY_PT_LOAD in loader-view-only mode for {label}"
            );
        }
    }

    #[test]
    fn r22_p1_2_validates_dt_relacount_and_dt_relcount_prefix_bounds_and_types() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr = SYNTHETIC_GOT_VADDR;
        let rel_r_info = u64::from(R_X86_64_RELATIVE);
        let glob_dat_r_info = (1u64 << 32) | u64::from(R_X86_64_GLOB_DAT);

        // (a) `DT_RELACOUNT` > `DT_RELASZ / 24` (and `u64::MAX` overflow) -> `E_PCC_ELF_BAD_RELACOUNT`.
        for bad_cnt in [2u64, u64::MAX] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                    publish_dt_rela: true,
                    extra_dyn_entries: vec![(DT_RELACOUNT, bad_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={bad_cnt} > DT_RELASZ/24"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELACOUNT"
            );
        }

        // (b) `DT_RELACOUNT = 0` or `1` with no `DT_RELA`/`DT_RELASZ` -> `E_PCC_ELF_BAD_RELACOUNT`.
        for missing_cnt in [0u64, 1u64] {
            let missing_rela_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(DT_RELACOUNT, missing_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&missing_rela_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={missing_cnt} without DT_RELA"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &missing_rela_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected loader-view E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={missing_cnt} without DT_RELA"
            );
        }

        // (c) `DT_RELACOUNT = 1` where entry 0 is `R_X86_64_GLOB_DAT` instead of `R_X86_64_RELATIVE`
        //     -> `E_PCC_ELF_BAD_RELACOUNT`.
        let wrong_type_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, glob_dat_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&wrong_type_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &wrong_type_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );

        // (c2) Duplicate `DT_RELACOUNT` tags -> `E_PCC_ELF_BAD_RELACOUNT`.
        let dup_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1), (DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_relacount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );

        // (d) Symmetric `DT_RELCOUNT` checks against `DT_REL`/`DT_RELSZ`:
        //     (d1) `DT_RELCOUNT` > `DT_RELSZ / 16` -> `E_PCC_ELF_BAD_RELCOUNT`.
        for bad_cnt in [2u64, u64::MAX] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                    extra_dyn_entries: vec![(DT_RELCOUNT, bad_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={bad_cnt} > DT_RELSZ/16"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELCOUNT"
            );
        }

        //     (d2) `DT_RELCOUNT = 0` or `1` with no `DT_REL`/`DT_RELSZ` -> `E_PCC_ELF_BAD_RELCOUNT`.
        for missing_cnt in [0u64, 1u64] {
            let missing_rel_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(DT_RELCOUNT, missing_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&missing_rel_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={missing_cnt} without DT_REL"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &missing_rel_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected loader-view E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={missing_cnt} without DT_REL"
            );
        }

        //     (d3) `DT_RELCOUNT = 1` where entry 0 is `R_X86_64_GLOB_DAT` -> `E_PCC_ELF_BAD_RELCOUNT`.
        let wrong_type_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, glob_dat_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &wrong_type_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELCOUNT"
        );

        //     (d4) Duplicate `DT_RELCOUNT` tags -> `E_PCC_ELF_BAD_RELCOUNT`.
        let dup_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1), (DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELCOUNT"
        );

        // (e) Valid `DT_RELACOUNT = 1` with 1 `R_X86_64_RELATIVE` entry outside certified fn -> ACCEPTED!
        let valid_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_relacount_elf, "sum_ab")
                .expect("valid DT_RELACOUNT=1 with 1 R_X86_64_RELATIVE entry must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relacount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid loader-view DT_RELACOUNT=1 must succeed")
            .bytes,
            code
        );

        // (e2) Valid `DT_RELACOUNT = 1` with 1 `R_X86_64_RELATIVE` prefix entry followed by
        //      a non-relative `R_X86_64_NONE` entry outside certified fn -> ACCEPTED!
        let valid_relacount_mixed_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, rel_r_info),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relacount_mixed_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELACOUNT=1 prefix followed by R_X86_64_NONE outside fn must succeed")
            .bytes,
            code
        );

        // (e3) Valid `DT_RELCOUNT = 1` with 1 `R_X86_64_RELATIVE` entry outside certified fn -> ACCEPTED!
        let valid_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELCOUNT=1 with 1 R_X86_64_RELATIVE entry must succeed")
            .bytes,
            code
        );

        // (e4) Valid `DT_RELACOUNT = 0` WITH `DT_RELA`/`DT_RELASZ` and `DT_RELCOUNT = 0` WITH
        //      `DT_REL`/`DT_RELSZ` (carrying self-contained `R_X86_64_NONE`) are accepted cleanly.
        let valid_zero_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, u64::from(R_X86_64_NONE))],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_zero_relacount_elf, "sum_ab")
                .expect("valid DT_RELACOUNT=0 with DT_RELA/DT_RELASZ must succeed")
                .bytes,
            code
        );
        let valid_zero_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, u64::from(R_X86_64_NONE))],
                extra_dyn_entries: vec![(DT_RELCOUNT, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_zero_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELCOUNT=0 with DT_REL/DT_RELSZ must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r23_p2_2_elf_phnum_validates_extent_before_allocation() {
        // Build a tiny 192-byte ELF64 buffer (64B Ehdr + 2 * 64B Shdr) whose extended program
        // header count (`e_phnum = PN_XNUM = 0xffff`, `shdr[0].sh_info = 0x1000_0000`) claims
        // 268,435,456 program headers (~15 GiB of Elf64Phdr!). Validation MUST fail cleanly
        // BEFORE any `Vec::with_capacity(phnum)` allocation:
        // - For `ET_DYN`/`ET_EXEC` (R31 P0), `PN_XNUM` fails closed unconditionally with
        //   `E_PCC_ELF_PN_XNUM_FORBIDDEN` BEFORE consulting section header 0.
        // - For `ET_REL`, extent bounds reject with `E_PCC_NOT_ELF64` before allocation.
        let build_tiny_xnum_elf =
            |e_type: u16, phoff: u64, phentsize: u16, sh0_info_phnum: u32| -> Vec<u8> {
                let mut buf = vec![0u8; ELF64_EHDR_SIZE + 2 * ELF64_SHDR_MIN_SIZE];
                buf[0..4].copy_from_slice(&ELF_MAGIC);
                buf[4] = ELFCLASS64;
                buf[5] = ELFDATA2LSB;
                buf[6] = EV_CURRENT;
                buf[16..18].copy_from_slice(&e_type.to_le_bytes());
                buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
                buf[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
                buf[32..40].copy_from_slice(&phoff.to_le_bytes());
                buf[40..48].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_shoff = 64
                buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
                buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
                buf[56..58].copy_from_slice(&PN_XNUM.to_le_bytes()); // e_phnum = 0xffff
                buf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes()); // e_shentsize
                buf[60..62].copy_from_slice(&2u16.to_le_bytes()); // e_shnum = 2
                buf[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx = 1
                // Section header 0 starts at offset 64; sh_info is at +44..+48.
                let sh0_base = ELF64_EHDR_SIZE;
                buf[sh0_base + 44..sh0_base + 48].copy_from_slice(&sh0_info_phnum.to_le_bytes());
                buf
            };

        // ET_DYN / ET_EXEC: unconditional PN_XNUM rejection before consulting section 0 or allocating.
        for e_type in [ET_DYN, ET_EXEC] {
            let dyn_xnum = build_tiny_xnum_elf(e_type, 64, 56, 0x1000_0000);
            assert_eq!(
                parse_elf64_full(&dyn_xnum).unwrap_err().code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN"
            );
            assert_eq!(
                extract_elf_symbol_text(&dyn_xnum, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN"
            );
        }

        // ET_REL: extended phnum=0x1000_0000 validates bounds before allocation (no OOM).
        let oob_elf = build_tiny_xnum_elf(ET_REL, 64, 56, 0x1000_0000);
        let err_oob = parse_elf64_full(&oob_elf)
            .expect_err("extended phnum=0x1000_0000 on tiny buffer must reject before allocation");
        assert_eq!(err_oob.code, "E_PCC_NOT_ELF64");
        assert_eq!(
            extract_elf_symbol_text(&oob_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_NOT_ELF64"
        );

        let null_phoff_elf = build_tiny_xnum_elf(ET_REL, 0, 56, 0x1000_0000);
        let err_null = parse_elf64_full(&null_phoff_elf)
            .expect_err("non-zero extended phnum with e_phoff=0 must reject before allocation");
        assert_eq!(err_null.code, "E_PCC_NOT_ELF64");

        for bad_phentsize in [0u16, 40u16, 64u16] {
            let bad_ent_elf = build_tiny_xnum_elf(ET_REL, 64, bad_phentsize, 0x1000_0000);
            let err_ent = parse_elf64_full(&bad_ent_elf)
                .expect_err("non-56 e_phentsize must reject before allocation");
            assert_eq!(err_ent.code, "E_PCC_NOT_ELF64");
        }
    }

    #[test]
    fn r27_p1_a_validates_dt_hash_and_dt_gnu_hash_dynsym_extent() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        let encode_sysv_hash = |nbucket: u32, nchain: u32, buckets: &[u32], chains: &[u32]| {
            let mut buf = Vec::with_capacity(8 + (buckets.len() + chains.len()) * 4);
            buf.extend_from_slice(&nbucket.to_le_bytes());
            buf.extend_from_slice(&nchain.to_le_bytes());
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };

        let encode_gnu_hash =
            |nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32, bloom: &[u64], buckets: &[u32], chains: &[u32]| {
                let mut buf = Vec::with_capacity(
                    16 + bloom.len() * 8 + (buckets.len() + chains.len()) * 4,
                );
                buf.extend_from_slice(&nbuckets.to_le_bytes());
                buf.extend_from_slice(&symoffset.to_le_bytes());
                buf.extend_from_slice(&bloom_size.to_le_bytes());
                buf.extend_from_slice(&bloom_shift.to_le_bytes());
                for &w in bloom {
                    buf.extend_from_slice(&w.to_le_bytes());
                }
                for &b in buckets {
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                for &c in chains {
                    buf.extend_from_slice(&c.to_le_bytes());
                }
                buf
            };

        // Construct a hidden trailing `STT_GNU_IFUNC` symbol (24 bytes) placed right after
        // `SHT_DYNSYM` inside mapped RO `PT_LOAD` memory without increasing `SHT_DYNSYM.sh_size`.
        let mut hidden_ifunc_sym = Vec::with_capacity(ELF64_SYM_SIZE);
        hidden_ifunc_sym.extend_from_slice(&1u32.to_le_bytes()); // st_name -> "sum_ab"
        hidden_ifunc_sym.push((1u8 << 4) | STT_GNU_IFUNC); // STB_GLOBAL | STT_GNU_IFUNC
        hidden_ifunc_sym.push(0); // st_other
        hidden_ifunc_sym.extend_from_slice(&3u16.to_le_bytes()); // shndx = .text
        hidden_ifunc_sym.extend_from_slice(&0x1000u64.to_le_bytes()); // st_value
        hidden_ifunc_sym.extend_from_slice(&(code.len() as u64).to_le_bytes()); // st_size

        // 1. DT_HASH.nchain > SHT_DYNSYM.sh_size / 24 (hiding a trailing STT_GNU_IFUNC symbol!)
        //    MUST fail closed with `E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`.
        let hidden_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_hash_raw_override: Some(encode_sysv_hash(1, 3, &[1], &[0, 2, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&hidden_dt_hash_elf, "sum_ab")
                .expect_err("DT_HASH.nchain > dynsym_count hiding IFUNC must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &hidden_dt_hash_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_HASH.nchain > dynsym_count must fail closed")
            .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 1b. DT_HASH.nchain < SHT_DYNSYM.sh_size / 24 also fails closed.
        let short_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 1, &[0], &[0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&short_dt_hash_elf, "sum_ab")
                .expect_err("DT_HASH.nchain < dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 2. DT_HASH bucket or chain pointing >= nchain MUST be rejected (`E_PCC_ELF_BAD_DYNSYM_HASH`).
        let bad_bucket_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[2], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_bucket_hash_elf, "sum_ab")
                .expect_err("DT_HASH bucket >= nchain must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let bad_chain_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[1], &[0, 2])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_chain_hash_elf, "sum_ab")
                .expect_err("DT_HASH chain >= nchain must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 2b. Duplicate DT_HASH and nbucket == 0 fail closed (`E_PCC_ELF_BAD_DYNSYM_HASH`).
        let dup_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_HASH, 0x100)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_dt_hash_elf, "sum_ab")
                .expect_err("duplicate DT_HASH must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let zero_bucket_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(0, 2, &[], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&zero_bucket_hash_elf, "sum_ab")
                .expect_err("DT_HASH nbucket == 0 must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 3. DT_GNU_HASH bucket pointing >= dynsym_count (to hidden trailing IFUNC) MUST fail closed.
        let gnu_oob_bucket_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    6,
                    &[0xffff_ffff_ffff_ffff],
                    &[2],
                    &[0x1234_5678, 0x1234_5679],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_oob_bucket_elf, "sum_ab")
                .expect_err("DT_GNU_HASH bucket >= dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 3b. DT_GNU_HASH chain missing stop bit so chain walks past dynsym_count into hidden IFUNC
        //     MUST fail closed with `E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`.
        let gnu_no_stop_bit_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    6,
                    &[0xffff_ffff_ffff_ffff],
                    &[1],
                    &[0x1234_5678, 0x1234_5679], // chain[0] LSB=0 -> walks to hidden sym 2!
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_no_stop_bit_elf, "sum_ab")
                .expect_err("DT_GNU_HASH chain missing stop bit must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &gnu_no_stop_bit_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_GNU_HASH missing stop bit must fail closed")
            .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 3c. DT_GNU_HASH symoffset > dynsym_count fails closed (`E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`),
        //     and bloom_size == 0 / bucket < symoffset / overlapping buckets / duplicate DT_GNU_HASH fail closed.
        let gnu_bad_symoffset_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(1, 3, 1, 6, &[1], &[0], &[])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_bad_symoffset_elf, "sum_ab")
                .expect_err("DT_GNU_HASH symoffset > dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        let gnu_zero_bloom_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(1, 1, 0, 6, &[], &[1], &[1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_zero_bloom_elf, "sum_ab")
                .expect_err("DT_GNU_HASH bloom_size == 0 must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let gnu_overlapping_buckets_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    2,
                    1,
                    1,
                    6,
                    &[1],
                    &[1, 1],
                    &[0x1234_5679],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_overlapping_buckets_elf, "sum_ab")
                .expect_err("DT_GNU_HASH overlapping buckets must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 4. PT_DYNAMIC with DT_SYMTAB lacking BOTH DT_HASH and DT_GNU_HASH MUST fail closed
        //    with `E_PCC_ELF_MISSING_DYNSYM_HASH`.
        let missing_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_hash_elf, "sum_ab")
                .expect_err("DT_SYMTAB without DT_HASH or DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_MISSING_DYNSYM_HASH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_hash_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_SYMTAB without hash table must fail closed")
            .code,
            "E_PCC_ELF_MISSING_DYNSYM_HASH"
        );

        // 5. Valid DT_HASH-only, valid DT_GNU_HASH-only (including multi-symbol chain),
        //    and valid BOTH DT_HASH + DT_GNU_HASH matching dynsym_count MUST succeed!
        let valid_sysv_elf =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_symbol_text(&valid_sysv_elf, "sum_ab")
                .expect("valid DT_HASH matching dynsym_count must succeed")
                .bytes,
            code
        );

        let h_sum = gnu_hash(b"sum_ab");
        let h_helper = gnu_hash(b"helper_fn");
        let bloom_shift: u32 = 6;
        let bloom_bits = |h: u32| (1u64 << (u64::from(h) % 64)) | (1u64 << ((u64::from(h) >> bloom_shift) % 64));
        let gnu_bloom_multi = bloom_bits(h_sum) | bloom_bits(h_helper);
        let (gnu_buckets_multi, gnu_chains_multi) = if (h_sum % 2) == (h_helper % 2) {
            let mut b = [0u32; 2];
            b[(h_sum % 2) as usize] = 1;
            (b, [h_sum & !1u32, (h_helper & !1u32) | 1u32])
        } else {
            let mut b = [0u32; 2];
            b[(h_sum % 2) as usize] = 1;
            b[(h_helper % 2) as usize] = 2;
            (b, [(h_sum & !1u32) | 1u32, (h_helper & !1u32) | 1u32])
        };
        let valid_gnu_only_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                extra_dynsym_entries: vec![(
                    "helper_fn".to_string(),
                    (1u8 << 4) | 2u8, // STB_GLOBAL | STT_FUNC
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    2,
                    1,
                    1,
                    bloom_shift,
                    &[gnu_bloom_multi],
                    &gnu_buckets_multi,
                    &gnu_chains_multi,
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_gnu_only_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_GNU_HASH matching 3-symbol .dynsym must succeed")
            .bytes,
            code
        );

        let valid_both_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[bloom_bits(h_sum)],
                    &[1],
                    &[(h_sum & !1u32) | 1u32], // exact gnu_hash("sum_ab") + stop bit at sym 1
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_both_elf, "sum_ab")
                .expect("valid DT_HASH + DT_GNU_HASH matching dynsym_count must succeed")
                .bytes,
            code
        );

        // 5b. Valid DT_HASH paired with mismatched DT_GNU_HASH STILL fails closed!
        let mixed_mismatch_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[bloom_bits(h_sum)],
                    &[1],
                    &[h_sum & !1u32, (h_sum & !1u32) | 1u32], // missing stop bit on sym 1
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&mixed_mismatch_elf, "sum_ab")
                .expect_err("valid DT_HASH + mismatched DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
    }

    #[test]
    fn r29_p1_2_loader_equivalent_hash_lookup_and_sysv_cycle_rejection() {
        // Known glibc reference vectors for SysV `elf_hash` and GNU `gnu_hash`.
        assert_eq!(elf_hash(b""), 0);
        assert_eq!(elf_hash(b"printf"), 0x0779_05a6);
        assert_eq!(gnu_hash(b""), 5381);
        assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);

        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let encode_sysv_hash = |nbucket: u32, nchain: u32, buckets: &[u32], chains: &[u32]| {
            let mut buf = Vec::with_capacity(8 + (buckets.len() + chains.len()) * 4);
            buf.extend_from_slice(&nbucket.to_le_bytes());
            buf.extend_from_slice(&nchain.to_le_bytes());
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };
        let encode_gnu_hash =
            |nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32, bloom: &[u64], buckets: &[u32], chains: &[u32]| {
                let mut buf = Vec::with_capacity(
                    16 + bloom.len() * 8 + (buckets.len() + chains.len()) * 4,
                );
                buf.extend_from_slice(&nbuckets.to_le_bytes());
                buf.extend_from_slice(&symoffset.to_le_bytes());
                buf.extend_from_slice(&bloom_size.to_le_bytes());
                buf.extend_from_slice(&bloom_shift.to_le_bytes());
                for &w in bloom {
                    buf.extend_from_slice(&w.to_le_bytes());
                }
                for &b in buckets {
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                for &c in chains {
                    buf.extend_from_slice(&c.to_le_bytes());
                }
                buf
            };

        let h_gnu = gnu_hash(b"sum_ab");
        let bloom_shift: u32 = 6;
        let bit1 = 1u64 << (u64::from(h_gnu) % 64);
        let bit2 = 1u64 << ((u64::from(h_gnu) >> bloom_shift) % 64);
        assert_ne!(bit1, bit2, "test symbol sum_ab should set two distinct bloom bits");
        let full_bloom = bit1 | bit2;

        // (a) GNU-only ELF with mismatched chain hash MUST fail closed (`E_PCC_ELF_HASH_LOOKUP_MISMATCH`).
        let gnu_bad_chain_hash = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[((h_gnu ^ 0x0010_0000) & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_bad_chain_hash, "sum_ab")
                .expect_err("GNU-only ELF with mismatched chain hash must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &gnu_bad_chain_hash,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view GNU-only ELF with mismatched chain hash must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );

        // (b) GNU-only ELF with missing bloom bit (either bit1 or bit2 cleared) MUST fail closed.
        for (label, partial_bloom) in [("missing bit1", bit2), ("missing bit2", bit1), ("zero bloom", 0u64)] {
            let gnu_missing_bloom = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                        1,
                        1,
                        1,
                        bloom_shift,
                        &[partial_bloom],
                        &[1],
                        &[(h_gnu & !1u32) | 1u32],
                    )),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &gnu_missing_bloom,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU-only ELF with missing bloom bit must fail closed")
                .code,
                "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                "expected E_PCC_ELF_HASH_LOOKUP_MISMATCH for {label}"
            );
        }

        // (c) SysV DT_HASH with a self-cycle (`chains[1] = 1`), 2-cycle (`1 -> 2 -> 1`), or
        //     cross-bucket converging chains MUST fail closed with `E_PCC_ELF_SYSV_HASH_CYCLE`.
        let sysv_self_cycle = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[1], &[0, 1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sysv_self_cycle, "sum_ab")
                .expect_err("SysV DT_HASH self-cycle chains[1]=1 must fail closed")
                .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );
        let sysv_two_cycle = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dynsym_entries: vec![(
                    "helper_fn".to_string(),
                    (1u8 << 4) | 2u8,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                dt_hash_raw_override: Some(encode_sysv_hash(1, 3, &[1], &[0, 2, 1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_two_cycle,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("SysV DT_HASH 2-node cycle 1->2->1 must fail closed")
            .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );
        let sysv_converging_buckets = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &[1, 1], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sysv_converging_buckets, "sum_ab")
                .expect_err("SysV DT_HASH cross-bucket revisited node must fail closed")
                .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );

        // (d) SysV DT_HASH with `nbucket = 2` placing `sum_ab` in the WRONG bucket MUST fail
        //     closed with `E_PCC_ELF_HASH_LOOKUP_MISMATCH`, while the RIGHT bucket succeeds.
        let right_bucket = (elf_hash(b"sum_ab") % 2) as usize;
        let wrong_bucket = 1 - right_bucket;
        let mut wrong_buckets = [0u32; 2];
        wrong_buckets[wrong_bucket] = 1;
        let sysv_wrong_bucket = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &wrong_buckets, &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_wrong_bucket,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("SysV DT_HASH placing fn_name in wrong bucket must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );

        let mut right_buckets = [0u32; 2];
        right_buckets[right_bucket] = 1;
        let sysv_right_bucket = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &right_buckets, &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_right_bucket,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("SysV DT_HASH placing fn_name in exact elf_hash%2 bucket must succeed")
            .bytes,
            code
        );

        // (e) When BOTH DT_HASH and DT_GNU_HASH are present, mismatching EITHER fails closed!
        let both_bad_gnu = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[((h_gnu ^ 0x0001_0000) & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&both_bad_gnu, "sum_ab")
                .expect_err("valid DT_HASH + mismatching DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
        let both_bad_sysv = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &wrong_buckets, &[0, 0])),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[(h_gnu & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&both_bad_sysv, "sum_ab")
                .expect_err("mismatching DT_HASH + valid DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
    }

    #[test]
    fn r29_p1_3_reloc_dest_writable_and_disjoint_from_loader_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let rel_info = u64::from(R_X86_64_RELATIVE);

        // Baseline valid relocation targeting dedicated RW `.got`/`.data` slot succeeds, and
        // R_X86_64_NONE anywhere is ignored.
        let valid_reloc_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (0x0, u64::from(R_X86_64_NONE)),
                    (SYNTHETIC_GOT_VADDR, rel_info),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_reloc_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("R_X86_64_NONE + writable non-metadata relocation must succeed")
            .bytes,
            code
        );

        // (a) Relocation targeting `PT_DYNAMIC` (inside RW PT_LOAD at 0x2000) MUST fail closed
        //     with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`.
        let overwrite_pt_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(0x2000, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&overwrite_pt_dyn, "sum_ab")
                .expect_err("relocation targeting PT_DYNAMIC must fail closed")
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overwrite_pt_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view relocation targeting PT_DYNAMIC must fail closed")
            .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );

        // (b) Relocation targeting `.rela.dyn` (`DT_RELA`) itself inside RW PT_LOAD MUST fail
        //     closed with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`.
        let parsed_valid = parse_elf64_full(&valid_reloc_elf).unwrap();
        let rela_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .unwrap()
            .sh_addr;
        let overwrite_rela_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(rela_vaddr, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overwrite_rela_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("relocation targeting .rela.dyn/DT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );

        // (c) Relocation targeting read-only `PT_LOAD` metadata (ELF header at 0x0, phdrs at 0x40,
        //     `.dynsym`, `.dynstr`, `.hash`) MUST fail closed with `E_PCC_ELF_RELOC_NONWRITABLE_DEST`.
        let dynsym_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap()
            .sh_addr;
        let dynstr_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.name == ".dynstr")
            .unwrap()
            .sh_addr;
        let dyn_sec = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNAMIC)
            .unwrap();
        let dyn_info = scan_dynamic_entries(dyn_sec.data).unwrap();
        let hash_vaddr = dyn_info.dt_hash.unwrap();

        for (label, target_vaddr) in [
            ("ELF header (RO)", 0x0u64),
            ("Program headers (RO)", 0x40u64),
            (".dynsym (RO)", dynsym_vaddr),
            (".dynstr (RO)", dynstr_vaddr),
            ("DT_HASH (RO)", hash_vaddr),
        ] {
            let ro_target_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(target_vaddr, rel_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &ro_target_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("relocation targeting RO PT_LOAD metadata must fail closed")
                .code,
                "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
                "expected E_PCC_ELF_RELOC_NONWRITABLE_DEST for {label} at 0x{target_vaddr:x}"
            );

            // (d) Even if an adversarial ELF marks PT_LOAD[0] as writable (PF_R | PF_W),
            //     targeting ELF header / phdrs / `.dynsym` / `.dynstr` / `DT_HASH` STILL fails
            //     closed with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`!
            let mut rw_meta_elf = ro_target_elf;
            // PT_LOAD[0] is phdr index 0 at file offset 64; p_flags is at +4..+8.
            rw_meta_elf[ELF64_EHDR_SIZE + 4..ELF64_EHDR_SIZE + 8]
                .copy_from_slice(&(4u32 | PF_W).to_le_bytes());
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rw_meta_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("relocation targeting RW-mapped loader metadata must fail closed")
                .code,
                "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA",
                "expected E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA for RW-mapped {label} at 0x{target_vaddr:x}"
            );
        }

        // (e) Relocation targeting RX PT_LOAD outside certified function (`0x1010` inside extended
        //     RX segment [0x1000, 0x1100)) MUST fail closed with `E_PCC_ELF_RELOC_NONWRITABLE_DEST`.
        let rx_outside_fn_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x100),
                rela_dyn_entries: vec![(0x1010, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &rx_outside_fn_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("relocation targeting RX PT_LOAD outside fn must fail closed")
            .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
    }

    #[test]
    fn r29_p1_4_rejects_dt_init_and_dt_fini_unconditionally_even_when_zero() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // glibc dispatches `DT_INIT` and `DT_FINI` on tag PRESENCE (`load_bias + d_val`), so
        // `d_val == 0` invokes `load_bias + 0`! All init/preinit/fini tags MUST fail closed
        // unconditionally on tag presence even when `d_val == 0`.
        for (tag_name, tag_val, expected_code) in [
            ("DT_INIT (d_val=0)", DT_INIT, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_INIT_ARRAY (d_val=0)", DT_INIT_ARRAY, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_INIT_ARRAYSZ (d_val=0)", DT_INIT_ARRAYSZ, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_PREINIT_ARRAY (d_val=0)", DT_PREINIT_ARRAY, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_PREINIT_ARRAYSZ (d_val=0)", DT_PREINIT_ARRAYSZ, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_FINI (d_val=0)", DT_FINI, "E_PCC_UNVERIFIED_FINI_ARRAY"),
            ("DT_FINI_ARRAY (d_val=0)", DT_FINI_ARRAY, "E_PCC_UNVERIFIED_FINI_ARRAY"),
            ("DT_FINI_ARRAYSZ (d_val=0)", DT_FINI_ARRAYSZ, "E_PCC_UNVERIFIED_FINI_ARRAY"),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 0)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab")
                    .expect_err("zero-valued init/fini dynamic tag must fail closed")
                    .code,
                expected_code,
                "expected {expected_code} for {tag_name}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view zero-valued init/fini dynamic tag must fail closed")
                .code,
                expected_code,
                "expected loader-view {expected_code} for {tag_name}"
            );
        }
    }

    #[test]
    fn r30_p1_a_strict_closed_dynamic_tag_allowlist_and_duplicate_rejection() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. PLT/GOT setup & rewrite tags MUST fail closed with `E_PCC_ELF_FORBIDDEN_PLT_GOT`.
        for (tag_name, tag_val, d_val) in [
            ("DT_PLTGOT", DT_PLTGOT, SYNTHETIC_GOT_VADDR),
            ("DT_JMPREL", DT_JMPREL, SYNTHETIC_GOT_VADDR),
            ("DT_PLTRELSZ", DT_PLTRELSZ, 0),
            ("DT_PLTREL", DT_PLTREL, DT_RELA as u64),
            ("DT_BIND_NOW", DT_BIND_NOW, 0),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, d_val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("PLT/GOT dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_FORBIDDEN_PLT_GOT",
                "expected E_PCC_ELF_FORBIDDEN_PLT_GOT for {tag_name}"
            );
        }

        // 2. Symbol versioning dynamic tags MUST fail closed with `E_PCC_ELF_UNSUPPORTED_VERSION_META`.
        for (tag_name, tag_val) in [
            ("DT_VERSYM", DT_VERSYM),
            ("DT_VERDEF", DT_VERDEF),
            ("DT_VERDEFNUM", DT_VERDEFNUM),
            ("DT_VERNEED", DT_VERNEED),
            ("DT_VERNEEDNUM", DT_VERNEEDNUM),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 0)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU version dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                "expected E_PCC_ELF_UNSUPPORTED_VERSION_META for {tag_name}"
            );
        }

        // 3. `DT_FLAGS` with `DF_TEXTREL` preserves `E_PCC_TEXTREL_FORBIDDEN`;
        //    any other `DT_FLAGS` (including 0 or `DF_BIND_NOW=8`), `DT_FLAGS_1`, and any
        //    unrecognized dynamic tag MUST fail closed with `E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG`.
        let df_textrel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_FLAGS, DF_TEXTREL)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &df_textrel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_TEXTREL_FORBIDDEN"
        );

        for (label, tag, val) in [
            ("DT_FLAGS(0)", DT_FLAGS, 0u64),
            ("DT_FLAGS(DF_BIND_NOW)", DT_FLAGS, 0x8u64),
            ("DT_FLAGS_1(0)", DT_FLAGS_1, 0u64),
            ("DT_FLAGS_1(DF_1_NOW)", DT_FLAGS_1, 0x1u64),
            ("DT_SONAME(14)", 14i64, 0u64),
            ("DT_RPATH(15)", 15i64, 0u64),
            ("DT_SYMBOLIC(16)", 16i64, 0u64),
            ("DT_RUNPATH(29)", 29i64, 0u64),
            ("unknown(0x1234)", 0x1234i64, 0xdead_beefu64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag, val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-allowlisted dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
                "expected E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG for {label}"
            );
        }

        // 4. Duplicate single-valued allowlisted dynamic tags MUST fail closed with
        //    `E_PCC_ELF_DUPLICATE_DYNAMIC_TAG`.
        for (label, dup_tag, dup_val) in [
            ("duplicate DT_SYMTAB", DT_SYMTAB, 0x200u64),
            ("duplicate DT_STRTAB", DT_STRTAB, 0x200u64),
            ("duplicate DT_STRSZ", DT_STRSZ, 16u64),
            ("duplicate DT_SYMENT", DT_SYMENT, ELF64_SYM_SIZE as u64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(dup_tag, dup_val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("duplicate dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG",
                "expected E_PCC_ELF_DUPLICATE_DYNAMIC_TAG for {label}"
            );
        }
    }

    #[test]
    fn r30_p1_b_exact_gnu_bloom_filter_geometry() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let build_gnu = |nbuckets: u32,
                         symoffset: u32,
                         bloom_size: u32,
                         bloom_shift: u32,
                         bloom: &[u64],
                         buckets: &[u32],
                         chains: &[u32]| {
            let mut buf = Vec::new();
            buf.extend_from_slice(&nbuckets.to_le_bytes());
            buf.extend_from_slice(&symoffset.to_le_bytes());
            buf.extend_from_slice(&bloom_size.to_le_bytes());
            buf.extend_from_slice(&bloom_shift.to_le_bytes());
            for &w in bloom {
                buf.extend_from_slice(&w.to_le_bytes());
            }
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };

        let h_gnu = gnu_hash(b"sum_ab");

        // 1. Non-power-of-two `bloom_size` (e.g., 3 and 6) -> `E_PCC_ELF_BAD_DYNSYM_HASH`.
        for bad_bloom_size in [3u32, 6u32] {
            let gnu_raw = build_gnu(
                1,
                1,
                bad_bloom_size,
                6,
                &vec![u64::MAX; bad_bloom_size as usize],
                &[1],
                &[h_gnu | 1],
            );
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-power-of-two bloom_size must fail closed")
                .code,
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "expected E_PCC_ELF_BAD_DYNSYM_HASH for bloom_size={bad_bloom_size}"
            );
        }

        // 2. `bloom_shift >= 32` (e.g., 32, 40, 63) -> `E_PCC_ELF_BAD_DYNSYM_HASH`.
        for bad_shift in [32u32, 40u32, 63u32] {
            let gnu_raw = build_gnu(1, 1, 1, bad_shift, &[u64::MAX], &[1], &[h_gnu | 1]);
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("bloom_shift >= 32 must fail closed")
                .code,
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "expected E_PCC_ELF_BAD_DYNSYM_HASH for bloom_shift={bad_shift}"
            );
        }

        // 3. Exact power-of-two `bloom_size = 2` with `bloom_shift = 26` using exact glibc math:
        //    `word_idx = ((h / 64) as usize) & (bloom_size - 1)`, `h2 = h >> bloom_shift` (u32),
        //    `mask = (1u64 << (h % 64)) | (1u64 << (h2 % 64))`.
        let bloom_size: u32 = 2;
        let bloom_shift: u32 = 26;
        let word_idx = ((h_gnu / 64) as usize) & ((bloom_size as usize) - 1);
        let h2: u32 = h_gnu >> bloom_shift;
        let mask: u64 = (1u64 << (h_gnu % 64)) | (1u64 << (h2 % 64));
        let mut bloom = vec![0u64; bloom_size as usize];
        bloom[word_idx] = mask;
        let valid_gnu = build_gnu(1, 1, bloom_size, bloom_shift, &bloom, &[1], &[h_gnu | 1]);
        let valid_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(valid_gnu),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("exact glibc power-of-two bloom geometry must succeed")
            .bytes,
            code
        );

        // Put the mask in the OTHER bloom word -> must miss bloom filter (`E_PCC_ELF_HASH_LOOKUP_MISMATCH`).
        let mut wrong_word_bloom = vec![0u64; bloom_size as usize];
        wrong_word_bloom[word_idx ^ 1] = mask;
        let miss_gnu = build_gnu(
            1,
            1,
            bloom_size,
            bloom_shift,
            &wrong_word_bloom,
            &[1],
            &[h_gnu | 1],
        );
        let miss_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(miss_gnu),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &miss_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("wrong bloom word index must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
    }

    #[test]
    fn r30_p1_c_strict_export_eligibility_and_version_section_rejection() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Target symbol in `.dynsym` with non-default visibility (`STV_HIDDEN`, `STV_INTERNAL`,
        //    `STV_PROTECTED`), non-global binding (`STB_LOCAL`), or non-function type (`STT_OBJECT`)
        //    MUST fail closed with `E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC`.
        for (label, sym_info, sym_other) in [
            ("STV_HIDDEN", (STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN),
            ("STV_INTERNAL", (STB_GLOBAL << 4) | STT_FUNC, STV_INTERNAL),
            ("STV_PROTECTED", (STB_GLOBAL << 4) | STT_FUNC, STV_PROTECTED),
            ("STB_LOCAL", (STB_LOCAL << 4) | STT_FUNC, STV_DEFAULT),
            ("STT_OBJECT", (STB_GLOBAL << 4) | STT_OBJECT, STV_DEFAULT),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    sym_info,
                    sym_other,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-exported or non-func target in .dynsym must fail closed")
                .code,
                "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
                "expected E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC for .dynsym {label}"
            );
        }

        // 2. Non-default / non-global / non-func target in `.symtab` of a dynamic ELF ALSO fails closed!
        let bad_symtab_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                symtab_target_info_other: Some(((STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN)),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_symtab_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("STV_HIDDEN target in .symtab must fail closed")
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 3. Direct unit test of SysV `DT_HASH` and GNU `DT_GNU_HASH` lookup helpers:
        //    hidden/internal/local symbols MUST NOT be treated as loader hits!
        for (label, sym_info, sym_other) in [
            ("STV_HIDDEN", (STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN),
            ("STV_INTERNAL", (STB_GLOBAL << 4) | STT_FUNC, STV_INTERNAL),
            ("STB_LOCAL", (STB_LOCAL << 4) | STT_FUNC, STV_DEFAULT),
        ] {
            let h_gnu = gnu_hash(b"sum_ab");
            let bloom_shift: u32 = 6;
            let h2: u32 = h_gnu >> bloom_shift;
            let bloom_mask = (1u64 << (h_gnu % 64)) | (1u64 << (h2 % 64));
            let mut gnu_raw = Vec::new();
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // symoffset
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
            gnu_raw.extend_from_slice(&bloom_shift.to_le_bytes());
            gnu_raw.extend_from_slice(&bloom_mask.to_le_bytes());
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] = 1
            gnu_raw.extend_from_slice(&(h_gnu | 1).to_le_bytes()); // chain[0]

            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    sym_info,
                    sym_other,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            let parsed = parse_elf64_full(&elf).unwrap();
            let dynsym = parsed
                .sections
                .iter()
                .find(|s| s.sh_type == SHT_DYNSYM)
                .unwrap();
            let dynstr = &parsed.sections[dynsym.sh_link as usize];
            let dyn_ph = parsed
                .phdrs
                .iter()
                .find(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_slice = &elf[dyn_ph.p_offset as usize..(dyn_ph.p_offset + dyn_ph.p_filesz) as usize];
            let dyn_info = scan_dynamic_entries(dyn_slice).unwrap();
            let hashes = validate_dynsym_hash_tables(
                &elf,
                &parsed.phdrs,
                &dyn_info,
                dyn_info.dt_symtab.unwrap(),
                (dynsym.data.len() / ELF64_SYM_SIZE) as u64,
            )
            .unwrap();
            let validated_dynstr = IndexedStrtab::new(dynstr.data);
            assert_eq!(
                hashes
                    .sysv
                    .unwrap()
                    .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                    .unwrap(),
                None,
                "SysV DT_HASH lookup must skip non-exportable {label} symbol"
            );
            assert_eq!(
                hashes
                    .gnu
                    .unwrap()
                    .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                    .unwrap(),
                None,
                "GNU DT_GNU_HASH lookup must skip non-exportable {label} symbol"
            );
        }

        // 4. GNU symbol versioning sections (`SHT_GNU_VERSYM`, `SHT_GNU_VERDEF`, `SHT_GNU_VERNEED`)
        //    MUST fail closed with `E_PCC_ELF_UNSUPPORTED_VERSION_META`.
        for (label, sh_type) in [
            ("SHT_GNU_VERSYM", SHT_GNU_VERSYM),
            ("SHT_GNU_VERDEF", SHT_GNU_VERDEF),
            ("SHT_GNU_VERNEED", SHT_GNU_VERNEED),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    add_version_section_type: Some(sh_type),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU version section must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                "expected E_PCC_ELF_UNSUPPORTED_VERSION_META for {label}"
            );
        }
    }

    #[test]
    fn r30_p1_d_authoritative_dynstr_extent_and_mandatory_valid_st_name() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Duplicate `DT_STRSZ` -> `E_PCC_ELF_DUPLICATE_DYNAMIC_TAG` (no `.max()` merging!).
        let dup_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_STRSZ, 4096)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("duplicate DT_STRSZ must fail closed")
            .code,
            "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG"
        );

        // 2. Missing `DT_STRSZ` and `DT_STRSZ == 0` -> `E_PCC_ELF_DYNSTR_EXTENT_MISMATCH`.
        let omit_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_strsz: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &omit_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("missing DT_STRSZ must fail closed")
            .code,
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH"
        );

        let zero_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_strsz_override: Some(0),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("DT_STRSZ == 0 must fail closed")
            .code,
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH"
        );

        // 3. `DT_STRSZ != .dynstr sh_size` (both smaller and larger) -> `E_PCC_ELF_DYNSTR_EXTENT_MISMATCH`.
        for bad_sz in [4u64, 64u64] {
            let mismatch_strsz = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_strsz_override: Some(bad_sz),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &mismatch_strsz,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("DT_STRSZ != .dynstr sh_size must fail closed")
                .code,
                "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
                "expected E_PCC_ELF_DYNSTR_EXTENT_MISMATCH for DT_STRSZ={bad_sz}"
            );
        }

        // 4. Unrelated `.dynsym` entry with out-of-bounds `st_name` -> `E_PCC_ELF_INVALID_DYNSTR_NAME`.
        let oob_st_name_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_raw_dynsym_entries: vec![(
                    9999u32, // strictly >= mapped_dynstr.len()
                    (STB_GLOBAL << 4) | STT_FUNC,
                    STV_DEFAULT,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_st_name_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("unrelated .dynsym entry with OOB st_name must fail closed")
            .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );

        // 5. Unrelated `.dynsym` entry pointing to unterminated bytes at end of `.dynstr`
        //    -> `E_PCC_ELF_INVALID_DYNSTR_NAME`.
        //    Initial `.dynstr` is `b"\0sum_ab\0"` (8 bytes); appended raw `"unterm"` starts at offset 8
        //    with ZERO trailing NUL within `DT_STRSZ`!
        let unterm_st_name_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynstr_append_raw_bytes: b"unterm".to_vec(),
                extra_raw_dynsym_entries: vec![(
                    8u32,
                    (STB_GLOBAL << 4) | STT_FUNC,
                    STV_DEFAULT,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unterm_st_name_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("unrelated .dynsym entry with unterminated st_name must fail closed")
            .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
    }

    #[test]
    fn r30_p1_e_forbids_external_relocations_in_dynamic_carriers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr = SYNTHETIC_GOT_VADDR;

        // 1. All symbol-referencing dynamic relocations in `ET_DYN` MUST fail closed with
        //    `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`.
        for (label, r_info) in [
            ("R_X86_64_GLOB_DAT", (1u64 << 32) | u64::from(R_X86_64_GLOB_DAT)),
            ("R_X86_64_64", (1u64 << 32) | u64::from(R_X86_64_64)),
            ("R_X86_64_JUMP_SLOT", (1u64 << 32) | u64::from(R_X86_64_JUMP_SLOT)),
            ("R_X86_64_PC32", (1u64 << 32) | u64::from(R_X86_64_PC32)),
            ("R_X86_64_32", (1u64 << 32) | u64::from(R_X86_64_32)),
            ("R_X86_64_32S", (1u64 << 32) | u64::from(R_X86_64_32S)),
            ("R_X86_64_PC64", (1u64 << 32) | u64::from(R_X86_64_PC64)),
            ("R_X86_64_GOTPCREL", (1u64 << 32) | u64::from(R_X86_64_GOTPCREL)),
            ("R_X86_64_GOT32", (1u64 << 32) | u64::from(R_X86_64_GOT32)),
            ("R_X86_64_PLT32", (1u64 << 32) | u64::from(R_X86_64_PLT32)),
            ("R_X86_64_RELATIVE with r_sym != 0", (1u64 << 32) | u64::from(R_X86_64_RELATIVE)),
        ] {
            let rela_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, r_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rela_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("external DT_RELA relocation in ET_DYN must fail closed")
                .code,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                "expected E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN for DT_RELA {label}"
            );

            let rel_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_rel_entries: vec![(outside_vaddr, r_info)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rel_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("external DT_REL relocation in ET_DYN must fail closed")
                .code,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                "expected E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN for DT_REL {label}"
            );
        }

        // 2. Clean self-contained `R_X86_64_RELATIVE` with `r_sym == 0` and `R_X86_64_NONE`
        //    in writable non-exec data disjoint from loader metadata MUST succeed!
        let clean_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, u64::from(R_X86_64_RELATIVE)),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &clean_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("clean R_X86_64_RELATIVE (r_sym==0) + R_X86_64_NONE must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r30_p2_c_reloc_dest_policy_sorted_merged_binary_search_intervals() {
        // Construct unsorted, disjoint, touching writable loads (NOT merged — R31 P2-2) and
        // unsorted, overlapping, and touching protected metadata ranges (merged for O(log m)).
        let policy = DynamicRelocDestPolicy::new(
            vec![
                VaddrInterval { start: 0x5000, end: 0x6000 },
                VaddrInterval { start: 0x2000, end: 0x2400 },
                VaddrInterval { start: 0x2400, end: 0x2800 }, // adjacent to [0x2000, 0x2400)
            ],
            vec![
                LoaderMetadataRange {
                    label: "DT_HASH",
                    span: VaddrInterval { start: 0x5100, end: 0x5140 },
                },
                LoaderMetadataRange {
                    label: "PT_DYNAMIC",
                    span: VaddrInterval { start: 0x2000, end: 0x2100 },
                },
                LoaderMetadataRange {
                    label: "DT_RELA",
                    span: VaddrInterval { start: 0x20e0, end: 0x2180 }, // overlaps PT_DYNAMIC
                },
                LoaderMetadataRange {
                    label: "DT_STRTAB",
                    span: VaddrInterval { start: 0x2180, end: 0x21c0 }, // adjacent to DT_RELA
                },
            ],
        );

        // Verify writable PT_LOAD intervals stay unmerged in sorted order while protected
        // metadata ranges are collapsed to exact sorted disjoint spans.
        assert_eq!(
            policy.writable_nonexec_loads,
            vec![
                VaddrInterval { start: 0x2000, end: 0x2400 },
                VaddrInterval { start: 0x2400, end: 0x2800 },
                VaddrInterval { start: 0x5000, end: 0x6000 },
            ]
        );
        assert_eq!(policy.protected_metadata.len(), 2);
        assert_eq!(
            policy.protected_metadata[0].span,
            VaddrInterval { start: 0x2000, end: 0x21c0 }
        );
        assert_eq!(
            policy.protected_metadata[1].span,
            VaddrInterval { start: 0x5100, end: 0x5140 }
        );

        // Exact boundary checks (R31 P2-2):
        // - Write spanning the seam 0x2400 between two touching writable PT_LOAD segments MUST be REJECTED!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x23fc, end: 0x2404 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
        // - Writes wholly within the first segment (ending at 0x2400) or second segment (starting at 0x2400) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x23f8, end: 0x2400 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write wholly within first adjacent writable load must succeed");
        policy
            .check_write_interval(
                VaddrInterval { start: 0x2400, end: 0x2408 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write wholly within second adjacent writable load must succeed");
        // - Exact right after protected metadata [0x2000, 0x21c0) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x21c0, end: 0x21c8 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write immediately after metadata end must succeed");
        // - Exact right before second metadata [0x5100, 0x5140) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x50f8, end: 0x5100 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write ending exactly at metadata start must succeed");
        // - 1-byte overlap with tail of first merged metadata [0x2000, 0x21c0) -> OVERWRITE error!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x21bf, end: 0x21c7 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        // - 1-byte overlap with head of second metadata [0x5100, 0x5140) -> OVERWRITE error!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x50f9, end: 0x5101 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        // - Completely outside writable loads (before first, across seam, in gap, or spilling past end) -> NONWRITABLE error!
        for bad_span in [
            VaddrInterval { start: 0x1ff8, end: 0x2000 },
            VaddrInterval { start: 0x23ff, end: 0x2401 },
            VaddrInterval { start: 0x27fc, end: 0x2804 },
            VaddrInterval { start: 0x3000, end: 0x3008 },
            VaddrInterval { start: 0x5ff9, end: 0x6001 },
        ] {
            assert_eq!(
                policy
                    .check_write_interval(bad_span, R_X86_64_RELATIVE, "DT_RELA")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
                "expected E_PCC_ELF_RELOC_NONWRITABLE_DEST for {bad_span:?}"
            );
        }
    }

    #[test]
    fn r31_p0_rejects_pn_xnum_in_dynamic_and_exec_loader_view() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        assert!(reject_pn_xnum_for_loader_view(5).is_ok());
        assert_eq!(
            reject_pn_xnum_for_loader_view(PN_XNUM).unwrap_err().code,
            "E_PCC_ELF_PN_XNUM_FORBIDDEN"
        );

        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(extract_elf_symbol_text(&clean, "sum_ab").unwrap().bytes, code);

        // Rewrite `e_phnum = PN_XNUM (0xffff)` and store the real program header count in
        // `shdr[0].sh_info` (which pre-R31 `parse_elf64_full` used to accept!).
        // Both `ET_DYN` and `ET_EXEC` MUST fail closed unconditionally with
        // `E_PCC_ELF_PN_XNUM_FORBIDDEN` across EVERY loader-view entry point.
        for (label, e_type) in [("ET_DYN", ET_DYN), ("ET_EXEC", ET_EXEC)] {
            let mut xnum_elf = clean.clone();
            let real_phnum = read_u16_le(&xnum_elf, 56).unwrap();
            let shoff = read_u64_le(&xnum_elf, 40).unwrap() as usize;
            xnum_elf[16..18].copy_from_slice(&e_type.to_le_bytes());
            xnum_elf[56..58].copy_from_slice(&PN_XNUM.to_le_bytes());
            xnum_elf[shoff + 44..shoff + 48].copy_from_slice(&u32::from(real_phnum).to_le_bytes());

            assert_eq!(
                extract_elf_symbol_text(&xnum_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_symbol_text must reject PN_XNUM for {label}"
            );
            assert_eq!(
                extract_elf_symbol_text_with_max_bytes(&xnum_elf, "sum_ab", MAX_PCC_TEXT_BYTES)
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_symbol_text_with_max_bytes must reject PN_XNUM for {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &xnum_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_dynamic_symbol_text_loader_view_only must reject PN_XNUM for {label}"
            );
        }
    }

    #[test]
    fn r31_p1_3_rejects_zero_st_value_dynamic_func_and_skips_in_hash_lookup() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Direct shared candidate predicate check.
        assert!(!is_glibc_exportable_dynamic_symbol(
            (STB_GLOBAL << 4) | STT_FUNC,
            STV_DEFAULT,
            3,
            0
        ));
        assert!(is_glibc_exportable_dynamic_symbol(
            (STB_GLOBAL << 4) | STT_FUNC,
            STV_DEFAULT,
            3,
            0x1000
        ));

        // 2. Construct an ET_DYN where `sum_ab` (STB_GLOBAL|STT_FUNC|STV_DEFAULT) has `st_value == 0`
        //    mapped inside a file-backed executable PT_LOAD starting at vaddr 0, with both
        //    DT_HASH and DT_GNU_HASH pointing to it.
        let h_gnu = gnu_hash(b"sum_ab");
        let bloom_word: u64 = (1u64 << (h_gnu % 64)) | (1u64 << ((h_gnu >> 6) % 64));
        let mut gnu_hash_buf = Vec::new();
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // symoffset
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
        gnu_hash_buf.extend_from_slice(&6u32.to_le_bytes()); // bloom_shift
        gnu_hash_buf.extend_from_slice(&bloom_word.to_le_bytes());
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] = 1
        gnu_hash_buf.extend_from_slice(&(h_gnu | 1u32).to_le_bytes()); // chain[0] stop bit

        let mut zero_val_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(gnu_hash_buf),
                ..Default::default()
            },
        );
        let parsed_orig = parse_elf64_full(&zero_val_elf).unwrap();
        let dynsym_off = parsed_orig
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap()
            .sh_offset as usize;
        let symtab_off = parsed_orig
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap()
            .sh_offset as usize;
        let text_sh_idx = parsed_orig
            .sections
            .iter()
            .position(|s| s.name == ".text")
            .unwrap();
        let shoff = read_u64_le(&zero_val_elf, 40).unwrap() as usize;

        // Patch target symbol[1].st_value = 0 in both .dynsym and .symtab, make the vaddr-0
        // PT_LOAD executable (PF_R|PF_X) and the vaddr-0x1000 PT_LOAD read-only (PF_R), and point
        // .text sh_addr/sh_offset to 0 so the ONLY defect is st_value == 0!
        zero_val_elf[dynsym_off + ELF64_SYM_SIZE + 8..dynsym_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        zero_val_elf[symtab_off + ELF64_SYM_SIZE + 8..symtab_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        let text_shdr_off = shoff + text_sh_idx * ELF64_SHDR_MIN_SIZE;
        zero_val_elf[text_shdr_off + 16..text_shdr_off + 24].copy_from_slice(&0u64.to_le_bytes());
        zero_val_elf[text_shdr_off + 24..text_shdr_off + 32].copy_from_slice(&0u64.to_le_bytes());
        // PHDR 0 (vaddr 0) -> PF_R|PF_X; PHDR 1 (vaddr 0x1000) -> PF_R
        let ph0 = ELF64_EHDR_SIZE;
        let ph1 = ELF64_EHDR_SIZE + ELF64_PHDR_MIN_SIZE;
        zero_val_elf[ph0 + 4..ph0 + 8].copy_from_slice(&(4u32 | PF_X).to_le_bytes());
        zero_val_elf[ph1 + 4..ph1 + 8].copy_from_slice(&4u32.to_le_bytes());

        // Both SysV DT_HASH and GNU DT_GNU_HASH lookups MUST reject/skip the st_value == 0 entry.
        let parsed_zero = parse_elf64_full(&zero_val_elf).unwrap();
        let dynsym = parsed_zero
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let dynstr = &parsed_zero.sections[dynsym.sh_link as usize];
        let dyn_ph = parsed_zero
            .phdrs
            .iter()
            .find(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let dyn_slice = &zero_val_elf
            [dyn_ph.p_offset as usize..(dyn_ph.p_offset + dyn_ph.p_filesz) as usize];
        let dyn_info = scan_dynamic_entries(dyn_slice).unwrap();
        let hashes = validate_dynsym_hash_tables(
            &zero_val_elf,
            &parsed_zero.phdrs,
            &dyn_info,
            dyn_info.dt_symtab.unwrap(),
            (dynsym.data.len() / ELF64_SYM_SIZE) as u64,
        )
        .unwrap();
        let validated_dynstr = IndexedStrtab::new(dynstr.data);
        assert_eq!(
            hashes
                .sysv
                .unwrap()
                .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                .unwrap(),
            None,
            "SysV DT_HASH lookup must skip st_value == 0 symbol"
        );
        assert_eq!(
            hashes
                .gnu
                .unwrap()
                .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                .unwrap(),
            None,
            "GNU DT_GNU_HASH lookup must skip st_value == 0 symbol"
        );

        // Both extraction entry points MUST fail closed with `E_PCC_ELF_SYMBOL_ZERO_VADDR`.
        assert_eq!(
            extract_elf_symbol_text(&zero_val_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_val_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 3. `.symtab` st_value == 0 with valid `.dynsym` st_value == 0x1000 ALSO fails closed.
        let mut zero_symtab_elf =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_clean = parse_elf64_full(&zero_symtab_elf).unwrap();
        let st_off = parsed_clean
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap()
            .sh_offset as usize;
        zero_symtab_elf[st_off + ELF64_SYM_SIZE + 8..st_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_symtab_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 4. Positive control: ET_REL relocatable object with section-relative st_value == 0 still succeeds!
        let rel_obj = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_obj, "sum_ab").unwrap().bytes,
            code
        );
    }

    #[test]
    fn r31_p1_4_rejects_pt_dynamic_overlapping_other_loader_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // (a) PT_DYNAMIC overlapping DT_RELA / .rela.dyn (extend PT_DYNAMIC's p_filesz/p_memsz
        //     past DT_NULL into the adjacent .rela.dyn table inside the RW PT_LOAD).
        let mut dyn_overlaps_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let parsed_r = parse_elf64_full(&dyn_overlaps_rela).unwrap();
        let dyn_idx = parsed_r
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let rela_sec = parsed_r
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .unwrap();
        let dyn_vaddr = parsed_r.phdrs[dyn_idx].p_vaddr;
        let extended_dyn_sz = (rela_sec.sh_addr + rela_sec.sh_size - dyn_vaddr)
            .next_multiple_of(ELF64_DYN_SIZE as u64);
        let dyn_ph_off = ELF64_EHDR_SIZE + dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_overlaps_rela[dyn_ph_off + 32..dyn_ph_off + 40]
            .copy_from_slice(&extended_dyn_sz.to_le_bytes());
        dyn_overlaps_rela[dyn_ph_off + 40..dyn_ph_off + 48]
            .copy_from_slice(&extended_dyn_sz.to_le_bytes());
        assert_eq!(
            extract_elf_symbol_text(&dyn_overlaps_rela, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_overlaps_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );

        // (b) PT_DYNAMIC overlapping DT_REL (extend PT_DYNAMIC across DT_REL inside RW PT_LOAD).
        let mut dyn_overlaps_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))],
                ..Default::default()
            },
        );
        let parsed_rel = parse_elf64_full(&dyn_overlaps_rel).unwrap();
        let rel_dyn_idx = parsed_rel
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let rel_dyn_ph = &parsed_rel.phdrs[rel_dyn_idx];
        let rel_dyn_slice = &dyn_overlaps_rel
            [rel_dyn_ph.p_offset as usize..(rel_dyn_ph.p_offset + rel_dyn_ph.p_filesz) as usize];
        let rel_dyn_info = scan_dynamic_entries(rel_dyn_slice).unwrap();
        let dt_rel_end = rel_dyn_info.dt_rel.unwrap() + rel_dyn_info.dt_relsz.unwrap();
        let ext_rel_sz =
            (dt_rel_end - rel_dyn_ph.p_vaddr).next_multiple_of(ELF64_DYN_SIZE as u64);
        let rel_dyn_ph_off = ELF64_EHDR_SIZE + rel_dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_overlaps_rel[rel_dyn_ph_off + 32..rel_dyn_ph_off + 40]
            .copy_from_slice(&ext_rel_sz.to_le_bytes());
        dyn_overlaps_rel[rel_dyn_ph_off + 40..rel_dyn_ph_off + 48]
            .copy_from_slice(&ext_rel_sz.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_overlaps_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );

        // (c) PT_DYNAMIC overlapping `.dynsym`, `.dynstr`, and `.hash` (`DT_HASH`):
        //     Place `.dynsym`, `.dynstr`, or `DT_HASH` directly inside the tail of `PT_DYNAMIC`
        //     (after `DT_NULL`, still wholly inside the RW `PT_LOAD`) so `PT_DYNAMIC` and every
        //     table parse validly on their own yet overlap in virtual address space!
        for target_kind in ["dynsym", "dynstr", "hash"] {
            let mut elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
            let parsed = parse_elf64_full(&elf).unwrap();
            let dyn_ph_idx = parsed
                .phdrs
                .iter()
                .position(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_off = parsed.phdrs[dyn_ph_idx].p_offset as usize;
            let dyn_sz = parsed.phdrs[dyn_ph_idx].p_filesz as usize;
            let shoff = read_u64_le(&elf, 40).unwrap() as usize;

            // Place the copied table immediately after the original PT_DYNAMIC entries (after DT_NULL),
            // and grow PT_DYNAMIC's p_filesz/p_memsz to cover it too!
            let copy_off = align_up(dyn_off + dyn_sz, 8).unwrap();
            let orig_dyn_bytes = elf[dyn_off..dyn_off + dyn_sz].to_vec();
            let orig_info = scan_dynamic_entries(&orig_dyn_bytes).unwrap();

            let (src_off, src_len, tag_to_patch, sec_idx_to_patch) = match target_kind {
                "dynsym" => {
                    let s = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    (s.sh_offset as usize, s.sh_size as usize, DT_SYMTAB, Some(s.index))
                }
                "dynstr" => {
                    let s = parsed.sections.iter().find(|s| s.name == ".dynstr").unwrap();
                    (s.sh_offset as usize, s.sh_size as usize, DT_STRTAB, Some(s.index))
                }
                "hash" => {
                    let dynsym_cnt = (parsed
                        .sections
                        .iter()
                        .find(|s| s.sh_type == SHT_DYNSYM)
                        .unwrap()
                        .sh_size as usize)
                        / ELF64_SYM_SIZE;
                    let hash_off = orig_info.dt_hash.unwrap() as usize;
                    let hash_len = 8 + (1 + dynsym_cnt) * 4;
                    (hash_off, hash_len, DT_HASH, None)
                }
                _ => unreachable!(),
            };
            let table_bytes = elf[src_off..src_off + src_len].to_vec();
            elf[copy_off..copy_off + src_len].copy_from_slice(&table_bytes);

            // Rewrite the dynamic tag in PT_DYNAMIC (and SHT_DYNAMIC) to point to `copy_off`.
            let entry_cnt = dyn_sz / ELF64_DYN_SIZE;
            for i in 0..entry_cnt {
                let pos = dyn_off + i * ELF64_DYN_SIZE;
                let tag = read_i64_le(&elf, pos).unwrap();
                if tag == tag_to_patch {
                    elf[pos + 8..pos + 16].copy_from_slice(&(copy_off as u64).to_le_bytes());
                }
            }
            if let Some(sec_idx) = sec_idx_to_patch {
                let s_base = shoff + sec_idx * ELF64_SHDR_MIN_SIZE;
                elf[s_base + 16..s_base + 24].copy_from_slice(&(copy_off as u64).to_le_bytes());
                elf[s_base + 24..s_base + 32].copy_from_slice(&(copy_off as u64).to_le_bytes());
            }

            // Extend PT_DYNAMIC p_filesz/p_memsz to span across `copy_off..copy_off + src_len`.
            let new_dyn_sz = ((copy_off + src_len - dyn_off) as u64)
                .next_multiple_of(ELF64_DYN_SIZE as u64);
            let ph_base = ELF64_EHDR_SIZE + dyn_ph_idx * ELF64_PHDR_MIN_SIZE;
            elf[ph_base + 32..ph_base + 40].copy_from_slice(&new_dyn_sz.to_le_bytes());
            elf[ph_base + 40..ph_base + 48].copy_from_slice(&new_dyn_sz.to_le_bytes());

            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                "PT_DYNAMIC overlapping {target_kind} must fail closed"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                "loader-view-only must reject PT_DYNAMIC overlapping {target_kind}"
            );
        }
    }

    #[test]
    fn r31_p1_5_rejects_unordered_pt_load_segments_in_original_order() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(extract_elf_symbol_text(&clean, "sum_ab").unwrap().bytes, code);

        // Swap PHDR 1 (RX PT_LOAD at 0x1000) and PHDR 2 (RW PT_LOAD at 0x2000) so the PT_LOAD
        // segments remain pairwise byte- and page-disjoint yet appear in descending order
        // (0x0, 0x2000, 0x1000). Must fail closed with `E_PCC_ELF_PT_LOAD_UNORDERED`.
        let mut swapped = clean.clone();
        let ph1_off = ELF64_EHDR_SIZE + ELF64_PHDR_MIN_SIZE;
        let ph2_off = ELF64_EHDR_SIZE + 2 * ELF64_PHDR_MIN_SIZE;
        let ph1 = swapped[ph1_off..ph1_off + ELF64_PHDR_MIN_SIZE].to_vec();
        let ph2 = swapped[ph2_off..ph2_off + ELF64_PHDR_MIN_SIZE].to_vec();
        swapped[ph1_off..ph1_off + ELF64_PHDR_MIN_SIZE].copy_from_slice(&ph2);
        swapped[ph2_off..ph2_off + ELF64_PHDR_MIN_SIZE].copy_from_slice(&ph1);

        assert_eq!(
            extract_elf_symbol_text(&swapped, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PT_LOAD_UNORDERED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &swapped,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PT_LOAD_UNORDERED"
        );
    }

    #[test]
    fn r31_p1_6_enforces_strict_closed_program_header_allowlist() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Forbidden / non-allowlisted program headers MUST fail closed with exact error codes
        //    even when a valid non-exec PT_GNU_STACK is present (R32 P1-D narrowed allowlist).
        for (label, p_type, expected_code) in [
            ("PT_INTERP", PT_INTERP, "E_PCC_ELF_INTERP_FORBIDDEN"),
            ("PT_TLS", PT_TLS, "E_PCC_TLS_FORBIDDEN"),
            ("PT_PHDR", PT_PHDR, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_NOTE", PT_NOTE, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_EH_FRAME", PT_GNU_EH_FRAME, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_PROPERTY", PT_GNU_PROPERTY, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_RELRO", PT_GNU_RELRO, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("unknown 0x6fff_1234", 0x6fff_1234, "E_PCC_ELF_UNSUPPORTED_PHDR"),
        ] {
            let mutated = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_phdrs: vec![(p_type, PF_R, 0, 0, 0, 0, 8)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&mutated, "sum_ab")
                    .unwrap_err()
                    .code,
                expected_code,
                "extract_elf_symbol_text must reject {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &mutated,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                expected_code,
                "loader-view-only must reject {label}"
            );
        }

        // 2. Positive controls: strictly allowlisted program headers (`PT_LOAD`, `PT_DYNAMIC`,
        //    non-exec `PT_GNU_STACK`, and optional `PT_NULL`) succeed.
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&clean, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("baseline PT_LOAD + PT_DYNAMIC + non-exec PT_GNU_STACK must succeed")
                .bytes,
            code
        );
        let with_pt_null = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_NULL, 0, 0, 0, 0, 0, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &with_pt_null,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("allowlisted PT_NULL alongside valid PT_GNU_STACK must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r31_p2_1_rejects_incomplete_reloc_tag_groups_and_zero_size_bad_stride() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Partial DT_RELA groups -> `E_PCC_ELF_INCOMPLETE_RELOC_GROUP`.
        for (label, tags) in [
            ("DT_RELA only", vec![(DT_RELA, SYNTHETIC_GOT_VADDR)]),
            ("DT_RELASZ only", vec![(DT_RELASZ, 0)]),
            ("DT_RELAENT only", vec![(DT_RELAENT, ELF64_RELA_SIZE as u64)]),
            (
                "DT_RELA + DT_RELASZ(0) missing DT_RELAENT",
                vec![(DT_RELA, SYNTHETIC_GOT_VADDR), (DT_RELASZ, 0)],
            ),
            (
                "DT_RELA + DT_RELASZ(24) + DT_RELACOUNT(0) missing DT_RELAENT",
                vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 24),
                    (DT_RELACOUNT, 0),
                ],
            ),
            // Partial DT_REL groups -> `E_PCC_ELF_INCOMPLETE_RELOC_GROUP`.
            ("DT_REL only", vec![(DT_REL, SYNTHETIC_GOT_VADDR)]),
            ("DT_RELSZ only", vec![(DT_RELSZ, 0)]),
            ("DT_RELENT only", vec![(DT_RELENT, ELF64_REL_SIZE as u64)]),
            (
                "DT_REL + DT_RELSZ(0) missing DT_RELENT",
                vec![(DT_REL, SYNTHETIC_GOT_VADDR), (DT_RELSZ, 0)],
            ),
            (
                "DT_REL + DT_RELSZ(16) + DT_RELCOUNT(0) missing DT_RELENT",
                vec![
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 16),
                    (DT_RELCOUNT, 0),
                ],
            ),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: tags,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                "expected E_PCC_ELF_INCOMPLETE_RELOC_GROUP for {label}"
            );
        }

        // 2. Noncanonical DT_RELAENT / DT_RELENT MUST fail closed even when DT_RELASZ / DT_RELSZ == 0.
        for (label, tags) in [
            (
                "DT_RELA + DT_RELASZ(0) + DT_RELAENT(32)",
                vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 0),
                    (DT_RELAENT, 32),
                ],
            ),
            (
                "DT_REL + DT_RELSZ(0) + DT_RELENT(24)",
                vec![
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 0),
                    (DT_RELENT, 24),
                ],
            ),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: tags,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELOC_STRIDE",
                "expected E_PCC_ELF_BAD_RELOC_STRIDE for {label}"
            );
        }

        // 3. Complete zero-size groups with exact ABI entry strides pass cleanly.
        let complete_zero_groups = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 0),
                    (DT_RELAENT, ELF64_RELA_SIZE as u64),
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 0),
                    (DT_RELENT, ELF64_REL_SIZE as u64),
                ],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &complete_zero_groups,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("complete zero-size DT_RELA/DT_REL groups with exact ABI stride must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r31_p2_3_rejects_r_x86_64_none_with_nonzero_r_sym() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let nonzero_sym_none_info = (1u64 << 32) | u64::from(R_X86_64_NONE);

        // DT_RELA with R_X86_64_NONE and r_sym == 1 -> E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN.
        let bad_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(SYNTHETIC_GOT_VADDR, nonzero_sym_none_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );

        // DT_REL with R_X86_64_NONE and r_sym == 1 -> E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN.
        let bad_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(SYNTHETIC_GOT_VADDR, nonzero_sym_none_info)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
    }

    #[test]
    fn r31_p2_4_validated_dynstr_linear_shared_suffix_and_edge_cases() {
        // 1. Exact edge-case semantics: empty, shared suffixes, multi-byte UTF-8, continuation
        //    byte mid-scalar, invalid UTF-8 prefix before valid suffix, invalid UTF-8 tail,
        //    unterminated trailing bytes, and OOB offsets.
        let mut buf: Vec<u8> = Vec::new();
        buf.push(0); // [0] = ""
        let off_hello = buf.len();
        buf.extend_from_slice(b"hello_world\0"); // [1..13]
        let off_utf8 = buf.len();
        buf.extend_from_slice("a¢€\0".as_bytes()); // 'a'(1) + '¢'(2: c2 a2) + '€'(3: e2 82 ac) + '\0'
        let off_bad_prefix = buf.len();
        buf.extend_from_slice(&[0xff, b'o', b'k', 0]); // invalid 0xff then valid suffix "ok"
        let off_bad_tail = buf.len();
        buf.extend_from_slice(&[b'a', b'b', 0xff, 0]); // invalid tail invalidates entire segment
        let off_unterm = buf.len();
        buf.extend_from_slice(b"no_nul"); // trailing unterminated bytes

        let idx = IndexedStrtab::new(&buf);
        assert_eq!(idx.get_cstr(0, 0, ".dynsym").unwrap(), "");
        assert_eq!(idx.get_cstr_opt(0), Some(""));
        assert_eq!(idx.get_cstr(off_hello, 1, ".dynsym").unwrap(), "hello_world");
        assert_eq!(idx.get_cstr_opt(off_hello + 6), Some("world"));
        assert_eq!(idx.get_cstr(off_hello + 6, 2, ".dynsym").unwrap(), "world");
        assert_eq!(idx.get_cstr(off_hello + 11, 3, ".dynsym").unwrap(), "");
        assert_eq!(idx.get_cstr(off_utf8, 4, ".dynsym").unwrap(), "a¢€");
        assert_eq!(idx.get_cstr(off_utf8 + 1, 5, ".dynsym").unwrap(), "¢€");
        // Continuation byte of '¢' must be rejected fail-closed!
        assert_eq!(
            idx.get_cstr(off_utf8 + 2, 6, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(idx.get_cstr_opt(off_utf8 + 2), None);
        assert_eq!(idx.get_cstr(off_utf8 + 3, 7, ".dynsym").unwrap(), "€");
        assert_eq!(
            idx.get_cstr(off_utf8 + 4, 8, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(
            idx.get_cstr(off_utf8 + 5, 9, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        // Invalid prefix rejected, valid suffix "ok" accepted!
        assert_eq!(
            idx.get_cstr(off_bad_prefix, 10, ".dynsym")
                .unwrap_err()
                .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(idx.get_cstr_opt(off_bad_prefix), None);
        assert_eq!(
            idx.get_cstr(off_bad_prefix + 1, 11, ".dynsym").unwrap(),
            "ok"
        );
        assert_eq!(idx.get_cstr_opt(off_bad_prefix + 1), Some("ok"));
        // Invalid tail invalidates every offset before the NUL.
        for off in off_bad_tail..off_bad_tail + 3 {
            assert_eq!(
                idx.get_cstr(off, 12, ".dynsym").unwrap_err().code,
                "E_PCC_ELF_INVALID_DYNSTR_NAME"
            );
            assert_eq!(idx.get_cstr_opt(off), None);
        }
        assert_eq!(idx.get_cstr(off_bad_tail + 3, 13, ".dynsym").unwrap(), "");
        // Unterminated trailing bytes and OOB offset rejected.
        for off in [off_unterm, off_unterm + 3, buf.len(), buf.len() + 100] {
            assert_eq!(
                idx.get_cstr(off, 14, ".dynsym").unwrap_err().code,
                "E_PCC_ELF_INVALID_DYNSTR_NAME"
            );
            assert_eq!(idx.get_cstr_opt(off), None);
        }

        // 2. Shared-suffix linear-time stress check (32 KiB string + 8,192 overlapping suffix
        //    lookups must complete in O(strtab_len + count)).
        let mut big = vec![b'a'; 32_768];
        big.push(0);
        let big_idx = IndexedStrtab::new(&big);
        for i in 0..8_192usize {
            let s = big_idx.get_cstr(i, i, ".dynsym").unwrap();
            assert_eq!(s.len(), 32_768 - i);
            assert_eq!(big_idx.get_cstr_opt(i), Some(s));
        }
    }

    #[test]
    fn r32_p1_e_requires_exact_single_nonexec_pt_gnu_stack_for_dynamic_carriers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Missing PT_GNU_STACK (gnu_stack_count == 0) on ET_DYN -> E_PCC_MISSING_NONEXEC_STACK.
        let missing_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_gnu_stack: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );

        // 2. Missing PT_GNU_STACK on ET_EXEC with PT_DYNAMIC -> E_PCC_MISSING_NONEXEC_STACK.
        let mut missing_stack_exec = missing_stack.clone();
        missing_stack_exec[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_stack_exec,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );

        // 3. Duplicate non-exec PT_GNU_STACK (gnu_stack_count == 2) -> E_PCC_DUPLICATE_GNU_STACK.
        let dup_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0x10)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_DUPLICATE_GNU_STACK"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_DUPLICATE_GNU_STACK"
        );

        // 4. Non-exec PT_GNU_STACK paired with an executable PT_GNU_STACK -> E_PCC_EXEC_STACK_FORBIDDEN.
        let mixed_exec_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_GNU_STACK, PF_R | PF_W | PF_X, 0, 0, 0, 0, 0x10)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &mixed_exec_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_EXEC_STACK_FORBIDDEN"
        );

        // 5. Positive control: exactly one non-exec PT_GNU_STACK succeeds; ET_REL with 0 PHDRs still succeeds.
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&clean, "sum_ab", MAX_PCC_TEXT_BYTES)
                .unwrap()
                .bytes,
            code
        );
        let rel_obj = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_obj, "sum_ab").unwrap().bytes,
            code
        );
    }

    #[test]
    fn r32_p2_a_reconciles_pt_dynamic_flags_with_containing_pt_load() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Positive controls:
        //    (a) RW PT_DYNAMIC (PF_R | PF_W) in RW PT_LOAD (PF_R | PF_W) succeeds.
        let rw_dyn_in_rw_load =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &rw_dyn_in_rw_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("RW PT_DYNAMIC in RW PT_LOAD must succeed")
            .bytes,
            code
        );
        //    (b) RO PT_DYNAMIC (PF_R) in RO PT_LOAD (PF_R) succeeds.
        let ro_dyn_in_ro_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rw_load_flags_override: Some(PF_R),
                pt_dynamic_flags_override: Some(PF_R),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &ro_dyn_in_ro_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("RO PT_DYNAMIC in RO PT_LOAD must succeed")
            .bytes,
            code
        );

        // 2. Negative controls -> E_PCC_ELF_DYNAMIC_PERMS_MISMATCH (and E_PCC_ELF_METADATA_NOT_READABLE
        //    when the containing PT_LOAD itself lacks PF_R, caught earlier by R33 P2-5):
        for (label, load_flags, dyn_flags, expected_code) in [
            (
                "writable PT_DYNAMIC in RO PT_LOAD",
                PF_R,
                PF_R | PF_W,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "RO PT_DYNAMIC in RW PT_LOAD",
                PF_R | PF_W,
                PF_R,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "executable PT_DYNAMIC (PF_R|PF_X) in RO PT_LOAD",
                PF_R,
                PF_R | PF_X,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "executable PT_DYNAMIC (PF_R|PF_W|PF_X) in RW PT_LOAD",
                PF_R | PF_W,
                PF_R | PF_W | PF_X,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "non-readable PT_DYNAMIC (PF_W) in RW PT_LOAD",
                PF_R | PF_W,
                PF_W,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "writable PT_DYNAMIC in non-readable PT_LOAD (PF_W)",
                PF_W,
                PF_R | PF_W,
                "E_PCC_ELF_METADATA_NOT_READABLE",
            ),
        ] {
            let bad = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rw_load_flags_override: Some(load_flags),
                    pt_dynamic_flags_override: Some(dyn_flags),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad, "sum_ab").unwrap_err().code,
                expected_code,
                "extract_elf_symbol_text must reject {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                expected_code,
                "loader-view-only must reject {label}"
            );
        }

        // 3. RO PT_DYNAMIC placed inside the executable RX PT_LOAD (disjoint from function bytes)
        //    MUST also fail closed with `E_PCC_ELF_DYNAMIC_PERMS_MISMATCH`.
        let mut dyn_in_rx_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x200),
                pt_dynamic_flags_override: Some(PF_R),
                ..Default::default()
            },
        );
        let parsed_rx = parse_elf64_full(&dyn_in_rx_load).unwrap();
        let dyn_idx = parsed_rx
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let orig_dyn_off = parsed_rx.phdrs[dyn_idx].p_offset as usize;
        let orig_dyn_sz = parsed_rx.phdrs[dyn_idx].p_filesz as usize;
        let dyn_copy = dyn_in_rx_load[orig_dyn_off..orig_dyn_off + orig_dyn_sz].to_vec();
        // Copy PT_DYNAMIC bytes to 0x1080 (inside RX PT_LOAD [0x1000, 0x1200), disjoint from code [0x1000, 0x1005)).
        let rx_dyn_off = 0x1080usize;
        dyn_in_rx_load[rx_dyn_off..rx_dyn_off + orig_dyn_sz].copy_from_slice(&dyn_copy);
        let dyn_ph_off = ELF64_EHDR_SIZE + dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_in_rx_load[dyn_ph_off + 8..dyn_ph_off + 16]
            .copy_from_slice(&(rx_dyn_off as u64).to_le_bytes());
        dyn_in_rx_load[dyn_ph_off + 16..dyn_ph_off + 24]
            .copy_from_slice(&(rx_dyn_off as u64).to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_in_rx_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            "RO PT_DYNAMIC inside RX PT_LOAD must fail closed"
        );
    }

    #[test]
    fn r32_p2_c_linear_strtab_preindexing_covers_shstrtab_and_symtab_strtab() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Construct an ET_REL ELF with a large shared-suffix `.shstrtab` (4 KiB + ".text\0")
        // and shared-suffix `.strtab` (4 KiB + "sum_ab\0") with many section headers and
        // `.symtab` entries pointing at overlapping suffixes, ensuring parse_elf64_full and
        // extract_elf_symbol_text resolve both cleanly via O(1) IndexedStrtab lookups.
        let prefix = "x".repeat(4096);
        let mut shstrtab = vec![0u8];
        let sh_text_base = shstrtab.len();
        shstrtab.extend_from_slice(prefix.as_bytes());
        let sh_text_name = (shstrtab.len()) as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");

        let mut strtab = vec![0u8];
        let sym_prefix_base = strtab.len();
        strtab.extend_from_slice(prefix.as_bytes());
        let target_sym_name_off = strtab.len() as u32;
        strtab.extend_from_slice(b"sum_ab\0");

        // Build .symtab with 256 shared-suffix dummy symbols + target symbol `sum_ab`.
        let mut symtab = vec![0u8; ELF64_SYM_SIZE]; // index 0: STN_UNDEF
        for i in 0..256usize {
            let mut e = [0u8; ELF64_SYM_SIZE];
            let name_off = (sym_prefix_base + i) as u32;
            e[0..4].copy_from_slice(&name_off.to_le_bytes());
            e[4] = (STB_LOCAL << 4) | STT_FUNC;
            e[6..8].copy_from_slice(&1u16.to_le_bytes());
            symtab.extend_from_slice(&e);
        }
        let mut target_sym = [0u8; ELF64_SYM_SIZE];
        target_sym[0..4].copy_from_slice(&target_sym_name_off.to_le_bytes());
        target_sym[4] = (STB_GLOBAL << 4) | STT_FUNC;
        target_sym[5] = STV_DEFAULT;
        target_sym[6..8].copy_from_slice(&1u16.to_le_bytes());
        target_sym[8..16].copy_from_slice(&0u64.to_le_bytes());
        target_sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&target_sym);

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        let text_off = elf.len() as u64;
        elf.extend_from_slice(&code);
        while !elf.len().is_multiple_of(8) {
            elf.push(0);
        }
        let symtab_off = elf.len() as u64;
        elf.extend_from_slice(&symtab);
        let strtab_off = elf.len() as u64;
        elf.extend_from_slice(&strtab);
        let shstrtab_off = elf.len() as u64;
        elf.extend_from_slice(&shstrtab);
        while !elf.len().is_multiple_of(8) {
            elf.push(0);
        }
        let shoff = elf.len() as u64;

        let mut shdrs = vec![
            ShdrOwned {
                sh_name: 0,
                sh_type: 0,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 0,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                sh_addr: 0,
                sh_offset: text_off,
                sh_size: code.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 16,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_symtab_name,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: symtab_off,
                sh_size: symtab.len() as u64,
                sh_link: 3,
                sh_info: 257,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ShdrOwned {
                sh_name: sh_strtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: strtab_off,
                sh_size: strtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_shstrtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shstrtab_off,
                sh_size: shstrtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
        ];
        // Append 128 non-alloc dummy sections sharing overlapping suffixes in `.shstrtab`.
        for i in 0..128usize {
            shdrs.push(ShdrOwned {
                sh_name: (sh_text_base + i) as u32,
                sh_type: 1,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            });
        }

        for s in &shdrs {
            elf.extend_from_slice(&s.sh_name.to_le_bytes());
            elf.extend_from_slice(&s.sh_type.to_le_bytes());
            elf.extend_from_slice(&s.sh_flags.to_le_bytes());
            elf.extend_from_slice(&s.sh_addr.to_le_bytes());
            elf.extend_from_slice(&s.sh_offset.to_le_bytes());
            elf.extend_from_slice(&s.sh_size.to_le_bytes());
            elf.extend_from_slice(&s.sh_link.to_le_bytes());
            elf.extend_from_slice(&s.sh_info.to_le_bytes());
            elf.extend_from_slice(&s.sh_addralign.to_le_bytes());
            elf.extend_from_slice(&s.sh_entsize.to_le_bytes());
        }
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[40..48].copy_from_slice(&shoff.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&(shdrs.len() as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let parsed = parse_elf64_full(&elf).expect("shared-suffix .shstrtab must parse cleanly");
        assert_eq!(parsed.sections[1].name, ".text");
        assert_eq!(parsed.sections[5].name.len(), 4096 + ".text".len());
        assert_eq!(parsed.sections[6].name.len(), 4095 + ".text".len());

        let extracted = extract_elf_symbol_text(&elf, "sum_ab")
            .expect("shared-suffix .shstrtab and .strtab must extract target symbol cleanly");
        assert_eq!(extracted.bytes, code);
    }

    #[test]
    fn r32_p1_3_validate_exported_func_delegates_to_shared_glibc_predicate_first() {
        let make_sym = |st_bind: u8, st_type: u8, st_vis: u8, st_shndx_raw: u16, st_value: u64| {
            ResolvedSymbol {
                sym_idx: 1,
                sec_idx: usize::from(st_shndx_raw),
                st_shndx_raw,
                st_info: (st_bind << 4) | st_type,
                st_other: st_vis,
                st_value,
                st_size: 5,
                st_bind,
                st_type,
                st_vis,
            }
        };

        // 1. Fails shared glibc base predicate (`st_shndx == SHN_UNDEF`) -> E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC.
        let undef = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, SHN_UNDEF, 0x1000);
        assert!(!is_glibc_exportable_dynamic_symbol(
            undef.st_info,
            undef.st_other,
            undef.st_shndx_raw,
            undef.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &undef,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 2. Fails shared glibc base predicate (`st_value == 0` on valid global default func) -> E_PCC_ELF_SYMBOL_ZERO_VADDR.
        let zero_val = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, 3, 0);
        assert!(!is_glibc_exportable_dynamic_symbol(
            zero_val.st_info,
            zero_val.st_other,
            zero_val.st_shndx_raw,
            zero_val.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &zero_val,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 3. Passes shared glibc base predicate (`STV_PROTECTED`), then rejected by stricter Noble profile.
        let protected = make_sym(STB_GLOBAL, STT_FUNC, STV_PROTECTED, 3, 0x1000);
        assert!(is_glibc_exportable_dynamic_symbol(
            protected.st_info,
            protected.st_other,
            protected.st_shndx_raw,
            protected.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &protected,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 4. Valid strictly exported default-visibility global function passes both predicates.
        let good = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, 3, 0x1000);
        assert!(is_glibc_exportable_dynamic_symbol(
            good.st_info,
            good.st_other,
            good.st_shndx_raw,
            good.st_value
        ));
        validate_exported_func_symbol(
            &good,
            "sum_ab",
            ".dynsym",
            SymbolAddressMode::LoadedVirtualAddress,
        )
        .expect("valid global default STT_FUNC with non-zero vaddr must pass");
    }

    #[test]
    fn r33_p2_1_caches_indexed_strtab_across_multiple_symtabs_sharing_strtab() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).unwrap();
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("synthetic ELF has .symtab");
        let shared_strtab_idx = orig_symtab.sh_link;
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);

        // Append 15 additional `SHT_SYMTAB` section headers pointing to the SAME `shared_strtab_idx`,
        // plus one distinct `SHT_STRTAB` + `SHT_SYMTAB` pair to prove distinct string tables are
        // cached independently.
        let extra_shared_symtabs = 15usize;
        let mut elf = base.clone();

        // Build a second distinct string table + matching symtab with a benign non-target symbol.
        let mut alt_strtab = Vec::new();
        alt_strtab.push(0);
        let alt_name_off = alt_strtab.len() as u32;
        alt_strtab.extend_from_slice(b"other_helper\0");
        let alt_strtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(alt_strtab_off, 0);
        elf.extend_from_slice(&alt_strtab);

        let mut alt_symtab = vec![0u8; ELF64_SYM_SIZE];
        alt_symtab.extend_from_slice(&alt_name_off.to_le_bytes());
        alt_symtab.push((STB_GLOBAL << 4) | STT_FUNC);
        alt_symtab.push(STV_DEFAULT);
        alt_symtab.extend_from_slice(&3u16.to_le_bytes());
        alt_symtab.extend_from_slice(&0x1000u64.to_le_bytes());
        alt_symtab.extend_from_slice(&(code.len() as u64).to_le_bytes());
        let alt_symtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(alt_symtab_off, 0);
        elf.extend_from_slice(&alt_symtab);

        // Relocate the section header table to the end of `elf` with all original shdrs +
        // 15 duplicate `SHT_SYMTAB`s sharing `shared_strtab_idx` + `alt_strtab` + `alt_symtab`.
        let new_shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(new_shoff, 0);
        let orig_shdr_bytes = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();
        elf.extend_from_slice(&orig_shdr_bytes);

        let symtab_shdr_start = orig_symtab.index * orig_shentsize;
        let symtab_shdr_template =
            orig_shdr_bytes[symtab_shdr_start..symtab_shdr_start + orig_shentsize].to_vec();
        for _ in 0..extra_shared_symtabs {
            elf.extend_from_slice(&symtab_shdr_template);
        }

        let alt_strtab_idx = (orig_shnum + extra_shared_symtabs) as u32;
        write_shdr(
            &mut elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: alt_strtab_off as u64,
                sh_size: alt_strtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: alt_symtab_off as u64,
                sh_size: alt_symtab.len() as u64,
                sh_link: alt_strtab_idx,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );

        let total_shnum = (orig_shnum + extra_shared_symtabs + 2) as u16;
        elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
        elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());

        // 1. Direct cache verification: scanning all 16 SHT_SYMTAB sections sharing
        //    `shared_strtab_idx` builds `IndexedStrtab` ONCE; scanning the 17th SHT_SYMTAB
        //    linked to `alt_strtab_idx` builds a second entry (total 2 builds for 17 symtabs).
        let parsed = parse_elf64_full(&elf).expect("parse multi-symtab ELF");
        let mut cache = StrtabIndexCache::new(parsed.file_len);
        let mut symtab_budget = SymtabScanBudget::new(parsed.file_len);
        let mut shared_hits = 0usize;
        let mut alt_scans = 0usize;
        for sym_sec in parsed.sections.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
            let found = find_symbol_in_table(
                &parsed,
                sym_sec,
                "sum_ab",
                sym_sec.name,
                SymbolTableStrtab::CachedSectionStrtab(&mut cache),
                &mut symtab_budget,
            )
            .expect("cached SHT_SYMTAB scan must succeed");
            if sym_sec.sh_link == shared_strtab_idx {
                let sym = found.expect("shared-strtab SHT_SYMTAB must resolve `sum_ab`");
                assert_eq!(sym.st_value, 0x1000);
                assert_eq!(sym.st_size, code.len() as u64);
                shared_hits += 1;
                assert_eq!(
                    cache.build_count(),
                    1,
                    "shared SHT_STRTAB must be indexed at most ONCE across all sharing SHT_SYMTABs"
                );
            } else {
                assert!(found.is_none());
                alt_scans += 1;
            }
        }
        assert_eq!(shared_hits, 1 + extra_shared_symtabs);
        assert_eq!(alt_scans, 1);
        assert_eq!(cache.build_count(), 2);
        assert_eq!(cache.cached_strtab_count(), 2);

        // 2. End-to-end dynamic extraction succeeds cleanly with all 17 SHT_SYMTAB sections.
        assert_eq!(
            extract_elf_symbol_text(&elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with cached multi-symtab ELF")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&elf, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only must succeed with cached multi-symtab ELF")
                .bytes,
            code
        );

        // 3. Negative control: corrupting a single symbol in the 17th symtab to STT_GNU_IFUNC
        //    STILL fails closed with `E_PCC_ELF_IFUNC_FORBIDDEN` even with caching active.
        let mut bad_ifunc = elf;
        bad_ifunc[alt_symtab_off + ELF64_SYM_SIZE + 4] = (STB_GLOBAL << 4) | STT_GNU_IFUNC;
        assert_eq!(
            extract_elf_symbol_text(&bad_ifunc, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );
    }

    #[test]
    fn r33_p2_5_rejects_non_readable_pt_load_for_dynamic_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let meta_vaddr: u64 = 0x4000;
        let meta_size: u64 = 0x400;

        // Helper: rewrite a single dynamic entry `(target_tag -> new_val)` inside `PT_DYNAMIC`.
        let patch_dt_val = |elf: &mut [u8], dyn_off: usize, dyn_sz: usize, target_tag: i64, new_val: u64| {
            let mut patched = false;
            for off in (dyn_off..dyn_off + dyn_sz).step_by(ELF64_DYN_SIZE) {
                let tag = i64::from_le_bytes(elf[off..off + 8].try_into().unwrap());
                if tag == target_tag {
                    elf[off + 8..off + 16].copy_from_slice(&new_val.to_le_bytes());
                    patched = true;
                }
                if tag == DT_NULL {
                    break;
                }
            }
            assert!(patched, "failed to find DT tag {target_tag} in PT_DYNAMIC");
        };

        // Helper: rewrite `sh_addr` and `sh_offset` of a named section header.
        let patch_section_addr_off = |elf: &mut [u8], sec_idx: usize, new_addr: u64, new_off: u64| {
            let shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
            let shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
            let base = shoff + sec_idx * shentsize;
            elf[base + 16..base + 24].copy_from_slice(&new_addr.to_le_bytes());
            elf[base + 24..base + 32].copy_from_slice(&new_off.to_le_bytes());
        };

        // Helper: build a dynamic ELF with an extra `PT_LOAD` at `meta_vaddr = 0x4000` carrying
        // `meta_load_flags`, then relocate ONLY the selected metadata table to `0x4000` so every
        // other dynamic table remains in readable `PF_R` segments.
        let build_relocated_meta_elf = |target: &str, meta_load_flags: u32| -> Vec<u8> {
            let mut opts = SyntheticDynOpts {
                extra_phdrs: vec![(
                    PT_LOAD,
                    meta_load_flags,
                    meta_vaddr,
                    meta_vaddr,
                    meta_size,
                    meta_size,
                    0x1000,
                )],
                ..Default::default()
            };
            if target == ".rela.dyn" {
                opts.rela_dyn_entries = vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))];
                opts.publish_dt_rela = true;
            } else if target == ".rel.dyn" {
                opts.dt_rel_entries = vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))];
            } else if target == ".gnu.hash" {
                let mut gh = Vec::new();
                gh.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
                gh.extend_from_slice(&1u32.to_le_bytes()); // symoffset
                gh.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
                gh.extend_from_slice(&6u32.to_le_bytes()); // bloom_shift
                gh.extend_from_slice(&u64::MAX.to_le_bytes()); // bloom[0]
                gh.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] -> sym 1
                let chain0 = (gnu_hash(b"sum_ab") & !1u32) | 1u32;
                gh.extend_from_slice(&chain0.to_le_bytes()); // chain[0] with stop bit
                opts.omit_dt_hash = true;
                opts.dt_gnu_hash_raw_override = Some(gh);
            }

            let mut elf = build_synthetic_elf64_dyn("sum_ab", &code, &opts);
            let min_len = (meta_vaddr + meta_size) as usize;
            if elf.len() < min_len {
                elf.resize(min_len, 0);
            }
            let parsed = parse_elf64_full(&elf).unwrap();
            let dyn_ph = parsed
                .phdrs
                .iter()
                .find(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_off = dyn_ph.p_offset as usize;
            let dyn_sz = dyn_ph.p_filesz as usize;
            let dyn_info = scan_dynamic_entries(&elf[dyn_off..dyn_off + dyn_sz]).unwrap();

            match target {
                ".dynsym" => {
                    let sec = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    let data = sec.data.to_vec();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + data.len()]
                        .copy_from_slice(&data);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_SYMTAB, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".dynstr" => {
                    let dynsym = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    let sec = &parsed.sections[dynsym.sh_link as usize];
                    let data = sec.data.to_vec();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + data.len()]
                        .copy_from_slice(&data);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_STRTAB, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".hash" => {
                    let hash_vaddr = dyn_info.dt_hash.unwrap() as usize;
                    // Copy 64 bytes (well past the 20-byte synthetic SysV hash table).
                    let hash_bytes = elf[hash_vaddr..hash_vaddr + 64].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + hash_bytes.len()]
                        .copy_from_slice(&hash_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_HASH, meta_vaddr);
                }
                ".gnu.hash" => {
                    let ghash_vaddr = dyn_info.dt_gnu_hash.unwrap() as usize;
                    let ghash_bytes = elf[ghash_vaddr..ghash_vaddr + 64].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + ghash_bytes.len()]
                        .copy_from_slice(&ghash_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_GNU_HASH, meta_vaddr);
                }
                ".rela.dyn" => {
                    let rela_vaddr = dyn_info.dt_rela.unwrap() as usize;
                    let rela_sz = dyn_info.dt_relasz.unwrap() as usize;
                    let rela_bytes = elf[rela_vaddr..rela_vaddr + rela_sz].to_vec();
                    let sec = parsed.sections.iter().find(|s| s.sh_type == SHT_RELA).unwrap();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + rela_bytes.len()]
                        .copy_from_slice(&rela_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_RELA, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".rel.dyn" => {
                    let rel_vaddr = dyn_info.dt_rel.unwrap() as usize;
                    let rel_sz = dyn_info.dt_relsz.unwrap() as usize;
                    let rel_bytes = elf[rel_vaddr..rel_vaddr + rel_sz].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + rel_bytes.len()]
                        .copy_from_slice(&rel_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_REL, meta_vaddr);
                }
                other => panic!("unexpected metadata target {other}"),
            }
            elf
        };

        for target in [".dynsym", ".dynstr", ".hash", ".gnu.hash", ".rela.dyn", ".rel.dyn"] {
            // 1. Positive control: identical relocated layout with `PF_R` set succeeds cleanly.
            let readable_elf = build_relocated_meta_elf(target, PF_R);
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &readable_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_or_else(|e| panic!("readable PF_R {target} must succeed, got: {e}"))
                .bytes,
                code
            );

            // 2. Negative controls: removing `PF_R` (`p_flags = 0` or `PF_W`) MUST fail closed
            //    with `E_PCC_ELF_METADATA_NOT_READABLE` on both extraction entrypoints!
            for bad_flags in [0u32, PF_W] {
                let unreadable_elf = build_relocated_meta_elf(target, bad_flags);
                let err_sym = extract_elf_symbol_text(&unreadable_elf, "sum_ab")
                    .expect_err("non-readable PT_LOAD metadata must fail closed");
                assert_eq!(
                    err_sym.code, "E_PCC_ELF_METADATA_NOT_READABLE",
                    "extract_elf_symbol_text for {target} in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
                );
                let err_lv = extract_elf_dynamic_symbol_text_loader_view_only(
                    &unreadable_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES,
                )
                .expect_err("loader-view-only non-readable PT_LOAD metadata must fail closed");
                assert_eq!(
                    err_lv.code, "E_PCC_ELF_METADATA_NOT_READABLE",
                    "loader-view-only for {target} in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
                );
            }
        }

        // 3. PT_DYNAMIC itself in a `PF_R == 0` `PT_LOAD` (`p_flags = 0` or `PF_W`) also fails
        //    closed with `E_PCC_ELF_METADATA_NOT_READABLE`.
        for bad_flags in [0u32, PF_W] {
            let bad_dyn = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rw_load_flags_override: Some(bad_flags),
                    pt_dynamic_flags_override: Some(bad_flags),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dyn,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "PT_DYNAMIC in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }
    }

    #[test]
    fn r34_p2_3_physical_span_strtab_cache_budget_and_preindexed_shndx() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Physical-span deduplication: distinct SHT_STRTAB section headers
        //     aliasing the exact same physical `(sh_offset, sh_size)` share ONE
        //     single `IndexedStrtab` build (both for `.strtab` aliases and for
        //     `.dynstr` aliases seeded via `insert_preindexed`).
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).unwrap();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        let orig_shnum = u16::from_le_bytes(base[60..62].try_into().unwrap()) as usize;
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap();
        let orig_strtab = &parsed_base.sections[orig_symtab.sh_link as usize];
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let orig_dynstr = &parsed_base.sections[orig_dynsym.sh_link as usize];
        assert_ne!(
            orig_strtab.sh_offset, orig_dynstr.sh_offset,
            "synthetic ELF .strtab and .dynstr should occupy distinct physical offsets"
        );

        let mut alias_elf = base.clone();
        let alias_shoff = align_up(alias_elf.len(), 8).unwrap();
        alias_elf.resize(alias_shoff, 0);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();
        alias_elf.extend_from_slice(&orig_shdrs);

        // Append alias SHT_STRTAB #1 -> exact same physical span as `.strtab`
        let strtab_alias_idx = orig_shnum as u32;
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_strtab.sh_offset,
                sh_size: orig_strtab.sh_size,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append extra SHT_SYMTAB pointing to `strtab_alias_idx`
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_symtab.sh_offset,
                sh_size: orig_symtab.sh_size,
                sh_link: strtab_alias_idx,
                sh_info: orig_symtab.sh_info,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append alias SHT_STRTAB #2 -> exact same physical span as `.dynstr`
        let dynstr_alias_idx = (orig_shnum + 2) as u32;
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_dynstr.sh_offset,
                sh_size: orig_dynstr.sh_size,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append extra SHT_SYMTAB pointing to `dynstr_alias_idx`
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_symtab.sh_offset,
                sh_size: orig_symtab.sh_size,
                sh_link: dynstr_alias_idx,
                sh_info: orig_symtab.sh_info,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        let alias_shnum = (orig_shnum + 4) as u16;
        alias_elf[40..48].copy_from_slice(&(alias_shoff as u64).to_le_bytes());
        alias_elf[60..62].copy_from_slice(&alias_shnum.to_le_bytes());

        let parsed_alias = parse_elf64_full(&alias_elf).expect("parse aliased strtab ELF");
        let mut cache = StrtabIndexCache::new(parsed_alias.file_len);
        // Seed `.dynstr` first (matching `extract_loader_view_symbol_text`).
        let dynstr_sec = &parsed_alias.sections[orig_dynstr.index];
        cache
            .insert_preindexed(dynstr_sec, IndexedStrtab::new(dynstr_sec.data))
            .expect("seeding .dynstr must fit budget");
        assert_eq!(cache.build_count(), 0);
        assert_eq!(cache.cached_strtab_count(), 1);
        assert_eq!(cache.cumulative_indexed_bytes(), dynstr_sec.data.len());

        // Scan all three SHT_SYMTAB sections:
        //  1. original `.symtab` -> `.strtab` (builds 1 new index)
        //  2. alias symtab #1 -> `strtab_alias_idx` (same physical span as `.strtab` -> 0 new builds!)
        //  3. alias symtab #2 -> `dynstr_alias_idx` (same physical span as `.dynstr` -> 0 new builds!)
        let symtabs: Vec<&Elf64ShdrFull<'_>> = parsed_alias
            .sections
            .iter()
            .filter(|s| s.sh_type == SHT_SYMTAB)
            .collect();
        assert_eq!(symtabs.len(), 3);
        let mut alias_budget = SymtabScanBudget::new(parsed_alias.file_len);
        for sym_sec in symtabs {
            let found = find_symbol_in_table(
                &parsed_alias,
                sym_sec,
                "sum_ab",
                sym_sec.name,
                SymbolTableStrtab::CachedSectionStrtab(&mut cache),
                &mut alias_budget,
            )
            .expect("aliased SHT_STRTAB scan must succeed")
            .expect("sum_ab must resolve");
            assert_eq!(found.st_value, 0x1000);
        }
        assert_eq!(
            cache.build_count(),
            1,
            "two distinct SHT_STRTAB headers aliasing `.strtab` + one aliasing `.dynstr` must perform ONLY 1 new IndexedStrtab build"
        );
        assert_eq!(cache.cached_strtab_count(), 2);
        assert_eq!(
            cache.cumulative_indexed_bytes(),
            dynstr_sec.data.len() + orig_strtab.data.len()
        );
        assert_eq!(
            extract_elf_symbol_text(&alias_elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with aliased SHT_STRTABs")
                .bytes,
            code
        );

        // ---------------------------------------------------------------------
        // (b) Cumulative budget enforcement: overlapping non-identical string
        //     tables whose total indexed bytes exceed `elf_bytes.len()` MUST
        //     fail closed with `E_PCC_ELF_STRTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let mut budget_elf = base.clone();
        // Append a valid single-entry (STN_UNDEF only) symtab payload so extra symtabs scan cleanly.
        let empty_symtab_off = align_up(budget_elf.len(), 8).unwrap();
        budget_elf.resize(empty_symtab_off, 0);
        budget_elf.extend_from_slice(&[0u8; ELF64_SYM_SIZE]);

        let budget_shoff = align_up(budget_elf.len(), 8).unwrap();
        budget_elf.resize(budget_shoff, 0);
        let budget_shnum = (orig_shnum + 4) as u16;
        let final_budget_len = budget_shoff + (budget_shnum as usize) * ELF64_SHDR_MIN_SIZE;
        let overlap_len = (final_budget_len - 16) as u64;
        assert!(
            (overlap_len as usize) * 2 > final_budget_len,
            "two overlapping spans must exceed total ELF file length"
        );

        budget_elf.extend_from_slice(&orig_shdrs);
        let ov_strtab_0 = orig_shnum as u32;
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: overlap_len,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: empty_symtab_off as u64,
                sh_size: ELF64_SYM_SIZE as u64,
                sh_link: ov_strtab_0,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        let ov_strtab_1 = (orig_shnum + 2) as u32;
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 1,
                sh_size: overlap_len,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: empty_symtab_off as u64,
                sh_size: ELF64_SYM_SIZE as u64,
                sh_link: ov_strtab_1,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        assert_eq!(budget_elf.len(), final_budget_len);
        budget_elf[40..48].copy_from_slice(&(budget_shoff as u64).to_le_bytes());
        budget_elf[60..62].copy_from_slice(&budget_shnum.to_le_bytes());

        assert_eq!(
            extract_elf_symbol_text(&budget_elf, "sum_ab")
                .expect_err("overlapping string tables exceeding file size must fail closed")
                .code,
            "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &budget_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only overlapping string tables must fail closed")
            .code,
            "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (c) Pre-indexed `SHT_SYMTAB_SHNDX` map: resolves `SHN_XINDEX` in
        //     O(log s) without rescanning all sections, and rejects duplicate
        //     `SHT_SYMTAB_SHNDX` sections linked to the same `sh_link`.
        // ---------------------------------------------------------------------
        let mut shndx_elf = base.clone();
        // Patch `.symtab` entry 1 (`sum_ab`) `st_shndx` to `SHN_XINDEX` (0xffff).
        let sym1_shndx_off = orig_symtab.sh_offset as usize + ELF64_SYM_SIZE + 6;
        shndx_elf[sym1_shndx_off..sym1_shndx_off + 2].copy_from_slice(&SHN_XINDEX.to_le_bytes());
        // Append SHT_SYMTAB_SHNDX payload: [0 (STN_UNDEF), 3 (.text)]
        let shndx_data_off = align_up(shndx_elf.len(), 4).unwrap();
        shndx_elf.resize(shndx_data_off, 0);
        shndx_elf.extend_from_slice(&0u32.to_le_bytes());
        shndx_elf.extend_from_slice(&3u32.to_le_bytes());

        let shndx_shoff = align_up(shndx_elf.len(), 8).unwrap();
        shndx_elf.resize(shndx_shoff, 0);
        shndx_elf.extend_from_slice(&orig_shdrs);
        let shndx_sec_idx = orig_shnum;
        write_shdr(
            &mut shndx_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB_SHNDX,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shndx_data_off as u64,
                sh_size: 8,
                sh_link: orig_symtab.index as u32,
                sh_info: 0,
                sh_addralign: 4,
                sh_entsize: 4,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        shndx_elf[40..48].copy_from_slice(&(shndx_shoff as u64).to_le_bytes());
        shndx_elf[60..62].copy_from_slice(&((orig_shnum + 1) as u16).to_le_bytes());

        let parsed_shndx = parse_elf64_full(&shndx_elf).expect("parse SHT_SYMTAB_SHNDX ELF");
        assert_eq!(
            parsed_shndx.symtab_shndx_by_symtab.get(&orig_symtab.index),
            Some(&shndx_sec_idx),
            "parse_elf64_full must pre-index SHT_SYMTAB_SHNDX by symtab sh_link"
        );
        let mut shndx_cache = StrtabIndexCache::new(parsed_shndx.file_len);
        let mut shndx_budget = SymtabScanBudget::new(parsed_shndx.file_len);
        let resolved_xindex = find_symbol_in_table(
            &parsed_shndx,
            &parsed_shndx.sections[orig_symtab.index],
            "sum_ab",
            ".symtab",
            SymbolTableStrtab::CachedSectionStrtab(&mut shndx_cache),
            &mut shndx_budget,
        )
        .expect("SHN_XINDEX resolution must succeed")
        .expect("sum_ab must resolve via SHT_SYMTAB_SHNDX");
        assert_eq!(resolved_xindex.st_shndx_raw, SHN_XINDEX);
        assert_eq!(resolved_xindex.sec_idx, 3);
        assert_eq!(
            extract_elf_symbol_text(&shndx_elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with pre-indexed SHT_SYMTAB_SHNDX")
                .bytes,
            code
        );

        // Negative control: duplicate `SHT_SYMTAB_SHNDX` linked to the same symbol table MUST
        // fail closed with `E_PCC_SYMTAB_INVALID` in `parse_elf64_full`.
        let mut dup_shndx_elf = shndx_elf;
        write_shdr(
            &mut dup_shndx_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB_SHNDX,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shndx_data_off as u64,
                sh_size: 8,
                sh_link: orig_symtab.index as u32,
                sh_info: 0,
                sh_addralign: 4,
                sh_entsize: 4,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        dup_shndx_elf[60..62].copy_from_slice(&((orig_shnum + 2) as u16).to_le_bytes());
        assert_eq!(
            parse_elf64_full(&dup_shndx_elf)
                .expect_err("duplicate SHT_SYMTAB_SHNDX for same sh_link must fail closed")
                .code,
            "E_PCC_SYMTAB_INVALID"
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_shndx_elf, "sum_ab")
                .expect_err("extract_elf_symbol_text must reject duplicate SHT_SYMTAB_SHNDX")
                .code,
            "E_PCC_SYMTAB_INVALID"
        );
    }

    #[test]
    fn r34_p2_4_rejects_non_readable_pt_load_covering_phdr_table_and_allows_unmapped_fallback() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let meta_vaddr: u64 = 0x4000;
        let meta_size: u64 = 0x400;

        // Build a synthetic ET_DYN where ALL dynamic metadata (`.dynsym`, `.dynstr`, `DT_HASH`)
        // resides in a dedicated readable `PF_R` PT_LOAD at `0x4000`, so page-0 `PT_LOAD[0]`
        // ONLY maps the header region containing `Elf64_Ehdr` + `Elf64_Phdr`.
        let mut base = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(
                    PT_LOAD,
                    PF_R,
                    meta_vaddr,
                    meta_vaddr,
                    meta_size,
                    meta_size,
                    0x1000,
                )],
                ..Default::default()
            },
        );
        let min_len = (meta_vaddr + meta_size) as usize;
        if base.len() < min_len {
            base.resize(min_len, 0);
        }

        let patch_dt_val = |elf: &mut [u8], dyn_off: usize, dyn_sz: usize, target_tag: i64, new_val: u64| {
            let mut patched = false;
            for off in (dyn_off..dyn_off + dyn_sz).step_by(ELF64_DYN_SIZE) {
                let tag = i64::from_le_bytes(elf[off..off + 8].try_into().unwrap());
                if tag == target_tag {
                    elf[off + 8..off + 16].copy_from_slice(&new_val.to_le_bytes());
                    patched = true;
                }
                if tag == DT_NULL {
                    break;
                }
            }
            assert!(patched, "failed to find DT tag {target_tag}");
        };
        let patch_section_addr_off = |elf: &mut [u8], sec_idx: usize, new_addr: u64, new_off: u64| {
            let shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
            let shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
            let base_off = shoff + sec_idx * shentsize;
            elf[base_off + 16..base_off + 24].copy_from_slice(&new_addr.to_le_bytes());
            elf[base_off + 24..base_off + 32].copy_from_slice(&new_off.to_le_bytes());
        };
        let patch_phdr = |elf: &mut [u8],
                          ph_idx: usize,
                          p_type: u32,
                          p_flags: u32,
                          p_offset: u64,
                          p_vaddr: u64,
                          p_filesz: u64,
                          p_memsz: u64| {
            let phoff = u64::from_le_bytes(elf[32..40].try_into().unwrap()) as usize;
            let off = phoff + ph_idx * ELF64_PHDR_MIN_SIZE;
            elf[off..off + 4].copy_from_slice(&p_type.to_le_bytes());
            elf[off + 4..off + 8].copy_from_slice(&p_flags.to_le_bytes());
            elf[off + 8..off + 16].copy_from_slice(&p_offset.to_le_bytes());
            elf[off + 16..off + 24].copy_from_slice(&p_vaddr.to_le_bytes());
            elf[off + 24..off + 32].copy_from_slice(&p_vaddr.to_le_bytes());
            elf[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
            elf[off + 40..off + 48].copy_from_slice(&p_memsz.to_le_bytes());
        };

        // Relocate `.dynsym`, `.dynstr`, and `DT_HASH` into `[0x4000, 0x4400)`.
        let parsed = parse_elf64_full(&base).unwrap();
        let phdr_end = parsed.e_phoff + parsed.phdr_table_bytes;
        let dyn_ph = parsed.phdrs.iter().find(|p| p.p_type == PT_DYNAMIC).unwrap();
        let dyn_off = dyn_ph.p_offset as usize;
        let dyn_sz = dyn_ph.p_filesz as usize;
        let dyn_info = scan_dynamic_entries(&base[dyn_off..dyn_off + dyn_sz]).unwrap();

        let dynsym = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
        let dynsym_bytes = dynsym.data.to_vec();
        let dynsym_idx = dynsym.index;
        let dynstr = &parsed.sections[dynsym.sh_link as usize];
        let dynstr_bytes = dynstr.data.to_vec();
        let dynstr_idx = dynstr.index;
        let hash_vaddr = dyn_info.dt_hash.unwrap() as usize;
        let hash_bytes = base[hash_vaddr..hash_vaddr + 64].to_vec();

        let new_dynsym = meta_vaddr as usize;
        let new_dynstr = new_dynsym + 0x100;
        let new_hash = new_dynsym + 0x200;
        base[new_dynsym..new_dynsym + dynsym_bytes.len()].copy_from_slice(&dynsym_bytes);
        base[new_dynstr..new_dynstr + dynstr_bytes.len()].copy_from_slice(&dynstr_bytes);
        base[new_hash..new_hash + hash_bytes.len()].copy_from_slice(&hash_bytes);

        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_SYMTAB, new_dynsym as u64);
        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_STRTAB, new_dynstr as u64);
        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_HASH, new_hash as u64);
        patch_section_addr_off(&mut base, dynsym_idx, new_dynsym as u64, new_dynsym as u64);
        patch_section_addr_off(&mut base, dynstr_idx, new_dynstr as u64, new_dynstr as u64);

        assert!(
            phdr_end <= 0x200,
            "synthetic PHDR table end 0x{phdr_end:x} must fit below 0x200 for page-rounding test"
        );

        // 1. Positive control: page-0 PT_LOAD maps `[0, 0x300)` with `PF_R` -> succeeds.
        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("readable PF_R PHDR PT_LOAD must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only readable PF_R PHDR PT_LOAD must succeed")
                .bytes,
            code
        );

        // 2. Positive control (glibc file-copy fallback): NO `PT_LOAD` covers
        //    `[e_phoff, e_phoff + e_phnum * 56)` (replace page-0 `PT_LOAD` with `PT_NULL`).
        let mut unmapped_phdr = base.clone();
        patch_phdr(&mut unmapped_phdr, 0, PT_NULL, 0, 0, 0, 0, 0);
        assert_eq!(
            extract_elf_symbol_text(&unmapped_phdr, "sum_ab")
                .expect("unmapped PHDR table (glibc file-copy fallback) must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unmapped_phdr,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("loader-view-only unmapped PHDR table (glibc file-copy fallback) must succeed")
            .bytes,
            code
        );

        // 3. Negative controls (direct containment `[p_offset, p_offset + p_filesz)`):
        //    page-0 `PT_LOAD` covering `[e_phoff, phdr_end)` with `PF_R == 0` (`0` or `PF_W`)
        //    MUST fail closed with `E_PCC_ELF_METADATA_NOT_READABLE`.
        for bad_flags in [0u32, PF_W] {
            let mut bad_direct = base.clone();
            patch_phdr(&mut bad_direct, 0, PT_LOAD, bad_flags, 0, 0, 0x300, 0x300);
            assert_eq!(
                extract_elf_symbol_text(&bad_direct, "sum_ab")
                    .expect_err("non-readable PT_LOAD covering PHDR table must fail closed")
                    .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "direct PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_direct,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view-only non-readable PT_LOAD covering PHDR table must fail")
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "loader-view-only direct PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }

        // 4. Negative controls (4 KiB page-rounded containment `[p_offset & !0xfff, p_offset + p_filesz)`):
        //    `p_offset = 0x200 > e_phoff (0x40)` so direct containment is false, YET glibc maps
        //    from `mapoff = 0x0` through `p_offset + p_filesz = 0x400 >= phdr_end` and selects
        //    `l_phdr` inside this segment. With `PF_R == 0`, MUST fail closed with
        //    `E_PCC_ELF_METADATA_NOT_READABLE`; with `PF_R`, MUST succeed.
        let mut page_rounded_ok = base.clone();
        patch_phdr(&mut page_rounded_ok, 0, PT_LOAD, PF_R, 0x200, 0x200, 0x200, 0x200);
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &page_rounded_ok,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("page-rounded PF_R PT_LOAD covering PHDR table must succeed")
            .bytes,
            code
        );
        for bad_flags in [0u32, PF_W] {
            let mut bad_page_rounded = base.clone();
            patch_phdr(
                &mut bad_page_rounded,
                0,
                PT_LOAD,
                bad_flags,
                0x200,
                0x200,
                0x200,
                0x200,
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_page_rounded, "sum_ab")
                    .expect_err("page-rounded non-readable PT_LOAD covering PHDR must fail closed")
                    .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "page-rounded PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_page_rounded,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view-only page-rounded non-readable PT_LOAD covering PHDR must fail")
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "loader-view-only page-rounded PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }

        // 5. Negative control: execute-only (`PF_X` without `PF_R`) single `PT_LOAD` mapping
        //    both `[e_phoff, phdr_end)` and `.text` MUST also fail closed with
        //    `E_PCC_ELF_METADATA_NOT_READABLE`.
        let mut exec_only_phdr = base;
        patch_phdr(&mut exec_only_phdr, 0, PT_NULL, 0, 0, 0, 0, 0);
        let combined_sz = 0x1000u64 + (code.len() as u64);
        patch_phdr(
            &mut exec_only_phdr,
            1,
            PT_LOAD,
            PF_X,
            0,
            0,
            combined_sz,
            combined_sz,
        );
        assert_eq!(
            extract_elf_symbol_text(&exec_only_phdr, "sum_ab")
                .expect_err("execute-only (PF_X, !PF_R) PT_LOAD covering PHDR must fail closed")
                .code,
            "E_PCC_ELF_METADATA_NOT_READABLE"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exec_only_phdr,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only execute-only PT_LOAD covering PHDR must fail closed")
            .code,
            "E_PCC_ELF_METADATA_NOT_READABLE"
        );
    }

    #[test]
    fn r35_p2_4_rejects_non_current_e_version() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let dyn_base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);

        // Positive controls: `e_version == EV_CURRENT (1)` passes cleanly.
        validate_elf64_e_version(&dyn_base).expect("ET_DYN e_version=1 must pass");
        validate_elf64_e_version(&rel_base).expect("ET_REL e_version=1 must pass");
        assert_eq!(
            extract_elf_symbol_text(&dyn_base, "sum_ab")
                .expect("ET_DYN e_version=1 extraction must pass")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_base,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("loader-view-only ET_DYN e_version=1 must pass")
            .bytes,
            code
        );
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("ET_REL e_version=1 extraction must pass")
                .bytes,
            code
        );

        // Negative controls: `e_version != 1` (0, 2, u32::MAX) MUST fail closed with
        // `E_PCC_ELF_BAD_VERSION` across `validate_elf64_e_version`, `parse_elf64_full`,
        // `extract_elf_symbol_text`, `extract_elf_dynamic_symbol_text_loader_view_only`,
        // and `read_pcc_note_from_elf`.
        for bad_version in [0u32, 2u32, u32::MAX] {
            let mut bad_dyn = dyn_base.clone();
            bad_dyn[20..24].copy_from_slice(&bad_version.to_le_bytes());
            assert_eq!(
                validate_elf64_e_version(&bad_dyn)
                    .expect_err("non-current e_version must fail validate_elf64_e_version")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                parse_elf64_full(&bad_dyn)
                    .expect_err("non-current e_version must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_dyn, "sum_ab")
                    .expect_err("non-current e_version must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dyn,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-current e_version must fail loader-view-only extraction")
                .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                read_pcc_note_from_elf(&bad_dyn)
                    .expect_err("non-current e_version must fail read_pcc_note_from_elf")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );

            let mut bad_rel = rel_base.clone();
            bad_rel[20..24].copy_from_slice(&bad_version.to_le_bytes());
            assert_eq!(
                parse_elf64_full(&bad_rel)
                    .expect_err("ET_REL non-current e_version must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_rel, "sum_ab")
                    .expect_err("ET_REL non-current e_version must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
        }

        // Negative controls: `EI_VERSION` (e_ident[6]) != EV_CURRENT (1) also fails closed
        // with `E_PCC_ELF_BAD_VERSION`.
        for bad_ei_version in [0u8, 2u8] {
            let mut bad_ident = dyn_base.clone();
            bad_ident[6] = bad_ei_version;
            assert_eq!(
                parse_elf64_full(&bad_ident)
                    .expect_err("non-current EI_VERSION must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_ident, "sum_ab")
                    .expect_err("non-current EI_VERSION must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
        }
    }

    #[test]
    fn r35_p2_5_bounds_cumulative_symbol_rows_across_aliased_symtabs() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Positive control: normal distinct `.dynsym` + `.symtab` pass cleanly
        //     and stay strictly within physical ELF capacity (`file_len / 24`).
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).expect("parse base ET_DYN");
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .expect("base ET_DYN has .dynsym");
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("base ET_DYN has .symtab");
        let orig_strtab_idx = orig_symtab.sh_link;
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();

        let mut direct_budget = SymtabScanBudget::new(parsed_base.file_len);
        let mut direct_cache = StrtabIndexCache::new(parsed_base.file_len);
        let orig_dynstr = &parsed_base.sections[orig_dynsym.sh_link as usize];
        let indexed_dynstr = IndexedStrtab::new(orig_dynstr.data);
        find_symbol_in_table(
            &parsed_base,
            orig_dynsym,
            "sum_ab",
            ".dynsym",
            SymbolTableStrtab::StrictMappedDynstr(&indexed_dynstr),
            &mut direct_budget,
        )
        .expect("direct .dynsym scan must succeed")
        .expect("sum_ab in .dynsym");
        find_symbol_in_table(
            &parsed_base,
            orig_symtab,
            "sum_ab",
            ".symtab",
            SymbolTableStrtab::CachedSectionStrtab(&mut direct_cache),
            &mut direct_budget,
        )
        .expect("direct .symtab scan must succeed")
        .expect("sum_ab in .symtab");
        let expected_rows =
            orig_dynsym.data.len() / ELF64_SYM_SIZE + orig_symtab.data.len() / ELF64_SYM_SIZE;
        assert_eq!(direct_budget.cumulative_sym_rows(), expected_rows);
        assert!(direct_budget.cumulative_sym_rows() <= direct_budget.max_sym_rows());

        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("normal distinct .dynsym + .symtab must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only normal distinct .dynsym + .symtab must succeed")
                .bytes,
            code
        );

        // Checked-addition overflow negative control on `SymtabScanBudget::charge`.
        let mut overflow_budget = SymtabScanBudget::new(4096);
        overflow_budget
            .charge(1, 0, ELF64_SYM_SIZE, ".symtab")
            .expect("single row fits");
        assert_eq!(
            overflow_budget
                .charge(usize::MAX, 0, ELF64_SYM_SIZE, ".symtab")
                .expect_err("checked_add overflow must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // Helper: appends a single large zeroed `payload_rows * 24` symbol-table payload (all
        // valid STN_UNDEF-like zero rows so no IFUNC/duplicate errors occur, and sharing the tiny
        // existing `.strtab` so `StrtabIndexCache` stays far below its byte budget), then appends
        // `alias_count` section headers of `sh_type` pointing into that payload (either exact
        // aliases when `step_rows == 0`, or distinct shifted windows when `step_rows > 0`).
        let build_aliased_dyn = |sh_type: u32, payload_rows: usize, alias_count: usize, step_rows: usize| {
            let mut elf = base.clone();
            let payload_off = align_up(elf.len(), 8).unwrap();
            elf.resize(payload_off, 0);
            let payload_bytes = payload_rows * ELF64_SYM_SIZE;
            elf.resize(payload_off + payload_bytes, 0);

            let new_shoff = align_up(elf.len(), 8).unwrap();
            elf.resize(new_shoff, 0);
            elf.extend_from_slice(&orig_shdrs);
            for k in 0..alias_count {
                let shift_rows = k * step_rows;
                assert!(shift_rows < payload_rows);
                let off = payload_off + shift_rows * ELF64_SYM_SIZE;
                let sz = (payload_rows - shift_rows) * ELF64_SYM_SIZE;
                write_shdr(
                    &mut elf,
                    &ShdrOwned {
                        sh_name: 0,
                        sh_type,
                        sh_flags: 0,
                        sh_addr: 0,
                        sh_offset: off as u64,
                        sh_size: sz as u64,
                        sh_link: orig_strtab_idx,
                        sh_info: 1,
                        sh_addralign: 8,
                        sh_entsize: ELF64_SYM_SIZE as u64,
                    },
                    ELF64_SHDR_MIN_SIZE,
                );
            }
            let total_shnum = (orig_shnum + alias_count) as u16;
            elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
            elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());
            elf
        };

        // ---------------------------------------------------------------------
        // (b) Negative control 1: exact-aliased `SHT_SYMTAB` headers exceeding
        //     physical capacity (`file_len / 24`) fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let exact_aliased_symtab = build_aliased_dyn(SHT_SYMTAB, 200, 10, 0);
        assert!(
            200 * 10 > exact_aliased_symtab.len() / ELF64_SYM_SIZE,
            "10x exact-aliased 200-row SHT_SYMTAB must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&exact_aliased_symtab, "sum_ab")
                .expect_err("exact-aliased SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exact_aliased_symtab,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only exact-aliased SHT_SYMTAB must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (c) Negative control 2: shifted/overlapping `SHT_SYMTAB` headers
        //     (every header has a distinct `(sh_offset, sh_size)`) exceeding
        //     physical capacity MUST ALSO fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let shifted_aliased_symtab = build_aliased_dyn(SHT_SYMTAB, 200, 10, 1);
        let shifted_rows: usize = (0..10).map(|k| 200 - k).sum();
        assert!(
            shifted_rows > shifted_aliased_symtab.len() / ELF64_SYM_SIZE,
            "10x shifted-overlapping SHT_SYMTAB must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&shifted_aliased_symtab, "sum_ab")
                .expect_err("shifted-overlapping SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &shifted_aliased_symtab,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only shifted-overlapping SHT_SYMTAB must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (d) Negative control 3: aliased auxiliary `SHT_DYNSYM` headers scanned
        //     via `scan_symbol_table_for_ifunc` MUST fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let aliased_aux_dynsym = build_aliased_dyn(SHT_DYNSYM, 200, 10, 1);
        assert_eq!(
            extract_elf_symbol_text(&aliased_aux_dynsym, "sum_ab")
                .expect_err("aliased auxiliary SHT_DYNSYM exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &aliased_aux_dynsym,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only aliased auxiliary SHT_DYNSYM must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (e) Negative control 4: `ET_REL` relocatable object with aliased
        //     auxiliary `SHT_SYMTAB` headers MUST fail closed in
        //     `extract_relocatable_symbol_text` with `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("normal ET_REL must succeed")
                .bytes,
            code
        );
        let parsed_rel = parse_elf64_full(&rel_base).expect("parse base ET_REL");
        let rel_shnum = parsed_rel.sections.len();
        let rel_shoff = u64::from_le_bytes(rel_base[40..48].try_into().unwrap()) as usize;
        let rel_shdrs = rel_base[rel_shoff..rel_shoff + rel_shnum * ELF64_SHDR_MIN_SIZE].to_vec();
        let rel_strtab_idx = parsed_rel
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("ET_REL has .symtab")
            .sh_link;

        let mut rel_aliased = rel_base;
        let rel_payload_off = align_up(rel_aliased.len(), 8).unwrap();
        let rel_payload_rows = 120usize;
        rel_aliased.resize(rel_payload_off + rel_payload_rows * ELF64_SYM_SIZE, 0);
        let rel_new_shoff = align_up(rel_aliased.len(), 8).unwrap();
        rel_aliased.resize(rel_new_shoff, 0);
        rel_aliased.extend_from_slice(&rel_shdrs);
        let rel_aliases = 8usize;
        for k in 0..rel_aliases {
            let off = rel_payload_off + k * ELF64_SYM_SIZE;
            let sz = (rel_payload_rows - k) * ELF64_SYM_SIZE;
            write_shdr(
                &mut rel_aliased,
                &ShdrOwned {
                    sh_name: 0,
                    sh_type: SHT_SYMTAB,
                    sh_flags: 0,
                    sh_addr: 0,
                    sh_offset: off as u64,
                    sh_size: sz as u64,
                    sh_link: rel_strtab_idx,
                    sh_info: 1,
                    sh_addralign: 8,
                    sh_entsize: ELF64_SYM_SIZE as u64,
                },
                ELF64_SHDR_MIN_SIZE,
            );
        }
        rel_aliased[40..48].copy_from_slice(&(rel_new_shoff as u64).to_le_bytes());
        rel_aliased[60..62].copy_from_slice(&((rel_shnum + rel_aliases) as u16).to_le_bytes());
        let rel_rows_sum: usize = (0..rel_aliases).map(|k| rel_payload_rows - k).sum();
        assert!(
            rel_rows_sum > rel_aliased.len() / ELF64_SYM_SIZE,
            "ET_REL aliased SHT_SYMTAB rows must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&rel_aliased, "sum_ab")
                .expect_err("ET_REL aliased SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
    }

    #[test]
    fn r36_p2_3_bounds_cumulative_relocation_scan_across_aliased_reloc_sections() {
        let code = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Positive control: normal `ET_DYN` with `DT_RELA` + matching
        //     `.rela.dyn` (`SHT_RELA`) section scans the physical relocation
        //     table twice (well within `2 * file_len`) and passes cleanly.
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE)),
                    (SYNTHETIC_GOT_VADDR + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let parsed_base = parse_elf64_full(&base).expect("parse base ET_DYN with DT_RELA");
        let orig_rela = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .expect("base ET_DYN has .rela.dyn");
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .expect("base ET_DYN has .dynsym");
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();

        // Direct `RelocScanBudget` check across both DT_RELA and `.rela.dyn` views.
        let mut direct_budget = RelocScanBudget::new(parsed_base.file_len);
        assert_eq!(
            direct_budget.max_reloc_bytes(),
            parsed_base.file_len.saturating_mul(2)
        );
        let dest_policy = DynamicRelocDestPolicy::new(
            vec![VaddrInterval::new(SYNTHETIC_GOT_VADDR, SYNTHETIC_GOT_VADDR + 0x100).unwrap()],
            Vec::new(),
        );
        scan_reloc_table(
            orig_rela.data,
            ELF64_RELA_SIZE,
            ELF64_RELA_SIZE,
            RelocTableScanCtx {
                symtab: Some(orig_dynsym),
                fn_overlap: None,
                policy: RelocTablePolicy::DynamicSelfContained(&dest_policy),
                relative_prefix: None,
            },
            &mut direct_budget,
            "DT_RELA",
        )
        .expect("DT_RELA scan within budget must succeed");
        scan_reloc_table(
            orig_rela.data,
            ELF64_RELA_SIZE,
            ELF64_RELA_SIZE,
            RelocTableScanCtx {
                symtab: Some(orig_dynsym),
                fn_overlap: None,
                policy: RelocTablePolicy::DynamicSelfContained(&dest_policy),
                relative_prefix: None,
            },
            &mut direct_budget,
            ".rela.dyn",
        )
        .expect("matching .rela.dyn scan within budget must succeed");
        assert_eq!(direct_budget.cumulative_reloc_bytes(), orig_rela.data.len() * 2);
        assert!(direct_budget.cumulative_reloc_bytes() <= direct_budget.max_reloc_bytes());

        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("normal DT_RELA + matching .rela.dyn must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only normal DT_RELA + matching .rela.dyn must succeed")
                .bytes,
            code
        );

        // ---------------------------------------------------------------------
        // (b) Checked-mul and checked-add overflow negative controls on
        //     `RelocScanBudget::charge` fail closed with
        //     `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let mut mul_overflow_budget = RelocScanBudget::new(4096);
        assert_eq!(
            mul_overflow_budget
                .charge(usize::MAX, ELF64_RELA_SIZE, ".rela.dyn")
                .expect_err("checked_mul overflow must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        let mut add_overflow_budget = RelocScanBudget::new(4096);
        add_overflow_budget
            .charge(1, ELF64_RELA_SIZE, ".rela.dyn")
            .expect("single relocation entry fits");
        assert_eq!(
            add_overflow_budget
                .charge(usize::MAX, 1, ".rela.dyn")
                .expect_err("checked_add overflow must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        // Helper: appends a zeroed `payload_entries * entry_size` relocation payload (all valid
        // `R_X86_64_NONE` entries with `r_sym == 0`, so no reloc-policy or symbol errors trigger)
        // and `alias_count` non-ALLOC relocation section headers pointing into that payload
        // (exact aliases when `step_entries == 0`, shifted overlapping windows when `step_entries > 0`).
        let build_aliased_dyn_reloc =
            |sh_type: u32, entry_size: usize, payload_entries: usize, alias_count: usize, step_entries: usize| {
                let mut elf = base.clone();
                let payload_off = align_up(elf.len(), 8).unwrap();
                elf.resize(payload_off + payload_entries * entry_size, 0);

                let new_shoff = align_up(elf.len(), 8).unwrap();
                elf.resize(new_shoff, 0);
                elf.extend_from_slice(&orig_shdrs);
                for k in 0..alias_count {
                    let shift = k * step_entries;
                    assert!(shift < payload_entries);
                    let off = payload_off + shift * entry_size;
                    let sz = (payload_entries - shift) * entry_size;
                    write_shdr(
                        &mut elf,
                        &ShdrOwned {
                            sh_name: 0,
                            sh_type,
                            sh_flags: 0,
                            sh_addr: 0,
                            sh_offset: off as u64,
                            sh_size: sz as u64,
                            sh_link: orig_dynsym.index as u32,
                            sh_info: 0,
                            sh_addralign: 8,
                            sh_entsize: entry_size as u64,
                        },
                        ELF64_SHDR_MIN_SIZE,
                    );
                }
                let total_shnum = (orig_shnum + alias_count) as u16;
                elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
                elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());
                elf
            };

        // ---------------------------------------------------------------------
        // (c) Negative control: aliased/duplicate `SHT_RELA` (both exact and
        //     shifted-overlapping) and `SHT_REL` headers on `ET_DYN` exceeding
        //     `2 * file_len` fail closed with `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let exact_aliased_rela = build_aliased_dyn_reloc(SHT_RELA, ELF64_RELA_SIZE, 500, 10, 0);
        assert!(
            500 * ELF64_RELA_SIZE * 10 > exact_aliased_rela.len() * 2,
            "10x exact-aliased 500-entry SHT_RELA must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_symbol_text(&exact_aliased_rela, "sum_ab")
                .expect_err("exact-aliased SHT_RELA exceeding budget must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exact_aliased_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only exact-aliased SHT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        let shifted_aliased_rela = build_aliased_dyn_reloc(SHT_RELA, ELF64_RELA_SIZE, 500, 10, 1);
        let shifted_rela_bytes: usize = (0..10).map(|k| (500 - k) * ELF64_RELA_SIZE).sum();
        assert!(
            shifted_rela_bytes > shifted_aliased_rela.len() * 2,
            "10x shifted-overlapping SHT_RELA must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_symbol_text(&shifted_aliased_rela, "sum_ab")
                .expect_err("shifted-overlapping SHT_RELA exceeding budget must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &shifted_aliased_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only shifted-overlapping SHT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        let aliased_dyn_rel = build_aliased_dyn_reloc(SHT_REL, ELF64_REL_SIZE, 800, 10, 1);
        let shifted_dyn_rel_bytes: usize = (0..10).map(|k| (800 - k) * ELF64_REL_SIZE).sum();
        assert!(
            shifted_dyn_rel_bytes > aliased_dyn_rel.len() * 2,
            "10x shifted-overlapping SHT_REL on ET_DYN must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &aliased_dyn_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only aliased SHT_REL must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (d) Negative control: aliased/duplicate `SHT_RELA` and `SHT_REL`
        //     headers on `ET_REL` exceeding `2 * file_len` fail closed in
        //     `extract_relocatable_symbol_text` with
        //     `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("normal ET_REL must succeed")
                .bytes,
            code
        );
        let parsed_rel = parse_elf64_full(&rel_base).expect("parse base ET_REL");
        let rel_shnum = parsed_rel.sections.len();
        let rel_shoff = u64::from_le_bytes(rel_base[40..48].try_into().unwrap()) as usize;
        let rel_shdrs = rel_base[rel_shoff..rel_shoff + rel_shnum * ELF64_SHDR_MIN_SIZE].to_vec();
        let rel_symtab_idx = parsed_rel
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("ET_REL has .symtab")
            .index as u32;

        for &(sh_type, entry_size, label) in &[
            (SHT_RELA, ELF64_RELA_SIZE, "SHT_RELA"),
            (SHT_REL, ELF64_REL_SIZE, "SHT_REL"),
        ] {
            let mut rel_aliased = rel_base.clone();
            let payload_off = align_up(rel_aliased.len(), 8).unwrap();
            let payload_entries = 200usize;
            rel_aliased.resize(payload_off + payload_entries * entry_size, 0);
            let new_shoff = align_up(rel_aliased.len(), 8).unwrap();
            rel_aliased.resize(new_shoff, 0);
            rel_aliased.extend_from_slice(&rel_shdrs);
            let alias_count = 10usize;
            for k in 0..alias_count {
                let off = payload_off + k * entry_size;
                let sz = (payload_entries - k) * entry_size;
                write_shdr(
                    &mut rel_aliased,
                    &ShdrOwned {
                        sh_name: 0,
                        sh_type,
                        sh_flags: 0,
                        sh_addr: 0,
                        sh_offset: off as u64,
                        sh_size: sz as u64,
                        sh_link: rel_symtab_idx,
                        sh_info: 0,
                        sh_addralign: 8,
                        sh_entsize: entry_size as u64,
                    },
                    ELF64_SHDR_MIN_SIZE,
                );
            }
            rel_aliased[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
            rel_aliased[60..62].copy_from_slice(&((rel_shnum + alias_count) as u16).to_le_bytes());
            let total_bytes: usize = (0..alias_count)
                .map(|k| (payload_entries - k) * entry_size)
                .sum();
            assert!(
                total_bytes > rel_aliased.len() * 2,
                "ET_REL aliased {label} bytes ({total_bytes}) must exceed 2 * file_len ({})",
                rel_aliased.len() * 2
            );
            assert_eq!(
                extract_elf_symbol_text(&rel_aliased, "sum_ab")
                    .expect_err("ET_REL aliased relocation section exceeding budget must fail closed")
                    .code,
                "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
            );
        }
    }
}
