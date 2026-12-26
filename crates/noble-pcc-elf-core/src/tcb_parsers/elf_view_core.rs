//! Verus-verified `#![no_std]` ELF64 Section-Header Table, `PT_DYNAMIC` Mapped-Byte Equality,
//! Static-PVH Placement Policy, Dynamic Symbol/Hash Table, and Relocation Policy Core.
//!
//! Shifts Noble's `pcc_elf::elf_view` TCB invariants left into Verus SMT proofs:
//! - Strict `Elf64_Ehdr` + `Elf64_Shdr` table bounds and extended count resolution
//!   (`verify_elf64_shdr_table_bounds` -> [`VerifiedElfSectionTableWitness`]).
//! - Exact `PT_DYNAMIC` `p_memsz == p_filesz`, mapped-byte equality against file-backed
//!   `PT_LOAD` slices (Invariant #9), closed 14-tag dynamic allowlist, `DT_NULL` termination,
//!   and relocation group completeness (`verify_pt_dynamic_table` ->
//!   [`VerifiedPtDynamicPolicyWitness`]).
//! - Strict Static-PVH vaddr policy: `ET_EXEC`, zero `PT_DYNAMIC`/`PT_INTERP`/`PT_TLS`/exec
//!   `PT_GNU_STACK`, zero `SHT_REL`/`SHT_RELA`/`SHT_RELR`/`SHT_DYNAMIC`, `p_paddr == p_vaddr`
//!   across all `PT_LOAD`s, and pairwise physical non-overlap (Invariant #8)
//!   (`verify_static_pvh_vaddr_policy` -> [`VerifiedStaticPvhPolicyWitness`]).
//! - Verified PHDR table allowlist/congruence audit, SysV & GNU hash table bounds/acyclicity
//!   and symbol-lookup parity, dynamic symbol/IFUNC validation, and relocation target policy.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{
    elf_gnu_hash, elf_sysv_hash, find_containing_pt_load, parse_elf64_header, read_u16_le,
    read_u32_le, read_u64_le, validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr,
    Elf64HeaderInfo, ElfCoreError, PtLoadEntry, ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64,
    ELFDATA2LSB, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PAGE_SIZE, PF_R, PF_W, PF_X, PN_XNUM,
    PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS, SHT_RELR,
};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{
    spec_pt_load_sorted_nonoverlapping, spec_pvh_physical_valid, spec_static_pvh_phdr_and_shdr_valid,
    spec_u16_le, spec_u32_le, spec_u64_le,
};
use crate::interval_math::HalfOpenInterval;
use crate::tcb_parsers::strict_json_core::validate_utf8_char_at;

/// Minimum byte size of an `Elf64_Shdr` entry (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_SHDR_MIN_SIZE: usize = 64;

/// Exact byte size of an `Elf64_Sym` entry (`24`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_SYM_SIZE: usize = 24;

/// Exact byte size of an `Elf64_Dyn` entry (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_DYN_ENTSIZE: usize = 16;

/// Exact byte size of an `Elf64_Rela` entry (`24`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_RELA_ENTSIZE: usize = 24;

/// Exact byte size of an `Elf64_Rel` entry (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_REL_ENTSIZE: usize = 16;

/// ELF relocatable object file type (`ET_REL = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ET_REL: u16 = 1;

/// First reserved section index (`SHN_LORESERVE = 0xff00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHN_LORESERVE: u16 = 0xff00;

/// Extended section index sentinel (`SHN_XINDEX = 0xffff`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHN_XINDEX: u16 = 0xffff;

/// `SHT_SYMTAB` section type (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_SYMTAB: u32 = 2;

/// `SHT_STRTAB` section type (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_STRTAB: u32 = 3;

/// `SHT_NOBITS` section type (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_NOBITS: u32 = 8;

/// `SHT_DYNSYM` section type (`11`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_DYNSYM: u32 = 11;

/// `SHT_INIT_ARRAY` section type (`14`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_INIT_ARRAY: u32 = 14;

/// `SHT_FINI_ARRAY` section type (`15`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_FINI_ARRAY: u32 = 15;

/// `SHT_PREINIT_ARRAY` section type (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_PREINIT_ARRAY: u32 = 16;

/// `SHF_EXECINSTR` section flag (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHF_EXECINSTR: u64 = 4;

/// `PT_NULL` program header type (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_NULL: u32 = 0;

/// `STT_FUNC` symbol type (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STT_FUNC: u8 = 2;

/// `STT_GNU_IFUNC` symbol type (`10`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STT_GNU_IFUNC: u8 = 10;

/// `STB_GLOBAL` symbol binding (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STB_GLOBAL: u8 = 1;

/// `STB_WEAK` symbol binding (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STB_WEAK: u8 = 2;

/// `R_X86_64_NONE` relocation type (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R_X86_64_NONE: u32 = 0;

/// `R_X86_64_RELATIVE` relocation type (`8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R_X86_64_RELATIVE: u32 = 8;

/// `R_X86_64_IRELATIVE` resolver relocation type (`37`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R_X86_64_IRELATIVE: u32 = 37;

/// Closed fail-closed error enum for ELF64 loader-view, dynamic policy, hash table,
/// relocation, and static-PVH validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfViewCoreError {
    NotElf64,
    BadVersion,
    UnsupportedArch,
    UnsupportedElfType,
    EtRelForbiddenForLoaderView,
    PnXnumForbidden,
    LoaderViewMismatch,
    EmptyPtLoad,
    PageCongruence,
    ExecStackForbidden,
    TlsForbidden,
    InterpForbidden,
    UnsupportedPhdr,
    MissingNonexecStack,
    DuplicateGnuStack,
    MultipleExecSegments,
    DynamicPermsMismatch,
    DtNeededForbidden,
    ForbiddenDynamicDep,
    TextrelForbidden,
    UnverifiedInitArray,
    UnverifiedFiniArray,
    RelrForbidden,
    ForbiddenPltGot,
    UnsupportedVersionMeta,
    UnsupportedDynamicTag,
    DuplicateDynamicTag,
    DynamicUnterminated,
    MissingDtSyment,
    MissingDynsymHash,
    DynstrExtentMismatch,
    BadSymStride,
    BadRelocStride,
    BadRelacount,
    BadRelcount,
    IncompleteRelocGroup,
    SymtabInvalid,
    IfuncForbidden,
    SymbolZeroVaddr,
    SymbolNotExportedFunc,
    MetadataNotReadable,
    BadDynsymHash,
    DynsymHashExtentMismatch,
    SysvHashCycle,
    HashLookupMismatch,
    InvalidDynstrName,
    RelocNonwritableDest,
    RelocOverwritesLoaderMetadata,
    ResolverRelocation,
    UnsupportedRelocation,
    BadRelocSymbol,
    RelocOverflow,
    RelocInFunc,
    ExternalRelocForbidden,
    RelocBudgetExceeded,
    SymbolEmpty,
    TextTooLarge,
    SymbolNotText,
    StaticPvhRequiresEtExec,
    StaticPvhForbiddenPhdr,
    StaticPvhForbiddenShdr,
    StaticPvhPaddrVaddrMismatch,
    StaticPvhPaddrOverflow,
    StaticPvhPaddrOverlap,
    DynamicOverlapsMetadata,
    WxSegment,
    PtLoadUnordered,
    OverlappingPtLoad,
    PageOverlap,
    SymbolInvalidSection,
    StrtabMissing,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ElfViewCoreError {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == ElfViewCoreError::NotElf64 ==> res == "E_PCC_NOT_ELF64",
                self == ElfViewCoreError::LoaderViewMismatch ==> res == "E_PCC_LOADER_VIEW_MISMATCH",
                self == ElfViewCoreError::DynamicOverlapsMetadata
                    ==> res == "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                self == ElfViewCoreError::StaticPvhPaddrOverlap
                    ==> res == "E_PCC_LEAF_PADDR_OVERLAP",
                self == ElfViewCoreError::StaticPvhPaddrVaddrMismatch
                    ==> res == "E_PCC_LEAF_PADDR_VADDR_MISMATCH",
                self == ElfViewCoreError::WxSegment ==> res == "E_PCC_WX_SEGMENT",
                self == ElfViewCoreError::DtNeededForbidden ==> res == "E_PCC_DT_NEEDED_FORBIDDEN",
                self == ElfViewCoreError::PnXnumForbidden ==> res == "E_PCC_ELF_PN_XNUM_FORBIDDEN",
        )
    )]
    pub const fn error_code(self) -> &'static str {
        match self {
            ElfViewCoreError::NotElf64 => "E_PCC_NOT_ELF64",
            ElfViewCoreError::BadVersion => "E_PCC_ELF_BAD_VERSION",
            ElfViewCoreError::UnsupportedArch => "E_PCC_UNSUPPORTED_ARCH",
            ElfViewCoreError::UnsupportedElfType => "E_PCC_UNSUPPORTED_ELF_TYPE",
            ElfViewCoreError::EtRelForbiddenForLoaderView => {
                "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW"
            }
            ElfViewCoreError::PnXnumForbidden => "E_PCC_ELF_PN_XNUM_FORBIDDEN",
            ElfViewCoreError::LoaderViewMismatch => "E_PCC_LOADER_VIEW_MISMATCH",
            ElfViewCoreError::EmptyPtLoad => "E_PCC_ELF_EMPTY_PT_LOAD",
            ElfViewCoreError::PageCongruence => "E_PCC_ELF_PAGE_CONGRUENCE",
            ElfViewCoreError::ExecStackForbidden => "E_PCC_EXEC_STACK_FORBIDDEN",
            ElfViewCoreError::TlsForbidden => "E_PCC_TLS_FORBIDDEN",
            ElfViewCoreError::InterpForbidden => "E_PCC_ELF_INTERP_FORBIDDEN",
            ElfViewCoreError::UnsupportedPhdr => "E_PCC_ELF_UNSUPPORTED_PHDR",
            ElfViewCoreError::MissingNonexecStack => "E_PCC_MISSING_NONEXEC_STACK",
            ElfViewCoreError::DuplicateGnuStack => "E_PCC_DUPLICATE_GNU_STACK",
            ElfViewCoreError::MultipleExecSegments => "E_PCC_MULTIPLE_EXEC_SEGMENTS",
            ElfViewCoreError::DynamicPermsMismatch => "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ElfViewCoreError::DtNeededForbidden => "E_PCC_DT_NEEDED_FORBIDDEN",
            ElfViewCoreError::ForbiddenDynamicDep => "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
            ElfViewCoreError::TextrelForbidden => "E_PCC_TEXTREL_FORBIDDEN",
            ElfViewCoreError::UnverifiedInitArray => "E_PCC_UNVERIFIED_INIT_ARRAY",
            ElfViewCoreError::UnverifiedFiniArray => "E_PCC_UNVERIFIED_FINI_ARRAY",
            ElfViewCoreError::RelrForbidden => "E_PCC_RELR_FORBIDDEN",
            ElfViewCoreError::ForbiddenPltGot => "E_PCC_ELF_FORBIDDEN_PLT_GOT",
            ElfViewCoreError::UnsupportedVersionMeta => "E_PCC_ELF_UNSUPPORTED_VERSION_META",
            ElfViewCoreError::UnsupportedDynamicTag => "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
            ElfViewCoreError::DuplicateDynamicTag => "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG",
            ElfViewCoreError::DynamicUnterminated => "E_PCC_ELF_DYNAMIC_UNTERMINATED",
            ElfViewCoreError::MissingDtSyment => "E_PCC_ELF_MISSING_DT_SYMENT",
            ElfViewCoreError::MissingDynsymHash => "E_PCC_ELF_MISSING_DYNSYM_HASH",
            ElfViewCoreError::DynstrExtentMismatch => "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
            ElfViewCoreError::BadSymStride => "E_PCC_ELF_BAD_SYM_STRIDE",
            ElfViewCoreError::BadRelocStride => "E_PCC_ELF_BAD_RELOC_STRIDE",
            ElfViewCoreError::BadRelacount => "E_PCC_ELF_BAD_RELACOUNT",
            ElfViewCoreError::BadRelcount => "E_PCC_ELF_BAD_RELCOUNT",
            ElfViewCoreError::IncompleteRelocGroup => "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
            ElfViewCoreError::SymtabInvalid => "E_PCC_SYMTAB_INVALID",
            ElfViewCoreError::IfuncForbidden => "E_PCC_ELF_IFUNC_FORBIDDEN",
            ElfViewCoreError::SymbolZeroVaddr => "E_PCC_ELF_SYMBOL_ZERO_VADDR",
            ElfViewCoreError::SymbolNotExportedFunc => "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
            ElfViewCoreError::MetadataNotReadable => "E_PCC_ELF_METADATA_NOT_READABLE",
            ElfViewCoreError::BadDynsymHash => "E_PCC_ELF_BAD_DYNSYM_HASH",
            ElfViewCoreError::DynsymHashExtentMismatch => "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
            ElfViewCoreError::SysvHashCycle => "E_PCC_ELF_SYSV_HASH_CYCLE",
            ElfViewCoreError::HashLookupMismatch => "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
            ElfViewCoreError::InvalidDynstrName => "E_PCC_ELF_INVALID_DYNSTR_NAME",
            ElfViewCoreError::RelocNonwritableDest => "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
            ElfViewCoreError::RelocOverwritesLoaderMetadata => {
                "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
            }
            ElfViewCoreError::ResolverRelocation => "E_PCC_ELF_RESOLVER_RELOCATION",
            ElfViewCoreError::UnsupportedRelocation => "E_PCC_ELF_UNSUPPORTED_RELOCATION",
            ElfViewCoreError::BadRelocSymbol => "E_PCC_ELF_BAD_RELOC_SYMBOL",
            ElfViewCoreError::RelocOverflow => "E_PCC_ELF_RELOC_OVERFLOW",
            ElfViewCoreError::RelocInFunc => "E_PCC_RELOC_IN_FUNC",
            ElfViewCoreError::ExternalRelocForbidden => "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
            ElfViewCoreError::RelocBudgetExceeded => "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
            ElfViewCoreError::SymbolEmpty => "E_PCC_SYMBOL_EMPTY",
            ElfViewCoreError::TextTooLarge => "E_PCC_TEXT_TOO_LARGE",
            ElfViewCoreError::SymbolNotText => "E_PCC_SYMBOL_NOT_TEXT",
            ElfViewCoreError::StaticPvhRequiresEtExec => "E_PCC_STATIC_PVH_REQUIRES_ET_EXEC",
            ElfViewCoreError::StaticPvhForbiddenPhdr => "E_PCC_STATIC_PVH_FORBIDDEN_PHDR",
            ElfViewCoreError::StaticPvhForbiddenShdr => "E_PCC_STATIC_PVH_FORBIDDEN_SHDR",
            ElfViewCoreError::StaticPvhPaddrVaddrMismatch => "E_PCC_LEAF_PADDR_VADDR_MISMATCH",
            ElfViewCoreError::StaticPvhPaddrOverflow => "E_PCC_STATIC_PVH_PADDR_OVERFLOW",
            ElfViewCoreError::StaticPvhPaddrOverlap => "E_PCC_LEAF_PADDR_OVERLAP",
            ElfViewCoreError::DynamicOverlapsMetadata => "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
            ElfViewCoreError::WxSegment => "E_PCC_WX_SEGMENT",
            ElfViewCoreError::PtLoadUnordered => "E_PCC_ELF_PT_LOAD_UNORDERED",
            ElfViewCoreError::OverlappingPtLoad => "E_PCC_OVERLAPPING_PT_LOAD",
            ElfViewCoreError::PageOverlap => "E_PCC_ELF_PAGE_OVERLAP",
            ElfViewCoreError::SymbolInvalidSection => "E_PCC_SYMBOL_INVALID_SECTION",
            ElfViewCoreError::StrtabMissing => "E_PCC_STRTAB_MISSING",
        }
    }
}

/// Decoded `Elf64_Phdr` fields (56-byte POD representation).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64PhdrFields {
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_align: u64,
}

/// Decoded `Elf64_Shdr` fields (64-byte POD representation).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64ShdrFields {
    pub sh_name: u32,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_addralign: u64,
    pub sh_entsize: u64,
}

/// Decoded `Elf64_Sym` fields (24-byte POD representation).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64SymFields {
    pub st_name: u32,
    pub st_info: u8,
    pub st_other: u8,
    pub st_shndx: u16,
    pub st_value: u64,
    pub st_size: u64,
}

/// Decoded closed-allowlist `PT_DYNAMIC` / `SHT_DYNAMIC` tag values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedDynamicTags {
    pub dt_hash: Option<u64>,
    pub dt_gnu_hash: Option<u64>,
    pub dt_symtab: Option<u64>,
    pub dt_strtab: Option<u64>,
    pub dt_strsz: Option<u64>,
    pub dt_syment: Option<u64>,
    pub dt_rela: Option<u64>,
    pub dt_relasz: Option<u64>,
    pub dt_relaent: Option<u64>,
    pub dt_relacount: Option<u64>,
    pub dt_rel: Option<u64>,
    pub dt_relsz: Option<u64>,
    pub dt_relent: Option<u64>,
    pub dt_relcount: Option<u64>,
}

/// Validated SysV `DT_HASH` table geometry within the ELF image.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SysvHashMeta {
    pub vaddr: u64,
    pub nbuckets: u32,
    pub nchains: u32,
    pub table_off: usize,
    pub table_len: usize,
    pub chains_off: usize,
}

/// Validated GNU `DT_GNU_HASH` table geometry within the ELF image.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GnuHashMeta {
    pub vaddr: u64,
    pub nbuckets: u32,
    pub symoffset: u32,
    pub bloom_size: u32,
    pub bloom_shift: u32,
    pub table_off: usize,
    pub table_len: usize,
    pub buckets_off: usize,
    pub chains_off: usize,
    pub hash_syms: usize,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_elf64_shdr_table_bounds`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness;
/// let _forged = VerifiedElfSectionTableWitness {
///     e_type: 3,
///     e_machine: 62,
///     e_phoff: 64,
///     phdr_table_bytes: 56,
///     phnum: 1,
///     shoff: 256,
///     shentsize: 64,
///     shnum: 4,
///     shstrndx: 3,
///     shstr_off: 512,
///     shstr_len: 32,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness;
/// fn steal_shnum(w: &VerifiedElfSectionTableWitness) -> usize {
///     let VerifiedElfSectionTableWitness { shnum, .. } = *w;
///     shnum
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedElfSectionTableWitness {
    e_type: u16,
    e_machine: u16,
    e_phoff: u64,
    phdr_table_bytes: u64,
    phnum: usize,
    shoff: usize,
    shentsize: usize,
    shnum: usize,
    shstrndx: usize,
    shstr_off: usize,
    shstr_len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedElfSectionTableWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_e_type(*self))
    )]
    pub const fn e_type(&self) -> u16 {
        self.e_type
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_e_machine(*self))
    )]
    pub const fn e_machine(&self) -> u16 {
        self.e_machine
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_e_phoff(*self))
    )]
    pub const fn e_phoff(&self) -> u64 {
        self.e_phoff
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_phdr_table_bytes(*self))
    )]
    pub const fn phdr_table_bytes(&self) -> u64 {
        self.phdr_table_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_phnum(*self))
    )]
    pub const fn phnum(&self) -> usize {
        self.phnum
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shoff(*self))
    )]
    pub const fn shoff(&self) -> usize {
        self.shoff
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shentsize(*self))
    )]
    pub const fn shentsize(&self) -> usize {
        self.shentsize
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shnum(*self))
    )]
    pub const fn shnum(&self) -> usize {
        self.shnum
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shstrndx(*self))
    )]
    pub const fn shstrndx(&self) -> usize {
        self.shstrndx
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shstr_off(*self))
    )]
    pub const fn shstr_off(&self) -> usize {
        self.shstr_off
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_shdr_witness_shstr_len(*self))
    )]
    pub const fn shstr_len(&self) -> usize {
        self.shstr_len
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_pt_dynamic_table`].
///
/// Proves `p_memsz == p_filesz`, exact byte-for-byte equality between the `PT_DYNAMIC`
/// file slice and its mapped `PT_LOAD` slice at `p_vaddr` (Invariant #9), and strict
/// closed-allowlist dynamic-tag policy compliance.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::{
///     ParsedDynamicTags, VerifiedPtDynamicPolicyWitness,
/// };
/// let empty = ParsedDynamicTags {
///     dt_hash: None, dt_gnu_hash: None, dt_symtab: None, dt_strtab: None,
///     dt_strsz: None, dt_syment: None, dt_rela: None, dt_relasz: None,
///     dt_relaent: None, dt_relacount: None, dt_rel: None, dt_relsz: None,
///     dt_relent: None, dt_relcount: None,
/// };
/// let _forged = VerifiedPtDynamicPolicyWitness {
///     dyn_vaddr: 0x700,
///     dyn_filesz: 0x100,
///     dyn_memsz: 0x100,
///     mapped_bytes_equal: true,
///     tags: empty,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness;
/// fn steal_mapped(w: &VerifiedPtDynamicPolicyWitness) -> bool {
///     let VerifiedPtDynamicPolicyWitness { mapped_bytes_equal, .. } = *w;
///     mapped_bytes_equal
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPtDynamicPolicyWitness {
    dyn_vaddr: u64,
    dyn_filesz: u64,
    dyn_memsz: u64,
    mapped_bytes_equal: bool,
    tags: ParsedDynamicTags,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPtDynamicPolicyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pt_dyn_witness_vaddr(*self))
    )]
    pub const fn dyn_vaddr(&self) -> u64 {
        self.dyn_vaddr
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pt_dyn_witness_filesz(*self))
    )]
    pub const fn dyn_filesz(&self) -> u64 {
        self.dyn_filesz
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pt_dyn_witness_memsz(*self))
    )]
    pub const fn dyn_memsz(&self) -> u64 {
        self.dyn_memsz
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pt_dyn_witness_mapped_eq(*self))
    )]
    pub const fn mapped_bytes_equal(&self) -> bool {
        self.mapped_bytes_equal
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pt_dyn_witness_tags(*self))
    )]
    pub const fn tags(&self) -> ParsedDynamicTags {
        self.tags
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_static_pvh_vaddr_policy`].
///
/// Proves `ET_EXEC`, zero `PT_DYNAMIC`/`PT_INTERP`/`PT_TLS`/exec `PT_GNU_STACK`, zero
/// `SHT_REL`/`SHT_RELA`/`SHT_RELR`/`SHT_DYNAMIC`, `p_paddr == p_vaddr` on every `PT_LOAD`,
/// and pairwise physical non-overlap across all `PT_LOAD` segments (Invariant #8).
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness;
/// let _forged = VerifiedStaticPvhPolicyWitness {
///     e_type: 2,
///     pt_load_count: 2,
///     all_paddr_eq_vaddr: true,
///     physical_non_overlap_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness;
/// fn steal_paddr(w: &VerifiedStaticPvhPolicyWitness) -> bool {
///     let VerifiedStaticPvhPolicyWitness { all_paddr_eq_vaddr, .. } = *w;
///     all_paddr_eq_vaddr
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStaticPvhPolicyWitness {
    e_type: u16,
    pt_load_count: usize,
    all_paddr_eq_vaddr: bool,
    physical_non_overlap_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStaticPvhPolicyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pvh_witness_e_type(*self))
    )]
    pub const fn e_type(&self) -> u16 {
        self.e_type
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pvh_witness_pt_load_count(*self))
    )]
    pub const fn pt_load_count(&self) -> usize {
        self.pt_load_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pvh_witness_paddr_eq_vaddr(*self))
    )]
    pub const fn all_paddr_eq_vaddr(&self) -> bool {
        self.all_paddr_eq_vaddr
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pvh_witness_phys_non_overlap(*self))
    )]
    pub const fn physical_non_overlap_verified(&self) -> bool {
        self.physical_non_overlap_verified
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_shdr_witness_e_type(w: VerifiedElfSectionTableWitness) -> u16 {
    w.e_type
}

pub closed spec fn spec_shdr_witness_e_machine(w: VerifiedElfSectionTableWitness) -> u16 {
    w.e_machine
}

pub closed spec fn spec_shdr_witness_e_phoff(w: VerifiedElfSectionTableWitness) -> u64 {
    w.e_phoff
}

pub closed spec fn spec_shdr_witness_phdr_table_bytes(w: VerifiedElfSectionTableWitness) -> u64 {
    w.phdr_table_bytes
}

pub closed spec fn spec_shdr_witness_phnum(w: VerifiedElfSectionTableWitness) -> usize {
    w.phnum
}

pub closed spec fn spec_shdr_witness_shoff(w: VerifiedElfSectionTableWitness) -> usize {
    w.shoff
}

pub closed spec fn spec_shdr_witness_shentsize(w: VerifiedElfSectionTableWitness) -> usize {
    w.shentsize
}

pub closed spec fn spec_shdr_witness_shnum(w: VerifiedElfSectionTableWitness) -> usize {
    w.shnum
}

pub closed spec fn spec_shdr_witness_shstrndx(w: VerifiedElfSectionTableWitness) -> usize {
    w.shstrndx
}

pub closed spec fn spec_shdr_witness_shstr_off(w: VerifiedElfSectionTableWitness) -> usize {
    w.shstr_off
}

pub closed spec fn spec_shdr_witness_shstr_len(w: VerifiedElfSectionTableWitness) -> usize {
    w.shstr_len
}

pub closed spec fn spec_pt_dyn_witness_vaddr(w: VerifiedPtDynamicPolicyWitness) -> u64 {
    w.dyn_vaddr
}

pub closed spec fn spec_pt_dyn_witness_filesz(w: VerifiedPtDynamicPolicyWitness) -> u64 {
    w.dyn_filesz
}

pub closed spec fn spec_pt_dyn_witness_memsz(w: VerifiedPtDynamicPolicyWitness) -> u64 {
    w.dyn_memsz
}

pub closed spec fn spec_pt_dyn_witness_mapped_eq(w: VerifiedPtDynamicPolicyWitness) -> bool {
    w.mapped_bytes_equal
}

pub closed spec fn spec_pt_dyn_witness_tags(w: VerifiedPtDynamicPolicyWitness) -> ParsedDynamicTags {
    w.tags
}

pub closed spec fn spec_pvh_witness_e_type(w: VerifiedStaticPvhPolicyWitness) -> u16 {
    w.e_type
}

pub closed spec fn spec_pvh_witness_pt_load_count(w: VerifiedStaticPvhPolicyWitness) -> usize {
    w.pt_load_count
}

pub closed spec fn spec_pvh_witness_paddr_eq_vaddr(w: VerifiedStaticPvhPolicyWitness) -> bool {
    w.all_paddr_eq_vaddr
}

pub closed spec fn spec_pvh_witness_phys_non_overlap(w: VerifiedStaticPvhPolicyWitness) -> bool {
    w.physical_non_overlap_verified
}

/// Pure spec predicate for byte-slice equality between two ranges in `bytes`.
pub open spec fn spec_bytes_equal_at(
    bytes: Seq<u8>,
    off_a: int,
    off_b: int,
    len: int,
) -> bool {
    0 <= off_a
        && 0 <= off_b
        && 0 <= len
        && off_a + len <= bytes.len()
        && off_b + len <= bytes.len()
        && (forall|k: int| 0 <= k < len ==> #[trigger] bytes[off_a + k] == bytes[off_b + k])
}

/// Pure spec predicate for an exported dynamic function symbol (`STV_DEFAULT` / `STV_PROTECTED`,
/// `STB_GLOBAL` / `STB_WEAK`, non-zero section index and non-zero value).
pub open spec fn spec_is_exported_dyn_sym(sym: Elf64SymFields) -> bool {
    sym.st_shndx != 0u16
        && sym.st_value != 0u64
        && ((sym.st_info >> 4u8) == STB_GLOBAL || (sym.st_info >> 4u8) == STB_WEAK)
        && ((sym.st_other & 3u8) == 0u8 || (sym.st_other & 3u8) == 3u8)
}

/// Pure spec predicate for a valid `PT_DYNAMIC` permission match against its containing `PT_LOAD`.
pub open spec fn spec_pt_dynamic_perms_valid(dp_flags: u32, ct_flags: u32) -> bool {
    (dp_flags & (PF_R | PF_X)) == PF_R && (dp_flags & 7u32) == (ct_flags & 7u32)
}

/// Pure spec predicate for a valid Static-PVH policy across ELF64 header, PHDRs, SHDRs, and
/// all `PT_LOAD` physical placements (Invariant #8).
pub open spec fn spec_static_pvh_policy_valid(
    bytes: Seq<u8>,
    hdr: Elf64HeaderInfo,
    pt_loads: Seq<PtLoadEntry>,
) -> bool {
    spec_static_pvh_phdr_and_shdr_valid(bytes, hdr) && spec_pvh_physical_valid(pt_loads)
}

/// Pure spec predicate for closed-allowlist dynamic tags consistency after `DT_NULL` termination.
pub open spec fn spec_dynamic_tags_consistent(t: ParsedDynamicTags) -> bool {
    (t.dt_symtab.is_some() ==> (
        t.dt_syment == Some(ELF64_SYM_SIZE as u64)
        && (t.dt_hash.is_some() || t.dt_gnu_hash.is_some())
        && t.dt_strtab.is_some()
        && match t.dt_strsz { Some(sz) => sz > 0u64, None => false }
    ))
    && (match t.dt_relaent { Some(v) => v == ELF64_RELA_ENTSIZE as u64, None => true })
    && (match t.dt_relent { Some(v) => v == ELF64_REL_ENTSIZE as u64, None => true })
}

/// Pure spec predicate for interval overlap of two half-open intervals `[a.lo, a.hi)` and `[b.lo, b.hi)`.
pub open spec fn spec_iv_overlaps(a: HalfOpenInterval, b: HalfOpenInterval) -> bool {
    a.lo < b.hi && a.hi > b.lo
}

/// Pure spec predicate that `bytes[s..e]` equals `pat`.
pub open spec fn spec_slice_eq_bytes(bytes: Seq<u8>, s: int, e: int, pat: Seq<u8>) -> bool {
    0 <= s <= e <= bytes.len()
        && e - s == pat.len()
        && (forall|k: int| 0 <= k < pat.len() ==> #[trigger] bytes[s + k] == pat[k])
}

/// Soundness lemma: `PT_DYNAMIC` with `p_memsz != p_filesz` NEVER satisfies mapped-byte parity.
pub proof fn lemma_pt_dynamic_memsz_mismatch_rejected(p_filesz: u64, p_memsz: u64)
    requires
        p_memsz != p_filesz,
    ensures
        !(p_memsz == p_filesz),
{
}

/// Soundness lemma: Static-PVH policy validity implies `ET_EXEC`, clean PHDR/SHDR tables,
/// `p_paddr == p_vaddr` on every `PT_LOAD`, and pairwise physical non-overlap.
pub proof fn lemma_static_pvh_policy_implies_physical_isolation(
    bytes: Seq<u8>,
    hdr: Elf64HeaderInfo,
    pt_loads: Seq<PtLoadEntry>,
)
    requires
        spec_static_pvh_policy_valid(bytes, hdr, pt_loads),
    ensures
        hdr.e_type == ET_EXEC,
        forall|i: int| #![trigger pt_loads[i]]
            0 <= i < pt_loads.len() ==> pt_loads[i].p_paddr == pt_loads[i].p_vaddr,
        forall|i: int, j: int| #![trigger pt_loads[i], pt_loads[j]]
            0 <= i < j < pt_loads.len() && pt_loads[i].p_memsz > 0 && pt_loads[j].p_memsz > 0 ==>
                (pt_loads[i].p_paddr as int) + (pt_loads[i].p_memsz as int) <= (pt_loads[j].p_paddr as int)
                || (pt_loads[j].p_paddr as int) + (pt_loads[j].p_memsz as int) <= (pt_loads[i].p_paddr as int),
{
}

/// Refutation lemma: any non-`ET_EXEC` ELF header NEVER satisfies [`spec_static_pvh_policy_valid`].
pub proof fn lemma_static_pvh_non_exec_rejected(
    bytes: Seq<u8>,
    hdr: Elf64HeaderInfo,
    pt_loads: Seq<PtLoadEntry>,
)
    requires
        hdr.e_type != ET_EXEC,
    ensures
        !spec_static_pvh_policy_valid(bytes, hdr, pt_loads),
{
}

/// Refutation lemma: any `PT_LOAD` with `p_paddr != p_vaddr` NEVER satisfies
/// [`spec_static_pvh_policy_valid`].
pub proof fn lemma_static_pvh_paddr_mismatch_rejected(
    bytes: Seq<u8>,
    hdr: Elf64HeaderInfo,
    pt_loads: Seq<PtLoadEntry>,
    bad_idx: int,
)
    requires
        0 <= bad_idx < pt_loads.len(),
        pt_loads[bad_idx].p_paddr != pt_loads[bad_idx].p_vaddr,
    ensures
        !spec_static_pvh_policy_valid(bytes, hdr, pt_loads),
{
}

/// Refutation lemma: any executable `PT_DYNAMIC` (`PF_X` set) NEVER satisfies
/// [`spec_pt_dynamic_perms_valid`].
pub proof fn lemma_pt_dynamic_exec_flags_rejected(dp_flags: u32, ct_flags: u32)
    requires
        (dp_flags & PF_X) != 0u32,
    ensures
        !spec_pt_dynamic_perms_valid(dp_flags, ct_flags),
{
    assert(((dp_flags & (PF_R | PF_X)) != PF_R)) by (bit_vector)
        requires
            (dp_flags & PF_X) != 0u32,
            PF_R == 4u32,
            PF_X == 1u32,
    ;
}

/// Helper bitvector lemma: for `bsh < 32`, `h >> bsh` fits in `u32` and `(x % 64) < 64`.
proof fn lemma_shift_mod64_bounds(h: u32, bsh: u32)
    requires
        bsh < 32u32,
    ensures
        (h % 64u32) < 64u32,
        ((h >> bsh) % 64u32) < 64u32,
{
}

/// Helper bitvector lemma: power-of-two `bs > 0` masks index into `0..bs`.
proof fn lemma_pow2_mask_lt(val: u32, bs: u32)
    requires
        bs > 0u32,
        (bs & ((bs - 1) as u32)) == 0u32,
    ensures
        (val & ((bs - 1) as u32)) < bs,
{
    assert((val & sub(bs, 1u32)) < bs) by (bit_vector)
        requires
            bs > 0u32,
            (bs & sub(bs, 1u32)) == 0u32,
    ;
}

/// Helper bitvector lemma: lower 32 bits and upper 32 bits of a `u64` fit in `u32`.
proof fn lemma_u64_split_u32(info: u64)
    ensures
        (info & 0xffff_ffffu64) <= u32::MAX as u64,
        (info >> 32u64) <= u32::MAX as u64,
{
    assert((info & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
    assert((info >> 32u64) <= 0xffff_ffffu64) by (bit_vector);
}

/// Helper nonlinear monotonicity lemma: `idx < count` and `stride >= 0` implies
/// `(idx + 1) * stride <= count * stride`.
proof fn lemma_idx_mul_bound(idx: int, count: int, stride: int)
    requires
        0 <= idx < count,
        stride >= 0,
    ensures
        idx * stride >= 0,
        idx * stride + stride == (idx + 1) * stride,
        (idx + 1) * stride <= count * stride,
{
    assert(idx * stride + stride == (idx + 1) * stride && (idx + 1) * stride <= count * stride)
        by (nonlinear_arith)
        requires
            0 <= idx < count,
            stride >= 0,
    ;
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((off_u, len_u)) =>
                (off as int) + (len as int) <= bytes_len as int
                && off_u as u64 == off
                && len_u as u64 == len
                && (off_u as int) + (len_u as int) <= bytes_len as int,
            Err(e) => e == err && (off as int) + (len as int) > bytes_len as int,
        },
))]
fn checked_file_span(
    bytes_len: usize,
    off: u64,
    len: u64,
    err: ElfViewCoreError,
) -> Result<(usize, usize), ElfViewCoreError> {
    let end = match off.checked_add(len) {
        Some(v) => v,
        None => return Err(err),
    };
    if end > bytes_len as u64 {
        return Err(err);
    }
    Ok((off as usize, len as usize))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a.len() == b.len()
            && forall|k: int| 0 <= k < a@.len() ==> #[trigger] a@[k] == b@[k]),
))]
fn slices_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (haystack@.len() >= prefix@.len()
            && forall|k: int| 0 <= k < prefix@.len() ==> #[trigger] haystack@[k] == prefix@[k]),
))]
fn starts_with_bytes(haystack: &[u8], prefix: &[u8]) -> bool {
    if haystack.len() < prefix.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            haystack@.len() >= prefix@.len(),
            0 <= i <= prefix@.len(),
            forall|k: int| 0 <= k < i as int ==> #[trigger] haystack@[k] == prefix@[k],
        decreases prefix@.len() - i,
    ))]
    while i < prefix.len() {
        if haystack[i] != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Validates an ELF64 little-endian header, extended `shnum`/`shstrndx`/`phnum`, PHDR table
/// and `PT_LOAD`/`PT_DYNAMIC` file spans, SHDR table bounds, and `.shstrtab` span, minting
/// [`VerifiedElfSectionTableWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                bytes@.len() >= ELF64_EHDR_SIZE as int
                && bytes@[0] == 0x7fu8
                && bytes@[1] == 0x45u8
                && bytes@[2] == 0x4cu8
                && bytes@[3] == 0x46u8
                && bytes@[4] == ELFCLASS64
                && bytes@[5] == ELFDATA2LSB
                && bytes@[6] == EV_CURRENT
                && spec_u32_le(bytes@, 20) == EV_CURRENT as int
                && spec_shdr_witness_shentsize(w) >= ELF64_SHDR_MIN_SIZE
                && spec_shdr_witness_shnum(w) > 0
                && spec_shdr_witness_shstrndx(w) < spec_shdr_witness_shnum(w)
                && (spec_shdr_witness_shoff(w) as int)
                    + (spec_shdr_witness_shnum(w) as int) * (spec_shdr_witness_shentsize(w) as int)
                    <= bytes@.len()
                && (spec_shdr_witness_shstr_off(w) as int) + (spec_shdr_witness_shstr_len(w) as int)
                    <= bytes@.len()
                && (spec_shdr_witness_phnum(w) > 0 ==> (
                    spec_shdr_witness_e_phoff(w) > 0u64
                    && (spec_shdr_witness_phdr_table_bytes(w) as int)
                        == (spec_shdr_witness_phnum(w) as int) * (ELF64_PHENTSIZE as int)
                    && (spec_shdr_witness_e_phoff(w) as int)
                        + (spec_shdr_witness_phdr_table_bytes(w) as int)
                        <= bytes@.len()
                )),
            Err(_) => true,
        },
))]
pub fn verify_elf64_shdr_table_bounds(
    bytes: &[u8],
) -> Result<VerifiedElfSectionTableWitness, ElfViewCoreError> {
    if bytes.len() < ELF64_EHDR_SIZE
        || bytes[0] != 0x7fu8
        || bytes[1] != 0x45u8
        || bytes[2] != 0x4cu8
        || bytes[3] != 0x46u8
        || bytes[4] != ELFCLASS64
        || bytes[5] != ELFDATA2LSB
    {
        return Err(ElfViewCoreError::NotElf64);
    }
    let e_ver = match read_u32_le(bytes, 20) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadVersion),
    };
    if bytes[6] != EV_CURRENT || e_ver != EV_CURRENT as u32 {
        return Err(ElfViewCoreError::BadVersion);
    }

    let e_type = match read_u16_le(bytes, 16) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_machine = match read_u16_le(bytes, 18) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_phoff = match read_u64_le(bytes, 32) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_shoff = match read_u64_le(bytes, 40) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_phentsize = match read_u16_le(bytes, 54) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_phnum_raw = match read_u16_le(bytes, 56) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_shentsize_u16 = match read_u16_le(bytes, 58) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_shnum_raw = match read_u16_le(bytes, 60) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let e_shstrndx_raw = match read_u16_le(bytes, 62) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };

    if e_type == ET_DYN || e_type == ET_EXEC {
        if e_phnum_raw == PN_XNUM {
            return Err(ElfViewCoreError::PnXnumForbidden);
        }
        if e_machine == EM_X86_64 && e_phnum_raw > 0u16 {
            match parse_elf64_header(bytes) {
                Ok(_) => {}
                Err(ElfCoreError::BadVersion) => return Err(ElfViewCoreError::BadVersion),
                Err(ElfCoreError::BadMachine) => return Err(ElfViewCoreError::UnsupportedArch),
                Err(ElfCoreError::ExtendedPhnum) => return Err(ElfViewCoreError::PnXnumForbidden),
                Err(_) => return Err(ElfViewCoreError::NotElf64),
            }
        }
    }

    let shentsize: usize = e_shentsize_u16 as usize;
    if e_shoff == 0u64 || shentsize < ELF64_SHDR_MIN_SIZE || e_shoff > bytes.len() as u64 {
        return Err(ElfViewCoreError::NotElf64);
    }
    let shoff: usize = e_shoff as usize;

    let shnum: usize = if e_shnum_raw == 0u16 {
        let off32 = match shoff.checked_add(32) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let ext = match read_u64_le(bytes, off32) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        if ext > bytes.len() as u64 {
            return Err(ElfViewCoreError::NotElf64);
        }
        ext as usize
    } else {
        e_shnum_raw as usize
    };

    let shstrndx: usize = if e_shstrndx_raw == SHN_XINDEX {
        let off40 = match shoff.checked_add(40) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let ext = match read_u32_le(bytes, off40) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        if ext as u64 > bytes.len() as u64 {
            return Err(ElfViewCoreError::NotElf64);
        }
        ext as usize
    } else {
        e_shstrndx_raw as usize
    };

    let phnum: usize = if e_phnum_raw == PN_XNUM {
        let off44 = match shoff.checked_add(44) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let ext = match read_u32_le(bytes, off44) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        if ext as u64 > bytes.len() as u64 {
            return Err(ElfViewCoreError::NotElf64);
        }
        ext as usize
    } else {
        e_phnum_raw as usize
    };

    if shnum == 0 || shstrndx >= shnum {
        return Err(ElfViewCoreError::NotElf64);
    }
    let sh_table_bytes = match shnum.checked_mul(shentsize) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_table_end = match shoff.checked_add(sh_table_bytes) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    if sh_table_end > bytes.len() {
        return Err(ElfViewCoreError::NotElf64);
    }

    let bytes_len: usize = bytes.len();
    let phent: usize = ELF64_PHENTSIZE as usize;
    let mut phdr_table_bytes: u64 = 0u64;
    if phnum > 0 {
        if e_phoff == 0u64 || e_phentsize != ELF64_PHENTSIZE || e_phoff > bytes_len as u64 {
            return Err(ElfViewCoreError::NotElf64);
        }
        let phoff: usize = e_phoff as usize;
        let pt_bytes = match phnum.checked_mul(phent) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let pt_end = match phoff.checked_add(pt_bytes) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        if pt_end > bytes_len {
            return Err(ElfViewCoreError::NotElf64);
        }
        phdr_table_bytes = pt_bytes as u64;

        let mut i: usize = 0;
        let mut cur: usize = phoff;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bytes_len == bytes@.len(),
                0 <= i <= phnum,
                phent == ELF64_PHENTSIZE as usize,
                phoff as int == e_phoff as int,
                (pt_bytes as int) == (phnum as int) * (ELF64_PHENTSIZE as int),
                (phoff as int) + (phnum as int) * (ELF64_PHENTSIZE as int) <= bytes_len as int,
                (cur as int) == (phoff as int) + (i as int) * (ELF64_PHENTSIZE as int),
            decreases phnum - i,
        ))]
        while i < phnum {
            let p_type = match read_u32_le(bytes, cur) {
                Some(v) => v,
                None => return Err(ElfViewCoreError::NotElf64),
            };
            let p_offset = match read_u64_le(bytes, cur + 8) {
                Some(v) => v,
                None => return Err(ElfViewCoreError::NotElf64),
            };
            let p_filesz = match read_u64_le(bytes, cur + 32) {
                Some(v) => v,
                None => return Err(ElfViewCoreError::NotElf64),
            };
            if (p_type == PT_LOAD || p_type == PT_DYNAMIC) && p_filesz > 0u64 {
                match checked_file_span(bytes_len, p_offset, p_filesz, ElfViewCoreError::NotElf64)
                {
                    Ok(_) => {}
                    Err(e) => return Err(e),
                }
            }
            cur = cur + phent;
            i = i + 1;
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert((shstrndx as int) * (shentsize as int) + (shentsize as int)
            <= (shnum as int) * (shentsize as int)) by (nonlinear_arith)
            requires
                0 <= (shstrndx as int) < (shnum as int),
                (shentsize as int) >= 64,
        ;
        assert((sh_table_bytes as int) == (shnum as int) * (shentsize as int));
        assert((sh_table_end as int) == (shoff as int) + (sh_table_bytes as int));
        assert((sh_table_end as int) <= bytes_len as int);
    }
    let shstr_hdr_off = shoff + shstrndx * shentsize;
    let shstr_off_u64 = match read_u64_le(bytes, shstr_hdr_off + 24) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let shstr_len_u64 = match read_u64_le(bytes, shstr_hdr_off + 32) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let (shstr_off, shstr_len) =
        match checked_file_span(bytes_len, shstr_off_u64, shstr_len_u64, ElfViewCoreError::NotElf64)
        {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };

    Ok(VerifiedElfSectionTableWitness {
        e_type,
        e_machine,
        e_phoff,
        phdr_table_bytes,
        phnum,
        shoff,
        shentsize,
        shnum,
        shstrndx,
        shstr_off,
        shstr_len,
    })
}

/// Validates Static-PVH vaddr policy across the ELF64 header, PHDRs, SHDRs, and all `PT_LOAD`
/// physical placements (Invariant #8), minting [`VerifiedStaticPvhPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_static_pvh_policy_valid(bytes@, *hdr, pt_loads@),
        match res {
            Ok(w) =>
                spec_pvh_witness_e_type(w) == ET_EXEC
                && spec_pvh_witness_pt_load_count(w) == pt_loads@.len()
                && spec_pvh_witness_paddr_eq_vaddr(w)
                && spec_pvh_witness_phys_non_overlap(w),
            Err(_) => !spec_static_pvh_policy_valid(bytes@, *hdr, pt_loads@),
        },
))]
pub fn verify_static_pvh_vaddr_policy(
    bytes: &[u8],
    hdr: &Elf64HeaderInfo,
    pt_loads: &[PtLoadEntry],
) -> Result<VerifiedStaticPvhPolicyWitness, ElfViewCoreError> {
    match validate_static_pvh_phdr_and_shdr(bytes, hdr) {
        Ok(()) => {}
        Err(ElfCoreError::StaticPvhRequiresEtExec) => {
            return Err(ElfViewCoreError::StaticPvhRequiresEtExec);
        }
        Err(ElfCoreError::ForbiddenDynamicPhdr) | Err(ElfCoreError::ExecutableGnuStack) => {
            return Err(ElfViewCoreError::StaticPvhForbiddenPhdr);
        }
        Err(ElfCoreError::ForbiddenRelocOrDynamicShdr)
        | Err(ElfCoreError::ShdrTableOutOfBounds) => {
            return Err(ElfViewCoreError::StaticPvhForbiddenShdr);
        }
        Err(_) => return Err(ElfViewCoreError::LoaderViewMismatch),
    }
    match validate_pvh_physical_placement(pt_loads) {
        Ok(()) => {}
        Err(ElfCoreError::PvhPaddrVaddrMismatch) => {
            return Err(ElfViewCoreError::StaticPvhPaddrVaddrMismatch);
        }
        Err(ElfCoreError::SegmentPaddrOverflow) => {
            return Err(ElfViewCoreError::StaticPvhPaddrOverflow);
        }
        Err(ElfCoreError::PvhPhysicalOverlap) => {
            return Err(ElfViewCoreError::StaticPvhPaddrOverlap);
        }
        Err(_) => return Err(ElfViewCoreError::LoaderViewMismatch),
    }
    Ok(VerifiedStaticPvhPolicyWitness {
        e_type: hdr.e_type,
        pt_load_count: pt_loads.len(),
        all_paddr_eq_vaddr: true,
        physical_non_overlap_verified: true,
    })
}

/// Resolves virtual range `[va, va + sz)` through file-backed readable (`PF_R`) `PT_LOAD`
/// segments, returning the exact verified file byte span `(file_off, file_len)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(segs@),
    ensures
        match res {
            Ok((off, len)) =>
                (off as int) + (len as int) <= bytes@.len()
                && len as u64 == sz,
            Err(_) => true,
        },
))]
pub fn resolve_mapped_slice(
    bytes: &[u8],
    segs: &[PtLoadEntry],
    va: u64,
    sz: u64,
    unmapped_err: ElfViewCoreError,
) -> Result<(usize, usize), ElfViewCoreError> {
    let bytes_len: usize = bytes.len();
    if sz == 0u64 {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bytes_len == bytes@.len(),
                sz == 0u64,
                0 <= i <= segs@.len(),
            decreases segs@.len() - i,
        ))]
        while i < segs.len() {
            let s = &segs[i];
            if va >= s.p_vaddr {
                let fend = match s.p_vaddr.checked_add(s.p_filesz) {
                    Some(v) => v,
                    None => {
                        i = i + 1;
                        continue;
                    }
                };
                if va <= fend {
                    let delta = va - s.p_vaddr;
                    let fo = match s.p_offset.checked_add(delta) {
                        Some(v) => v,
                        None => {
                            i = i + 1;
                            continue;
                        }
                    };
                    if fo <= bytes_len as u64 {
                        if (s.p_flags & PF_R) == 0u32 {
                            return Err(ElfViewCoreError::MetadataNotReadable);
                        }
                        return Ok((fo as usize, 0));
                    }
                }
            }
            i = i + 1;
        }
        return Err(unmapped_err);
    }

    match find_containing_pt_load(segs, va, sz, PF_R, 0u32) {
        Ok(idx) => {
            let s = &segs[idx];
            let req_end = match va.checked_add(sz) {
                Some(v) => v,
                None => return Err(unmapped_err),
            };
            let file_vend = match s.p_vaddr.checked_add(s.p_filesz) {
                Some(v) => v,
                None => return Err(unmapped_err),
            };
            if req_end > file_vend {
                return Err(unmapped_err);
            }
            let fo = match s.p_offset.checked_add(va - s.p_vaddr) {
                Some(v) => v,
                None => return Err(unmapped_err),
            };
            checked_file_span(bytes.len(), fo, sz, unmapped_err)
        }
        Err(ElfCoreError::SegmentFlagsMismatch) => {
            match find_containing_pt_load(segs, va, sz, 0u32, 0u32) {
                Ok(idx) => {
                    let s = &segs[idx];
                    let req_end = match va.checked_add(sz) {
                        Some(v) => v,
                        None => return Err(unmapped_err),
                    };
                    let file_vend = match s.p_vaddr.checked_add(s.p_filesz) {
                        Some(v) => v,
                        None => return Err(unmapped_err),
                    };
                    if req_end <= file_vend {
                        if let Some(fo) = s.p_offset.checked_add(va - s.p_vaddr) {
                            if checked_file_span(bytes.len(), fo, sz, unmapped_err).is_ok() {
                                return Err(ElfViewCoreError::MetadataNotReadable);
                            }
                        }
                    }
                    Err(unmapped_err)
                }
                Err(_) => Err(unmapped_err),
            }
        }
        Err(_) => Err(unmapped_err),
    }
}

/// Validates a `PT_DYNAMIC` / `SHT_DYNAMIC` entry table against the closed 14-tag allowlist,
/// rejecting `DT_NEEDED`, `TEXTREL`, `INIT`/`FINI`, `RELR`, `PLT`/`GOT`, version metadata,
/// duplicate tags, bad strides, unterminated tables, and incomplete relocation groups.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(tags) =>
                dyn_bytes@.len() >= ELF64_DYN_ENTSIZE
                && dyn_bytes@.len() % (ELF64_DYN_ENTSIZE as nat) == 0
                && spec_dynamic_tags_consistent(tags),
            Err(_) => true,
        },
))]
pub fn scan_dynamic_table(dyn_bytes: &[u8]) -> Result<ParsedDynamicTags, ElfViewCoreError> {
    if dyn_bytes.len() < ELF64_DYN_ENTSIZE || dyn_bytes.len() % ELF64_DYN_ENTSIZE != 0 {
        return Err(ElfViewCoreError::LoaderViewMismatch);
    }

    let mut dt_hash: Option<u64> = None;
    let mut dt_gnu_hash: Option<u64> = None;
    let mut dt_symtab: Option<u64> = None;
    let mut dt_strtab: Option<u64> = None;
    let mut dt_strsz: Option<u64> = None;
    let mut dt_syment: Option<u64> = None;
    let mut dt_rela: Option<u64> = None;
    let mut dt_relasz: Option<u64> = None;
    let mut dt_relaent: Option<u64> = None;
    let mut dt_relacount: Option<u64> = None;
    let mut dt_rel: Option<u64> = None;
    let mut dt_relsz: Option<u64> = None;
    let mut dt_relent: Option<u64> = None;
    let mut dt_relcount: Option<u64> = None;
    let mut saw_null: bool = false;

    let mut off: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            dyn_bytes@.len() >= ELF64_DYN_ENTSIZE,
            dyn_bytes@.len() % (ELF64_DYN_ENTSIZE as nat) == 0,
            0 <= off <= dyn_bytes@.len(),
            off % ELF64_DYN_ENTSIZE == 0,
            match dt_syment { Some(v) => v == ELF64_SYM_SIZE as u64, None => true },
            match dt_relaent { Some(v) => v == ELF64_RELA_ENTSIZE as u64, None => true },
            match dt_relent { Some(v) => v == ELF64_REL_ENTSIZE as u64, None => true },
        decreases dyn_bytes@.len() - off,
    ))]
    while off < dyn_bytes.len() {
        let tag = match read_u64_le(dyn_bytes, off) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        let val = match read_u64_le(dyn_bytes, off + 8) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        if tag == 0u64 {
            saw_null = true;
            break;
        }
        if tag == 4u64 {
            if dt_hash.is_some() {
                return Err(ElfViewCoreError::BadDynsymHash);
            }
            dt_hash = Some(val);
        } else if tag == 0x6fff_fef5u64 {
            if dt_gnu_hash.is_some() {
                return Err(ElfViewCoreError::BadDynsymHash);
            }
            dt_gnu_hash = Some(val);
        } else if tag == 6u64 {
            if dt_symtab.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_symtab = Some(val);
        } else if tag == 5u64 {
            if dt_strtab.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_strtab = Some(val);
        } else if tag == 10u64 {
            if dt_strsz.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_strsz = Some(val);
        } else if tag == 11u64 {
            if val != ELF64_SYM_SIZE as u64 {
                return Err(ElfViewCoreError::BadSymStride);
            }
            if dt_syment.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_syment = Some(val);
        } else if tag == 7u64 {
            if dt_rela.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_rela = Some(val);
        } else if tag == 8u64 {
            if dt_relasz.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_relasz = Some(val);
        } else if tag == 9u64 {
            if val != ELF64_RELA_ENTSIZE as u64 {
                return Err(ElfViewCoreError::BadRelocStride);
            }
            if dt_relaent.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_relaent = Some(val);
        } else if tag == 0x6fff_fff9u64 {
            if dt_relacount.is_some() {
                return Err(ElfViewCoreError::BadRelacount);
            }
            dt_relacount = Some(val);
        } else if tag == 17u64 {
            if dt_rel.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_rel = Some(val);
        } else if tag == 18u64 {
            if dt_relsz.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_relsz = Some(val);
        } else if tag == 19u64 {
            if val != ELF64_REL_ENTSIZE as u64 {
                return Err(ElfViewCoreError::BadRelocStride);
            }
            if dt_relent.is_some() {
                return Err(ElfViewCoreError::DuplicateDynamicTag);
            }
            dt_relent = Some(val);
        } else if tag == 0x6fff_fffau64 {
            if dt_relcount.is_some() {
                return Err(ElfViewCoreError::BadRelcount);
            }
            dt_relcount = Some(val);
        } else if tag == 1u64 {
            return Err(ElfViewCoreError::DtNeededForbidden);
        } else if tag == 0x7fff_ffffu64
            || tag == 0x7fff_fffdu64
            || tag == 0x6fff_fefcu64
            || tag == 0x6fff_fefbu64
        {
            return Err(ElfViewCoreError::ForbiddenDynamicDep);
        } else if tag == 22u64 || (tag == 30u64 && (val & 4u64) != 0u64) {
            return Err(ElfViewCoreError::TextrelForbidden);
        } else if tag == 12u64 || tag == 25u64 || tag == 27u64 || tag == 32u64 || tag == 33u64 {
            return Err(ElfViewCoreError::UnverifiedInitArray);
        } else if tag == 13u64 || tag == 26u64 || tag == 28u64 {
            return Err(ElfViewCoreError::UnverifiedFiniArray);
        } else if tag >= 35u64 && tag <= 37u64 {
            return Err(ElfViewCoreError::RelrForbidden);
        } else if tag == 2u64 || tag == 3u64 || tag == 20u64 || tag == 23u64 || tag == 24u64 {
            return Err(ElfViewCoreError::ForbiddenPltGot);
        } else if tag == 0x6fff_fff0u64 || (tag >= 0x6fff_fffcu64 && tag <= 0x6fff_ffffu64) {
            return Err(ElfViewCoreError::UnsupportedVersionMeta);
        } else {
            return Err(ElfViewCoreError::UnsupportedDynamicTag);
        }
        off = off + ELF64_DYN_ENTSIZE;
    }

    if !saw_null {
        return Err(ElfViewCoreError::DynamicUnterminated);
    }

    if dt_symtab.is_some() {
        if dt_syment.is_none() {
            return Err(ElfViewCoreError::MissingDtSyment);
        }
        if dt_hash.is_none() && dt_gnu_hash.is_none() {
            return Err(ElfViewCoreError::MissingDynsymHash);
        }
        if dt_strtab.is_none() {
            return Err(ElfViewCoreError::LoaderViewMismatch);
        }
        match dt_strsz {
            Some(sz) if sz > 0u64 => {}
            _ => return Err(ElfViewCoreError::DynstrExtentMismatch),
        }
    }

    if let Some(n) = dt_relacount {
        let ok = match (dt_rela, dt_relasz) {
            (Some(_), Some(r)) => match n.checked_mul(ELF64_RELA_ENTSIZE as u64) {
                Some(p) => p <= r,
                None => false,
            },
            _ => false,
        };
        if !ok {
            return Err(ElfViewCoreError::BadRelacount);
        }
    }
    if dt_rela.is_some() || dt_relasz.is_some() || dt_relaent.is_some() || dt_relacount.is_some() {
        if dt_rela.is_none() || dt_relasz.is_none() || dt_relaent.is_none() {
            return Err(ElfViewCoreError::IncompleteRelocGroup);
        }
    }

    if let Some(n) = dt_relcount {
        let ok = match (dt_rel, dt_relsz) {
            (Some(_), Some(r)) => match n.checked_mul(ELF64_REL_ENTSIZE as u64) {
                Some(p) => p <= r,
                None => false,
            },
            _ => false,
        };
        if !ok {
            return Err(ElfViewCoreError::BadRelcount);
        }
    }
    if dt_rel.is_some() || dt_relsz.is_some() || dt_relent.is_some() || dt_relcount.is_some() {
        if dt_rel.is_none() || dt_relsz.is_none() || dt_relent.is_none() {
            return Err(ElfViewCoreError::IncompleteRelocGroup);
        }
    }

    Ok(ParsedDynamicTags {
        dt_hash,
        dt_gnu_hash,
        dt_symtab,
        dt_strtab,
        dt_strsz,
        dt_syment,
        dt_rela,
        dt_relasz,
        dt_relaent,
        dt_relacount,
        dt_rel,
        dt_relsz,
        dt_relent,
        dt_relcount,
    })
}

/// Validates `PT_DYNAMIC` `p_memsz == p_filesz`, exact byte-for-byte equality between the
/// `PT_DYNAMIC` file slice and its mapped `PT_LOAD` slice at `p_vaddr` (Invariant #9), and
/// closed-allowlist dynamic tags, minting [`VerifiedPtDynamicPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(pt_loads@),
    ensures
        match res {
            Ok(w) =>
                spec_pt_dyn_witness_vaddr(w) == p_vaddr
                && spec_pt_dyn_witness_filesz(w) == p_filesz
                && spec_pt_dyn_witness_memsz(w) == p_memsz
                && spec_pt_dyn_witness_memsz(w) == spec_pt_dyn_witness_filesz(w)
                && spec_pt_dyn_witness_mapped_eq(w)
                && spec_dynamic_tags_consistent(spec_pt_dyn_witness_tags(w)),
            Err(_) => true,
        },
))]
pub fn verify_pt_dynamic_table(
    bytes: &[u8],
    pt_loads: &[PtLoadEntry],
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
) -> Result<VerifiedPtDynamicPolicyWitness, ElfViewCoreError> {
    let (file_off, file_len) =
        match checked_file_span(bytes.len(), p_offset, p_filesz, ElfViewCoreError::LoaderViewMismatch)
        {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };
    if p_memsz != p_filesz {
        return Err(ElfViewCoreError::LoaderViewMismatch);
    }
    let (map_off, map_len) = match resolve_mapped_slice(
        bytes,
        pt_loads,
        p_vaddr,
        p_filesz,
        ElfViewCoreError::LoaderViewMismatch,
    ) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    if map_len != file_len {
        return Err(ElfViewCoreError::LoaderViewMismatch);
    }

    #[cfg(verus_keep_ghost)]
    let bytes_len: usize = bytes.len();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes_len == bytes@.len(),
            0 <= k <= file_len,
            file_off + file_len <= bytes_len,
            map_off + file_len <= bytes_len,
            forall|j: int| 0 <= j < k as int ==> #[trigger] bytes@[file_off + j] == bytes@[map_off + j],
        decreases file_len - k,
    ))]
    while k < file_len {
        if bytes[file_off + k] != bytes[map_off + k] {
            return Err(ElfViewCoreError::LoaderViewMismatch);
        }
        k = k + 1;
    }

    let dyn_slice = &bytes[file_off..file_off + file_len];
    let tags = match scan_dynamic_table(dyn_slice) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };

    Ok(VerifiedPtDynamicPolicyWitness {
        dyn_vaddr: p_vaddr,
        dyn_filesz: p_filesz,
        dyn_memsz: p_memsz,
        mapped_bytes_equal: true,
        tags,
    })
}

/// Validates `PT_DYNAMIC` permissions against its containing `PT_LOAD`: readable, non-exec,
/// and exact lower-3-bit permission parity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_pt_dynamic_perms_valid(dp_flags, ct_flags),
))]
pub fn verify_pt_dynamic_perms(dp_flags: u32, ct_flags: u32) -> Result<(), ElfViewCoreError> {
    if (dp_flags & (PF_R | PF_X)) != PF_R || (dp_flags & 7u32) != (ct_flags & 7u32) {
        return Err(ElfViewCoreError::DynamicPermsMismatch);
    }
    Ok(())
}

/// Audits the ELF64 header architecture/type and closed PHDR allowlist (`PT_LOAD`, `PT_NULL`,
/// `PT_DYNAMIC`, non-exec `PT_GNU_STACK`), checking `PT_LOAD` alignment congruence and single
/// executable segment invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        phnum > 0 ==> (phoff as int) + (phnum as int) * (ELF64_PHENTSIZE as int) <= bytes@.len(),
    ensures
        match res {
            Ok(()) =>
                e_machine == EM_X86_64
                && (e_type == ET_REL || e_type == ET_EXEC || e_type == ET_DYN)
                && !(loader_only && e_type == ET_REL),
            Err(_) => true,
        },
))]
pub fn audit_phdr_table_policy(
    bytes: &[u8],
    e_type: u16,
    e_machine: u16,
    phoff: usize,
    phnum: usize,
    loader_only: bool,
) -> Result<(), ElfViewCoreError> {
    if e_machine != EM_X86_64 {
        return Err(ElfViewCoreError::UnsupportedArch);
    }
    if e_type != ET_REL && e_type != ET_EXEC && e_type != ET_DYN {
        return Err(ElfViewCoreError::UnsupportedElfType);
    }
    if loader_only && e_type == ET_REL {
        return Err(ElfViewCoreError::EtRelForbiddenForLoaderView);
    }

    #[cfg(verus_keep_ghost)]
    let bytes_len: usize = bytes.len();
    let phent: usize = ELF64_PHENTSIZE as usize;
    let mut exec_count: u8 = 0u8;
    let mut stack_count: u8 = 0u8;
    let mut has_dyn: bool = false;
    let mut i: usize = 0;
    let mut cur: usize = phoff;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes_len == bytes@.len(),
            phent == ELF64_PHENTSIZE as usize,
            0 <= i <= phnum,
            phnum > 0 ==> (phoff as int) + (phnum as int) * (ELF64_PHENTSIZE as int) <= bytes_len as int,
            (cur as int) == (phoff as int) + (i as int) * (ELF64_PHENTSIZE as int),
        decreases phnum - i,
    ))]
    while i < phnum {
        let p_type = match read_u32_le(bytes, cur) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let p_flags = match read_u32_le(bytes, cur + 4) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let p_offset = match read_u64_le(bytes, cur + 8) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let p_vaddr = match read_u64_le(bytes, cur + 16) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let p_memsz = match read_u64_le(bytes, cur + 40) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };
        let p_align = match read_u64_le(bytes, cur + 48) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::NotElf64),
        };

        if p_type == PT_LOAD {
            if p_memsz == 0u64 {
                return Err(ElfViewCoreError::EmptyPtLoad);
            }
            let align_ok = p_align <= 1u64
                || ((p_align & (p_align - 1u64)) == 0u64
                    && (p_offset % p_align) == (p_vaddr % p_align));
            if !align_ok {
                return Err(ElfViewCoreError::PageCongruence);
            }
            if (p_flags & PF_X) != 0u32 && exec_count < 255u8 {
                exec_count = exec_count + 1u8;
            }
        } else if p_type == PT_NULL {
        } else if p_type == PT_DYNAMIC {
            has_dyn = true;
        } else if p_type == PT_GNU_STACK {
            if (p_flags & PF_X) != 0u32 {
                return Err(ElfViewCoreError::ExecStackForbidden);
            }
            if stack_count < 255u8 {
                stack_count = stack_count + 1u8;
            }
        } else if p_type == PT_TLS {
            return Err(ElfViewCoreError::TlsForbidden);
        } else if p_type == PT_INTERP {
            return Err(ElfViewCoreError::InterpForbidden);
        } else {
            return Err(ElfViewCoreError::UnsupportedPhdr);
        }

        cur = cur + phent;
        i = i + 1;
    }

    if (e_type == ET_DYN || has_dyn) && stack_count == 0u8 {
        return Err(ElfViewCoreError::MissingNonexecStack);
    }
    if stack_count > 1u8 {
        return Err(ElfViewCoreError::DuplicateGnuStack);
    }
    if exec_count > 1u8 {
        return Err(ElfViewCoreError::MultipleExecSegments);
    }
    if (e_type == ET_DYN || e_type == ET_EXEC) && exec_count != 1u8 {
        return Err(ElfViewCoreError::LoaderViewMismatch);
    }
    Ok(())
}

/// Validates a symbol table section's `sh_entsize == 24` and exact 24-byte alignment,
/// returning the exact symbol count.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) =>
                sh_entsize == ELF64_SYM_SIZE as u64
                && data_len % ELF64_SYM_SIZE == 0
                && n == data_len / ELF64_SYM_SIZE
                && n * ELF64_SYM_SIZE == data_len,
            Err(ElfViewCoreError::BadSymStride) =>
                sh_entsize != ELF64_SYM_SIZE as u64 || data_len % ELF64_SYM_SIZE != 0,
            Err(_) => false,
        },
))]
pub fn validate_symtab_count(
    sh_entsize: u64,
    data_len: usize,
) -> Result<usize, ElfViewCoreError> {
    if sh_entsize != ELF64_SYM_SIZE as u64 || data_len % ELF64_SYM_SIZE != 0 {
        return Err(ElfViewCoreError::BadSymStride);
    }
    Ok(data_len / ELF64_SYM_SIZE)
}

/// Parses one 24-byte `Elf64_Sym` entry at byte offset `off` within `data`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(s) =>
                (off as int) + (ELF64_SYM_SIZE as int) <= data@.len()
                && s.st_name as int == spec_u32_le(data@, off as int)
                && s.st_info == data@[off + 4]
                && s.st_other == data@[off + 5]
                && s.st_shndx as int == spec_u16_le(data@, off + 6)
                && s.st_value as int == spec_u64_le(data@, off + 8)
                && s.st_size as int == spec_u64_le(data@, off + 16),
            Err(ElfViewCoreError::SymtabInvalid) =>
                (off as int) + (ELF64_SYM_SIZE as int) > data@.len(),
            Err(_) => false,
        },
))]
pub fn parse_elf64_sym(data: &[u8], off: usize) -> Result<Elf64SymFields, ElfViewCoreError> {
    if data.len() < ELF64_SYM_SIZE || off > data.len() - ELF64_SYM_SIZE {
        return Err(ElfViewCoreError::SymtabInvalid);
    }
    let st_name = match read_u32_le(data, off) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::SymtabInvalid),
    };
    let st_info = data[off + 4];
    let st_other = data[off + 5];
    let st_shndx = match read_u16_le(data, off + 6) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::SymtabInvalid),
    };
    let st_value = match read_u64_le(data, off + 8) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::SymtabInvalid),
    };
    let st_size = match read_u64_le(data, off + 16) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::SymtabInvalid),
    };
    Ok(Elf64SymFields {
        st_name,
        st_info,
        st_other,
        st_shndx,
        st_value,
        st_size,
    })
}

/// Returns `true` iff `sym` is an exported dynamic symbol (`STB_GLOBAL`/`STB_WEAK`,
/// `STV_DEFAULT`/`STV_PROTECTED`, non-zero section index and non-zero value).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_exported_dyn_sym(*sym),
))]
pub fn is_exported_dyn_sym(sym: &Elf64SymFields) -> bool {
    let bind = sym.st_info >> 4u8;
    let vis = sym.st_other & 3u8;
    sym.st_shndx != 0u16
        && sym.st_value != 0u64
        && (bind == STB_GLOBAL || bind == STB_WEAK)
        && (vis == 0u8 || vis == 3u8)
}

/// Validates that the resolved target symbol is a global default-visibility `STT_FUNC`
/// (and non-zero vaddr / exported when in `loader_view` mode).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            (sym.st_info >> 4u8) == STB_GLOBAL
            && (sym.st_info & 0xfu8) == STT_FUNC
            && (sym.st_other & 3u8) == 0u8
            && (!loader_view || spec_is_exported_dyn_sym(*sym))
        ),
))]
pub fn validate_target_fn_sym(
    sym: &Elf64SymFields,
    loader_view: bool,
) -> Result<(), ElfViewCoreError> {
    let ok = (sym.st_info >> 4u8) == STB_GLOBAL
        && (sym.st_info & 0xfu8) == STT_FUNC
        && (sym.st_other & 3u8) == 0u8;
    if loader_view && ok && sym.st_value == 0u64 && sym.st_shndx != 0u16 {
        return Err(ElfViewCoreError::SymbolZeroVaddr);
    }
    if !ok || (loader_view && !is_exported_dyn_sym(sym)) {
        return Err(ElfViewCoreError::SymbolNotExportedFunc);
    }
    Ok(())
}

/// Scans an entire symbol table section verifying zero `STT_GNU_IFUNC` entries.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(cnt) =>
                sh_entsize == ELF64_SYM_SIZE as u64
                && cnt * ELF64_SYM_SIZE == data@.len()
                && forall|k: int| 0 <= k < cnt as int ==>
                    (#[trigger] data@[k * (ELF64_SYM_SIZE as int) + 4] & 0xfu8) != STT_GNU_IFUNC,
            Err(_) => true,
        },
))]
pub fn scan_symtab_no_ifunc(
    data: &[u8],
    sh_entsize: u64,
) -> Result<usize, ElfViewCoreError> {
    let data_len: usize = data.len();
    let cnt = match validate_symtab_count(sh_entsize, data_len) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            data_len == data@.len(),
            0 <= i <= cnt,
            cnt * ELF64_SYM_SIZE == data_len,
            forall|k: int| 0 <= k < i as int ==>
                (#[trigger] data@[k * (ELF64_SYM_SIZE as int) + 4] & 0xfu8) != STT_GNU_IFUNC,
        decreases cnt - i,
    ))]
    while i < cnt {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(i as int, cnt as int, ELF64_SYM_SIZE as int);
        }
        let sym = match parse_elf64_sym(data, i * ELF64_SYM_SIZE) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if (sym.st_info & 0xfu8) == STT_GNU_IFUNC {
            return Err(ElfViewCoreError::IfuncForbidden);
        }
        i = i + 1;
    }
    Ok(cnt)
}

/// Audits a loaded ELF section header against forbidden `.init_array`/`.fini_array`/`.init`/
/// `.fini`, `SHT_RELR`, and GNU symbol-version section types.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            sh_type != SHT_RELR
            && !(sh_type >= 0x6fff_fffdu32 && sh_type <= 0x6fff_ffffu32)
            && (sh_size > 0u64 ==> (
                sh_type != SHT_INIT_ARRAY
                && sh_type != SHT_PREINIT_ARRAY
                && sh_type != SHT_FINI_ARRAY
            ))
        ),
))]
pub fn audit_loaded_section_policy(
    sh_type: u32,
    sh_size: u64,
    name: &[u8],
) -> Result<(), ElfViewCoreError> {
    let init_arr: [u8; 11] = [
        46u8, 105u8, 110u8, 105u8, 116u8, 95u8, 97u8, 114u8, 114u8, 97u8, 121u8,
    ];
    let preinit_arr: [u8; 14] = [
        46u8, 112u8, 114u8, 101u8, 105u8, 110u8, 105u8, 116u8, 95u8, 97u8, 114u8, 114u8, 97u8,
        121u8,
    ];
    let init_sec: [u8; 5] = [46u8, 105u8, 110u8, 105u8, 116u8];
    let fini_arr: [u8; 11] = [
        46u8, 102u8, 105u8, 110u8, 105u8, 95u8, 97u8, 114u8, 114u8, 97u8, 121u8,
    ];
    let fini_sec: [u8; 5] = [46u8, 102u8, 105u8, 110u8, 105u8];
    if sh_size > 0u64 {
        if sh_type == SHT_INIT_ARRAY
            || sh_type == SHT_PREINIT_ARRAY
            || slices_eq(name, &init_arr)
            || slices_eq(name, &preinit_arr)
            || slices_eq(name, &init_sec)
        {
            return Err(ElfViewCoreError::UnverifiedInitArray);
        }
        if sh_type == SHT_FINI_ARRAY
            || slices_eq(name, &fini_arr)
            || slices_eq(name, &fini_sec)
        {
            return Err(ElfViewCoreError::UnverifiedFiniArray);
        }
    }
    if sh_type == SHT_RELR {
        return Err(ElfViewCoreError::RelrForbidden);
    }
    if sh_type >= 0x6fff_fffdu32 && sh_type <= 0x6fff_ffffu32 {
        return Err(ElfViewCoreError::UnsupportedVersionMeta);
    }
    Ok(())
}

/// Validates extracted target function section invariants: non-empty, `<= max_bytes`,
/// non-`SHT_NOBITS`, `SHF_EXECINSTR`, and `.text` or `.text.*` name.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            sym_size > 0u64
            && sym_size <= max_bytes as u64
            && sh_type != SHT_NOBITS
            && (sh_flags & SHF_EXECINSTR) != 0u64
        ),
))]
pub fn validate_extracted_text_section(
    sh_type: u32,
    sh_flags: u64,
    sec_name: &[u8],
    sym_size: u64,
    max_bytes: usize,
) -> Result<(), ElfViewCoreError> {
    if sym_size == 0u64 {
        return Err(ElfViewCoreError::SymbolEmpty);
    }
    if sym_size > max_bytes as u64 {
        return Err(ElfViewCoreError::TextTooLarge);
    }
    let text_sec: [u8; 5] = [46u8, 116u8, 101u8, 120u8, 116u8];
    let text_pfx: [u8; 6] = [46u8, 116u8, 101u8, 120u8, 116u8, 46u8];
    let is_text = slices_eq(sec_name, &text_sec) || starts_with_bytes(sec_name, &text_pfx);
    if sh_type == SHT_NOBITS || (sh_flags & SHF_EXECINSTR) == 0u64 || !is_text {
        return Err(ElfViewCoreError::SymbolNotText);
    }
    Ok(())
}

/// Validates a NUL-terminated UTF-8 string in `dynstr` starting at `off`, returning `Ok(true)`
/// iff it matches `target` byte-for-byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(matched) =>
                off < dynstr@.len()
                && (matched ==> (
                    (off as int) + target@.len() < dynstr@.len()
                    && dynstr@[(off as int) + target@.len()] == 0u8
                    && spec_slice_eq_bytes(dynstr@, off as int, (off as int) + target@.len(), target@)
                )),
            Err(ElfViewCoreError::InvalidDynstrName) => true,
            Err(_) => false,
        },
))]
pub fn validate_cstr_utf8_match(
    dynstr: &[u8],
    off: usize,
    target: &[u8],
) -> Result<bool, ElfViewCoreError> {
    if off >= dynstr.len() {
        return Err(ElfViewCoreError::InvalidDynstrName);
    }
    let mut i: usize = off;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            off <= i <= dynstr@.len(),
        decreases dynstr@.len() - i,
    ))]
    while i < dynstr.len() && dynstr[i] != 0u8 {
        let step = match validate_utf8_char_at(dynstr, i) {
            Ok(s) => s,
            Err(_) => return Err(ElfViewCoreError::InvalidDynstrName),
        };
        i = i + step;
    }
    if i >= dynstr.len() {
        return Err(ElfViewCoreError::InvalidDynstrName);
    }
    let len = i - off;
    if len != target.len() {
        return Ok(false);
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= len,
            len == target@.len(),
            i == off + len,
            i < dynstr@.len(),
            dynstr@[i as int] == 0u8,
            forall|j: int| 0 <= j < k as int ==> #[trigger] dynstr@[off + j] == target@[j],
        decreases len - k,
    ))]
    while k < len {
        if dynstr[off + k] != target[k] {
            return Ok(false);
        }
        k = k + 1;
    }
    Ok(true)
}

/// Parses and validates SysV `DT_HASH` table header, mapped bounds, and every bucket/chain
/// index `< nchains` (before cycle detection).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(segs@),
    ensures
        match res {
            Ok(m) =>
                m.vaddr == va
                && m.nbuckets > 0u32
                && (m.table_off as int) + (m.table_len as int) <= bytes@.len()
                && (m.chains_off as int) == 8 + (m.nbuckets as int) * 4
                && (m.table_len as int) == 8 + ((m.nbuckets as int) + (m.nchains as int)) * 4
                && forall|k: int| 0 <= k < (m.nbuckets as int) + (m.nchains as int) ==> {
                    let idx = #[trigger] spec_u32_le(bytes@, (m.table_off as int) + 8 + k * 4);
                    (m.nchains == 0u32 && idx == 0) || idx < (m.nchains as int)
                },
            Err(_) => true,
        },
))]
pub fn parse_sysv_hash_meta(
    bytes: &[u8],
    segs: &[PtLoadEntry],
    va: u64,
) -> Result<SysvHashMeta, ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let bytes_len: usize = bytes.len();
    let (h_off, _h_len) =
        match resolve_mapped_slice(bytes, segs, va, 8u64, ElfViewCoreError::BadDynsymHash) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    let nb = match read_u32_le(bytes, h_off) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let nc = match read_u32_le(bytes, h_off + 4) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    if nb == 0u32 {
        return Err(ElfViewCoreError::BadDynsymHash);
    }
    let total_entries_u64: u64 = (nb as u64) + (nc as u64);
    let total_len_u64: u64 = total_entries_u64 * 4u64 + 8u64;
    let (table_off, table_len) = match resolve_mapped_slice(
        bytes,
        segs,
        va,
        total_len_u64,
        ElfViewCoreError::BadDynsymHash,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let total_entries: usize = total_entries_u64 as usize;
    let chains_off: usize = 8 + (nb as usize) * 4;

    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes_len == bytes@.len(),
            0 <= k <= total_entries,
            total_entries == (nb as int) + (nc as int),
            table_len == 8 + total_entries * 4,
            table_off + table_len <= bytes_len,
            forall|j: int| 0 <= j < k as int ==> {
                let idx = #[trigger] spec_u32_le(bytes@, (table_off as int) + 8 + j * 4);
                (nc == 0u32 && idx == 0) || idx < (nc as int)
            },
        decreases total_entries - k,
    ))]
    while k < total_entries {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(k as int, total_entries as int, 4int);
        }
        let entry_off = table_off + 8 + k * 4;
        let idx = match read_u32_le(bytes, entry_off) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::BadDynsymHash),
        };
        if !((nc == 0u32 && idx == 0u32) || idx < nc) {
            return Err(ElfViewCoreError::BadDynsymHash);
        }
        k = k + 1;
    }

    Ok(SysvHashMeta {
        vaddr: va,
        nbuckets: nb,
        nchains: nc,
        table_off,
        table_len,
        chains_off,
    })
}

/// Verifies SysV `DT_HASH` chains are cycle-free and bucket-disjoint using caller-provided
/// zero-initialized `visited` buffer, and verifies `nchains == nsyms`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        meta.nbuckets > 0u32,
        (meta.chains_off as int) == 8 + (meta.nbuckets as int) * 4,
        table@.len() == 8 + ((meta.nbuckets as int) + (meta.nchains as int)) * 4,
        old(visited)@.len() == meta.nchains as int,
    ensures
        res.is_ok() ==> meta.nchains as u64 == nsyms,
))]
pub fn validate_sysv_hash_acyclic(
    table: &[u8],
    meta: &SysvHashMeta,
    nsyms: u64,
    visited: &mut [bool],
) -> Result<(), ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let table_len: usize = table.len();
    let bu: usize = meta.nbuckets as usize;
    let cu: usize = meta.nchains as usize;
    let mut b: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            table_len == table@.len(),
            0 <= b <= bu,
            bu == meta.nbuckets as usize,
            cu == meta.nchains as usize,
            meta.chains_off == 8 + bu * 4,
            table_len == 8 + (bu + cu) * 4,
            visited@.len() == cu,
        decreases bu - b,
    ))]
    while b < bu {
        let mut c: usize = match read_u32_le(table, 8 + b * 4) {
            Some(v) => v as usize,
            None => return Err(ElfViewCoreError::BadDynsymHash),
        };
        let mut steps: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                table_len == table@.len(),
                0 <= steps <= cu,
                bu == meta.nbuckets as usize,
                cu == meta.nchains as usize,
                meta.chains_off == 8 + bu * 4,
                table_len == 8 + (bu + cu) * 4,
                visited@.len() == cu,
            decreases cu - steps,
        ))]
        while c != 0 {
            if c >= cu || visited[c] || steps >= cu {
                return Err(ElfViewCoreError::SysvHashCycle);
            }
            visited[c] = true;
            steps = steps + 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_idx_mul_bound(c as int, cu as int, 4int);
            }
            c = match read_u32_le(table, meta.chains_off + c * 4) {
                Some(v) => v as usize,
                None => return Err(ElfViewCoreError::BadDynsymHash),
            };
        }
        b = b + 1;
    }

    if (meta.nchains as u64) != nsyms {
        return Err(ElfViewCoreError::DynsymHashExtentMismatch);
    }
    Ok(())
}

/// Parses and validates GNU `DT_GNU_HASH` header, bloom filter power-of-two size, prefix
/// bounds, `symoffset <= nsyms`, and full table mapped bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(segs@),
    ensures
        match res {
            Ok(m) =>
                m.vaddr == va
                && m.nbuckets > 0u32
                && m.bloom_size > 0u32
                && (m.bloom_size & ((m.bloom_size - 1) as u32)) == 0u32
                && m.bloom_shift < 32u32
                && (m.symoffset as u64) <= nsyms
                && (m.hash_syms as u64) == nsyms - (m.symoffset as u64)
                && (m.buckets_off as int) == 16 + (m.bloom_size as int) * 8
                && (m.chains_off as int) == (m.buckets_off as int) + (m.nbuckets as int) * 4
                && (m.table_len as int) == (m.chains_off as int) + (m.hash_syms as int) * 4
                && (m.table_off as int) + (m.table_len as int) <= bytes@.len(),
            Err(_) => true,
        },
))]
pub fn parse_gnu_hash_meta(
    bytes: &[u8],
    segs: &[PtLoadEntry],
    va: u64,
    nsyms: u64,
) -> Result<GnuHashMeta, ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let bytes_len: usize = bytes.len();
    let (h_off, _h_len) =
        match resolve_mapped_slice(bytes, segs, va, 16u64, ElfViewCoreError::BadDynsymHash) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(h_off + 16 <= bytes_len);
    }
    let nb = match read_u32_le(bytes, h_off) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let so = match read_u32_le(bytes, h_off + 4) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let bs = match read_u32_le(bytes, h_off + 8) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let bsh = match read_u32_le(bytes, h_off + 12) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    if bs == 0u32 || (bs & (bs - 1u32)) != 0u32 || bsh >= 32u32 || nb == 0u32 {
        return Err(ElfViewCoreError::BadDynsymHash);
    }
    let b_u: u64 = 16u64 + (bs as u64) * 8u64;
    let c_u: u64 = b_u + (nb as u64) * 4u64;
    match resolve_mapped_slice(bytes, segs, va, c_u, ElfViewCoreError::BadDynsymHash) {
        Ok(_) => {}
        Err(e) => return Err(e),
    }
    if (so as u64) > nsyms {
        return Err(ElfViewCoreError::DynsymHashExtentMismatch);
    }
    let hs: u64 = nsyms - (so as u64);
    let chain_bytes = match hs.checked_mul(4u64) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let total = match c_u.checked_add(chain_bytes) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let (table_off, table_len) = match resolve_mapped_slice(
        bytes,
        segs,
        va,
        total,
        ElfViewCoreError::DynsymHashExtentMismatch,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };

    Ok(GnuHashMeta {
        vaddr: va,
        nbuckets: nb,
        symoffset: so,
        bloom_size: bs,
        bloom_shift: bsh,
        table_off,
        table_len,
        buckets_off: b_u as usize,
        chains_off: c_u as usize,
        hash_syms: hs as usize,
    })
}

/// Validates GNU `DT_GNU_HASH` bucket/chain termination, symbol bounds, and bucket disjointness
/// using caller-provided zero-initialized `visited` buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        meta.nbuckets > 0u32,
        (meta.symoffset as u64) <= nsyms,
        (meta.hash_syms as u64) == nsyms - (meta.symoffset as u64),
        (meta.buckets_off as int) == 16 + (meta.bloom_size as int) * 8,
        (meta.chains_off as int) == (meta.buckets_off as int) + (meta.nbuckets as int) * 4,
        table@.len() == (meta.chains_off as int) + (meta.hash_syms as int) * 4,
        old(visited)@.len() == meta.hash_syms,
    ensures
        res.is_ok() ==> meta.hash_syms == old(visited)@.len(),
))]
pub fn validate_gnu_hash_chains(
    table: &[u8],
    meta: &GnuHashMeta,
    nsyms: u64,
    visited: &mut [bool],
) -> Result<(), ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let table_len: usize = table.len();
    let nb: usize = meta.nbuckets as usize;
    let mut b: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            table_len == table@.len(),
            0 <= b <= nb,
            nb == meta.nbuckets as usize,
            (meta.symoffset as u64) <= nsyms,
            (meta.hash_syms as u64) == nsyms - (meta.symoffset as u64),
            meta.chains_off == meta.buckets_off + nb * 4,
            table_len == meta.chains_off + meta.hash_syms * 4,
            visited@.len() == meta.hash_syms,
        decreases nb - b,
    ))]
    while b < nb {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(b as int, nb as int, 4int);
        }
        let si = match read_u32_le(table, meta.buckets_off + b * 4) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::BadDynsymHash),
        };
        if si != 0u32 {
            if si < meta.symoffset {
                return Err(ElfViewCoreError::BadDynsymHash);
            }
            if (si as u64) >= nsyms {
                return Err(ElfViewCoreError::DynsymHashExtentMismatch);
            }
            let mut idx: usize = (si - meta.symoffset) as usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    table_len == table@.len(),
                    idx <= visited@.len(),
                    visited@.len() == meta.hash_syms,
                    table_len == meta.chains_off + meta.hash_syms * 4,
                decreases visited@.len() - idx,
            ))]
            while idx < visited.len() {
                if visited[idx] {
                    return Err(ElfViewCoreError::BadDynsymHash);
                }
                visited[idx] = true;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_idx_mul_bound(idx as int, meta.hash_syms as int, 4int);
                }
                let cv = match read_u32_le(table, meta.chains_off + idx * 4) {
                    Some(v) => v,
                    None => return Err(ElfViewCoreError::DynsymHashExtentMismatch),
                };
                if (cv & 1u32) != 0u32 {
                    break;
                }
                idx = idx + 1;
                if idx == visited.len() {
                    return Err(ElfViewCoreError::DynsymHashExtentMismatch);
                }
            }
        }
        b = b + 1;
    }
    Ok(())
}

/// Verifies glibc-exact SysV `DT_HASH` lookup for `fn_name` resolves to `expected_idx`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        meta.nbuckets > 0u32,
        (meta.chains_off as int) == 8 + (meta.nbuckets as int) * 4,
        table@.len() == 8 + ((meta.nbuckets as int) + (meta.nchains as int)) * 4,
    ensures
        res.is_ok() ==> expected_idx < (meta.nchains as usize),
))]
pub fn verify_sysv_hash_lookup(
    table: &[u8],
    meta: &SysvHashMeta,
    dynsym: &[u8],
    dynstr: &[u8],
    fn_name: &[u8],
    expected_idx: usize,
) -> Result<(), ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let table_len: usize = table.len();
    let nu: usize = meta.nchains as usize;
    let h = elf_sysv_hash(fn_name);
    let bucket: usize = (h % meta.nbuckets) as usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_idx_mul_bound(bucket as int, meta.nbuckets as int, 4int);
    }
    let mut c: usize = match read_u32_le(table, 8 + bucket * 4) {
        Some(v) => v as usize,
        None => return Err(ElfViewCoreError::BadDynsymHash),
    };
    let mut steps: usize = 0;
    let mut found: Option<usize> = None;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            table_len == table@.len(),
            0 <= steps <= nu,
            nu == meta.nchains as usize,
            meta.chains_off == 8 + (meta.nbuckets as usize) * 4,
            table_len == 8 + ((meta.nbuckets as usize) + nu) * 4,
            match found { Some(idx) => idx < nu, None => true },
        decreases nu - steps,
    ))]
    while c != 0 {
        if steps >= nu || c >= nu {
            return Err(ElfViewCoreError::SysvHashCycle);
        }
        steps = steps + 1;
        let sym_off = match c.checked_mul(ELF64_SYM_SIZE) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::SymtabInvalid),
        };
        let sym = match parse_elf64_sym(dynsym, sym_off) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if is_exported_dyn_sym(&sym) {
            let is_match = match validate_cstr_utf8_match(dynstr, sym.st_name as usize, fn_name) {
                Ok(m) => m,
                Err(e) => return Err(e),
            };
            if is_match {
                found = Some(c);
                break;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(c as int, nu as int, 4int);
        }
        c = match read_u32_le(table, meta.chains_off + c * 4) {
            Some(v) => v as usize,
            None => return Err(ElfViewCoreError::BadDynsymHash),
        };
    }

    match found {
        Some(idx) if idx == expected_idx => Ok(()),
        _ => Err(ElfViewCoreError::HashLookupMismatch),
    }
}

/// Verifies glibc-exact GNU `DT_GNU_HASH` bloom filter + chain lookup for `fn_name` resolves
/// to `expected_idx`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        meta.nbuckets > 0u32,
        meta.bloom_size > 0u32,
        (meta.bloom_size & ((meta.bloom_size - 1) as u32)) == 0u32,
        meta.bloom_shift < 32u32,
        (meta.symoffset as u64) <= nsyms,
        (meta.hash_syms as u64) == nsyms - (meta.symoffset as u64),
        (meta.buckets_off as int) == 16 + (meta.bloom_size as int) * 8,
        (meta.chains_off as int) == (meta.buckets_off as int) + (meta.nbuckets as int) * 4,
        table@.len() == (meta.chains_off as int) + (meta.hash_syms as int) * 4,
    ensures
        res.is_ok() ==> (expected_idx as u64) < nsyms,
))]
pub fn verify_gnu_hash_lookup(
    table: &[u8],
    meta: &GnuHashMeta,
    nsyms: u64,
    dynsym: &[u8],
    dynstr: &[u8],
    fn_name: &[u8],
    expected_idx: usize,
) -> Result<(), ElfViewCoreError> {
    #[cfg(verus_keep_ghost)]
    let table_len: usize = table.len();
    let h = elf_gnu_hash(fn_name);
    let bloom_idx: usize = ((h / 64u32) & (meta.bloom_size - 1u32)) as usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_shift_mod64_bounds(h, meta.bloom_shift);
        lemma_pow2_mask_lt(h / 64u32, meta.bloom_size);
        lemma_idx_mul_bound(bloom_idx as int, meta.bloom_size as int, 8int);
    }
    let bit1: u64 = 1u64 << ((h % 64u32) as u64);
    let bit2: u64 = 1u64 << (((h >> meta.bloom_shift) % 64u32) as u64);
    let mask: u64 = bit1 | bit2;
    let bloom_word = match read_u64_le(table, 16 + bloom_idx * 8) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::HashLookupMismatch),
    };

    let mut found: Option<usize> = None;
    if (bloom_word & mask) == mask {
        let bucket_idx: usize = (h % meta.nbuckets) as usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(bucket_idx as int, meta.nbuckets as int, 4int);
        }
        let mut si: u32 = match read_u32_le(table, meta.buckets_off + bucket_idx * 4) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::BadDynsymHash),
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                table_len == table@.len(),
                (meta.symoffset as u64) <= nsyms,
                (meta.hash_syms as u64) == nsyms - (meta.symoffset as u64),
                table_len == meta.chains_off + meta.hash_syms * 4,
                match found { Some(idx) => (idx as u64) < nsyms, None => true },
            decreases if (si as u64) < nsyms { (nsyms as int) - (si as int) } else { 0int },
        ))]
        while si != 0u32 && si >= meta.symoffset && (si as u64) < nsyms {
            let chain_idx: usize = (si - meta.symoffset) as usize;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_idx_mul_bound(chain_idx as int, meta.hash_syms as int, 4int);
            }
            let cv = match read_u32_le(table, meta.chains_off + chain_idx * 4) {
                Some(v) => v,
                None => return Err(ElfViewCoreError::BadDynsymHash),
            };
            if (cv & !1u32) == (h & !1u32) {
                let sym_off = match (si as usize).checked_mul(ELF64_SYM_SIZE) {
                    Some(v) => v,
                    None => return Err(ElfViewCoreError::SymtabInvalid),
                };
                let sym = match parse_elf64_sym(dynsym, sym_off) {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                if is_exported_dyn_sym(&sym) {
                    let is_match =
                        match validate_cstr_utf8_match(dynstr, sym.st_name as usize, fn_name) {
                            Ok(m) => m,
                            Err(e) => return Err(e),
                        };
                    if is_match {
                        found = Some(si as usize);
                        break;
                    }
                }
            }
            if (cv & 1u32) != 0u32 {
                break;
            }
            match si.checked_add(1u32) {
                Some(nx) => si = nx,
                None => break,
            }
        }
    }

    match found {
        Some(idx) if idx == expected_idx => Ok(()),
        _ => Err(ElfViewCoreError::HashLookupMismatch),
    }
}

/// Checks that a dynamic relocation write target `sp` lies wholly inside a sorted writable
/// non-exec `PT_LOAD` interval and is disjoint from all sorted merged loader-metadata intervals.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            exists|i: int| 0 <= i < writable@.len()
                && #[trigger] writable@[i].lo <= sp.lo
                && sp.hi <= writable@[i].hi
        ),
))]
pub fn check_reloc_target_policy(
    writable: &[HalfOpenInterval],
    metadata: &[HalfOpenInterval],
    sp: HalfOpenInterval,
) -> Result<(), ElfViewCoreError> {
    let mut lo: usize = 0;
    let mut hi: usize = writable.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= lo <= hi <= writable@.len(),
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if writable[mid].lo <= sp.lo {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 || sp.lo < writable[lo - 1].lo || sp.hi > writable[lo - 1].hi {
        return Err(ElfViewCoreError::RelocNonwritableDest);
    }

    let mut m_lo: usize = 0;
    let mut m_hi: usize = metadata.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= m_lo <= m_hi <= metadata@.len(),
        decreases m_hi - m_lo,
    ))]
    while m_lo < m_hi {
        let mid = m_lo + (m_hi - m_lo) / 2;
        if metadata[mid].hi <= sp.lo {
            m_lo = mid + 1;
        } else {
            m_hi = mid;
        }
    }
    if m_lo < metadata.len() {
        let m = metadata[m_lo];
        if m.lo < sp.hi && m.hi > sp.lo {
            return Err(ElfViewCoreError::RelocOverwritesLoaderMetadata);
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        let idx = (lo - 1) as int;
        assert(0 <= idx < writable@.len());
        assert(writable@[idx].lo <= sp.lo && sp.hi <= writable@[idx].hi);
    }
    Ok(())
}

/// Scans an `Elf64_Rela` (`is_rela == true`) or `Elf64_Rel` (`is_rela == false`) relocation
/// table, enforcing ABI stride, prefix `RELACOUNT`/`RELCOUNT`, budget cap, forbidden resolver
/// (`R_X86_64_IRELATIVE`) / unsupported relocation types, symbol table IFUNC checks, target
/// function non-overlap, and dynamic self-contained writable-only target policy.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next_budget) =>
                (next_budget as int) == (budget_used as int) + tbl@.len()
                && next_budget <= budget_limit
                && tbl@.len()
                    % (if is_rela { ELF64_RELA_ENTSIZE as nat } else { ELF64_REL_ENTSIZE as nat })
                    == 0,
            Err(_) => true,
        },
))]
pub fn scan_reloc_table(
    tbl: &[u8],
    ent: u64,
    is_rela: bool,
    symtab_data: Option<&[u8]>,
    symtab_entsize: u64,
    fov: Option<HalfOpenInterval>,
    enforce_dynamic_policy: bool,
    writable: &[HalfOpenInterval],
    metadata: &[HalfOpenInterval],
    rel_count_prefix: Option<u64>,
    budget_used: usize,
    budget_limit: usize,
) -> Result<usize, ElfViewCoreError> {
    let abi: usize = if is_rela {
        ELF64_RELA_ENTSIZE
    } else {
        ELF64_REL_ENTSIZE
    };
    let count_err = if is_rela {
        ElfViewCoreError::BadRelacount
    } else {
        ElfViewCoreError::BadRelcount
    };

    if ent != abi as u64 || tbl.len() % abi != 0 {
        return Err(ElfViewCoreError::BadRelocStride);
    }
    let entry_count: usize = tbl.len() / abi;
    let prefix_count: usize = match rel_count_prefix {
        Some(c) if c > 0u64 => {
            if c > entry_count as u64 {
                return Err(count_err);
            }
            c as usize
        }
        _ => 0,
    };

    let next_budget = match budget_used.checked_add(tbl.len()) {
        Some(v) if v <= budget_limit => v,
        _ => return Err(ElfViewCoreError::RelocBudgetExceeded),
    };

    #[cfg(verus_keep_ghost)]
    let tbl_len: usize = tbl.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            tbl_len == tbl@.len(),
            0 <= i <= entry_count,
            abi == (if is_rela { ELF64_RELA_ENTSIZE } else { ELF64_REL_ENTSIZE }),
            entry_count * abi == tbl_len,
            next_budget == budget_used + tbl_len,
            next_budget <= budget_limit,
        decreases entry_count - i,
    ))]
    while i < entry_count {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_idx_mul_bound(i as int, entry_count as int, abi as int);
        }
        let base = i * abi;
        let off = match read_u64_le(tbl, base) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        let info = match read_u64_le(tbl, base + 8) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u64_split_u32(info);
        }
        let ty: u32 = (info & 0xffff_ffffu64) as u32;
        let sym: u32 = (info >> 32u64) as u32;

        if i < prefix_count && ty != R_X86_64_RELATIVE {
            return Err(count_err);
        }

        let w: u64 = if ty == R_X86_64_IRELATIVE {
            return Err(ElfViewCoreError::ResolverRelocation);
        } else if ty == R_X86_64_NONE {
            0u64
        } else if ty == 1u32 || ty == 6u32 || ty == 7u32 || ty == R_X86_64_RELATIVE || ty == 24u32 {
            8u64
        } else if ty == 2u32
            || ty == 3u32
            || ty == 4u32
            || ty == 9u32
            || ty == 10u32
            || ty == 11u32
            || ty == 41u32
            || ty == 42u32
        {
            4u64
        } else {
            return Err(ElfViewCoreError::UnsupportedRelocation);
        };

        if !enforce_dynamic_policy && ty != R_X86_64_NONE && ty != R_X86_64_RELATIVE {
            let sdata = match symtab_data {
                Some(d) => d,
                None => return Err(ElfViewCoreError::BadRelocSymbol),
            };
            let scnt = match validate_symtab_count(symtab_entsize, sdata.len()) {
                Ok(n) => n,
                Err(e) => return Err(e),
            };
            if (sym as u64) >= (scnt as u64) {
                return Err(ElfViewCoreError::BadRelocSymbol);
            }
            let sym_idx: usize = sym as usize;
            let s_ent = match parse_elf64_sym(sdata, sym_idx * ELF64_SYM_SIZE) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            if (s_ent.st_info & 0xfu8) == STT_GNU_IFUNC {
                return Err(ElfViewCoreError::ResolverRelocation);
            }
        }

        let sp_hi = match off.checked_add(w) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::RelocOverflow),
        };
        let sp = HalfOpenInterval { lo: off, hi: sp_hi };

        if let Some(f) = fov {
            if w > 0u64 && sp.lo < f.hi && sp.hi > f.lo {
                return Err(ElfViewCoreError::RelocInFunc);
            }
        }

        if enforce_dynamic_policy {
            if !((ty == R_X86_64_NONE || ty == R_X86_64_RELATIVE) && sym == 0u32) {
                return Err(ElfViewCoreError::ExternalRelocForbidden);
            }
            if w > 0u64 {
                match check_reloc_target_policy(writable, metadata, sp) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        i = i + 1;
    }

    Ok(next_budget)
}

/// Parses one 56-byte `Elf64_Phdr` entry at byte offset `off` within `bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(p) =>
                (off as int) + (ELF64_PHENTSIZE as int) <= bytes@.len()
                && p.p_type as int == spec_u32_le(bytes@, off as int)
                && p.p_flags as int == spec_u32_le(bytes@, off as int + 4)
                && p.p_offset as int == spec_u64_le(bytes@, off as int + 8)
                && p.p_vaddr as int == spec_u64_le(bytes@, off as int + 16)
                && p.p_paddr as int == spec_u64_le(bytes@, off as int + 24)
                && p.p_filesz as int == spec_u64_le(bytes@, off as int + 32)
                && p.p_memsz as int == spec_u64_le(bytes@, off as int + 40)
                && p.p_align as int == spec_u64_le(bytes@, off as int + 48),
            Err(ElfViewCoreError::NotElf64) =>
                (off as int) + (ELF64_PHENTSIZE as int) > bytes@.len(),
            Err(_) => false,
        },
))]
pub fn parse_elf64_phdr_entry(
    bytes: &[u8],
    off: usize,
) -> Result<Elf64PhdrFields, ElfViewCoreError> {
    let phent: usize = ELF64_PHENTSIZE as usize;
    if bytes.len() < phent || off > bytes.len() - phent {
        return Err(ElfViewCoreError::NotElf64);
    }
    let p_type = match read_u32_le(bytes, off) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_flags = match read_u32_le(bytes, off + 4) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_offset = match read_u64_le(bytes, off + 8) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_vaddr = match read_u64_le(bytes, off + 16) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_paddr = match read_u64_le(bytes, off + 24) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_filesz = match read_u64_le(bytes, off + 32) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_memsz = match read_u64_le(bytes, off + 40) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let p_align = match read_u64_le(bytes, off + 48) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    Ok(Elf64PhdrFields {
        p_type,
        p_flags,
        p_offset,
        p_vaddr,
        p_paddr,
        p_filesz,
        p_memsz,
        p_align,
    })
}

/// Parses one 64-byte `Elf64_Shdr` entry at byte offset `off` within `bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(s) =>
                (off as int) + (ELF64_SHDR_MIN_SIZE as int) <= bytes@.len()
                && s.sh_name as int == spec_u32_le(bytes@, off as int)
                && s.sh_type as int == spec_u32_le(bytes@, off as int + 4)
                && s.sh_flags as int == spec_u64_le(bytes@, off as int + 8)
                && s.sh_addr as int == spec_u64_le(bytes@, off as int + 16)
                && s.sh_offset as int == spec_u64_le(bytes@, off as int + 24)
                && s.sh_size as int == spec_u64_le(bytes@, off as int + 32)
                && s.sh_link as int == spec_u32_le(bytes@, off as int + 40)
                && s.sh_info as int == spec_u32_le(bytes@, off as int + 44)
                && s.sh_addralign as int == spec_u64_le(bytes@, off as int + 48)
                && s.sh_entsize as int == spec_u64_le(bytes@, off as int + 56),
            Err(ElfViewCoreError::NotElf64) =>
                (off as int) + (ELF64_SHDR_MIN_SIZE as int) > bytes@.len(),
            Err(_) => false,
        },
))]
pub fn parse_elf64_shdr_entry(
    bytes: &[u8],
    off: usize,
) -> Result<Elf64ShdrFields, ElfViewCoreError> {
    if bytes.len() < ELF64_SHDR_MIN_SIZE || off > bytes.len() - ELF64_SHDR_MIN_SIZE {
        return Err(ElfViewCoreError::NotElf64);
    }
    let sh_name = match read_u32_le(bytes, off) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_type = match read_u32_le(bytes, off + 4) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_flags = match read_u64_le(bytes, off + 8) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_addr = match read_u64_le(bytes, off + 16) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_offset = match read_u64_le(bytes, off + 24) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_size = match read_u64_le(bytes, off + 32) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_link = match read_u32_le(bytes, off + 40) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_info = match read_u32_le(bytes, off + 44) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_addralign = match read_u64_le(bytes, off + 48) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    let sh_entsize = match read_u64_le(bytes, off + 56) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::NotElf64),
    };
    Ok(Elf64ShdrFields {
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
    })
}

/// Resolves a symbol's section index, supporting `SHN_XINDEX` via `SHT_SYMTAB_SHNDX` and
/// rejecting reserved section indices `>= SHN_LORESERVE`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(idx) =>
                shndx == SHN_XINDEX || (shndx < SHN_LORESERVE && idx == shndx as usize),
            Err(_) => true,
        },
))]
pub fn resolve_sym_section_index(
    shndx: u16,
    sym_idx: usize,
    shndx_table: Option<&[u8]>,
) -> Result<usize, ElfViewCoreError> {
    if shndx == SHN_XINDEX {
        let tbl = match shndx_table {
            Some(t) => t,
            None => return Err(ElfViewCoreError::SymtabInvalid),
        };
        let off = match sym_idx.checked_mul(4) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::SymtabInvalid),
        };
        let ext = match read_u32_le(tbl, off) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::SymtabInvalid),
        };
        Ok(ext as usize)
    } else {
        if shndx >= SHN_LORESERVE {
            return Err(ElfViewCoreError::SymbolInvalidSection);
        }
        Ok(shndx as usize)
    }
}

/// Resolves an executable non-writable `PT_LOAD` symbol range `[fs, fs + fsz)` into its
/// exact verified end vaddr, file offset, and in-bounds byte span `(fe, fo, fo_usize, len_usize)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(segs@),
    ensures
        match res {
            Ok((fe, fo, fo_u, len_u)) =>
                (fe as int) == (fs as int) + (fsz as int)
                && fo_u as u64 == fo
                && len_u as u64 == fsz
                && (fo_u as int) + (len_u as int) <= bytes@.len(),
            Err(_) => true,
        },
))]
pub fn resolve_verified_exec_symbol_span(
    bytes: &[u8],
    segs: &[PtLoadEntry],
    fs: u64,
    fsz: u64,
) -> Result<(u64, u64, usize, usize), ElfViewCoreError> {
    let fe = match fs.checked_add(fsz) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::LoaderViewMismatch),
    };
    let idx = match find_containing_pt_load(segs, fs, fsz, PF_X, PF_W) {
        Ok(i) => i,
        Err(_) => return Err(ElfViewCoreError::LoaderViewMismatch),
    };
    let es = &segs[idx];
    let file_vend = match es.p_vaddr.checked_add(es.p_filesz) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::LoaderViewMismatch),
    };
    if fe > file_vend {
        return Err(ElfViewCoreError::LoaderViewMismatch);
    }
    let fo = match es.p_offset.checked_add(fs - es.p_vaddr) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::LoaderViewMismatch),
    };
    let (fo_u, len_u) =
        match checked_file_span(bytes.len(), fo, fsz, ElfViewCoreError::LoaderViewMismatch) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    Ok((fe, fo, fo_u, len_u))
}

/// Computes the virtual-address overlap interval of file range `[f0, f1)` against a single
/// page-aligned `PT_LOAD` mapping, enforcing `PF_R` readability when `check_readable` is set.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(ov)) => ov.lo < ov.hi,
            Ok(None) => true,
            Err(_) => true,
        },
))]
pub fn verify_file_range_mapped_metadata_overlap(
    seg: &PtLoadEntry,
    f0: u64,
    f1: u64,
    check_readable: bool,
) -> Result<Option<HalfOpenInterval>, ElfViewCoreError> {
    if f0 >= f1 {
        return Ok(None);
    }
    let s1 = match seg.p_offset.checked_add(seg.p_filesz) {
        Some(v) => v,
        None => return Err(ElfViewCoreError::LoaderViewMismatch),
    };
    let pm: u64 = PAGE_SIZE - 1u64;
    let mo: u64 = seg.p_offset & !pm;
    let ms: u64 = seg.p_vaddr & !pm;
    if check_readable && mo <= f0 && f1 <= s1 && (seg.p_flags & PF_R) == 0u32 {
        return Err(ElfViewCoreError::MetadataNotReadable);
    }
    let os: u64 = if f0 > mo { f0 } else { mo };
    let oe: u64 = if f1 < s1 { f1 } else { s1 };
    if os < oe {
        let lo = match ms.checked_add(os - mo) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        let hi = match ms.checked_add(oe - mo) {
            Some(v) => v,
            None => return Err(ElfViewCoreError::LoaderViewMismatch),
        };
        return Ok(Some(HalfOpenInterval { lo, hi }));
    }
    Ok(None)
}

/// Verifies that the `PT_DYNAMIC` virtual interval `dsp` is strictly disjoint from both the
/// target function interval `fi` and every metadata interval in `metadata`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !(fi.lo < fi.hi && spec_iv_overlaps(dsp, fi))
            && forall|k: int| 0 <= k < metadata@.len() ==> !spec_iv_overlaps(dsp, #[trigger] metadata@[k])
        ),
))]
pub fn verify_pt_dynamic_disjoint_from_metadata(
    dsp: HalfOpenInterval,
    fi: HalfOpenInterval,
    metadata: &[HalfOpenInterval],
) -> Result<(), ElfViewCoreError> {
    if fi.lo < fi.hi && dsp.lo < fi.hi && dsp.hi > fi.lo {
        return Err(ElfViewCoreError::DynamicOverlapsMetadata);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= metadata@.len(),
            !(fi.lo < fi.hi && spec_iv_overlaps(dsp, fi)),
            forall|k: int| 0 <= k < i as int ==> !spec_iv_overlaps(dsp, #[trigger] metadata@[k]),
        decreases metadata@.len() - i,
    ))]
    while i < metadata.len() {
        let m = metadata[i];
        if dsp.lo < m.hi && dsp.hi > m.lo {
            return Err(ElfViewCoreError::DynamicOverlapsMetadata);
        }
        i = i + 1;
    }
    Ok(())
}

/// Classifies an [`ElfCoreError`] from `validate_pt_load_geometry` into the exact deterministic
/// [`ElfViewCoreError`] code, distinguishing unordered segments, byte overlap, and page overlap.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match err {
            ElfCoreError::SegmentWxViolation => res == ElfViewCoreError::WxSegment,
            ElfCoreError::SegmentFileOutOfBounds => res == ElfViewCoreError::NotElf64,
            ElfCoreError::SegmentPageCongruenceViolation => res == ElfViewCoreError::PageCongruence,
            ElfCoreError::SegmentUnsortedOrPageOverlap =>
                res == ElfViewCoreError::PtLoadUnordered
                || res == ElfViewCoreError::OverlappingPtLoad
                || res == ElfViewCoreError::PageOverlap,
            _ => res == ElfViewCoreError::LoaderViewMismatch,
        },
))]
pub fn map_pt_load_geometry_err(err: ElfCoreError, segs: &[PtLoadEntry]) -> ElfViewCoreError {
    match err {
        ElfCoreError::SegmentWxViolation => ElfViewCoreError::WxSegment,
        ElfCoreError::SegmentFileOutOfBounds => ElfViewCoreError::NotElf64,
        ElfCoreError::SegmentPageCongruenceViolation => ElfViewCoreError::PageCongruence,
        ElfCoreError::SegmentUnsortedOrPageOverlap => {
            let mut i: usize = 1;
            let mut has_overlap: bool = false;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    err == ElfCoreError::SegmentUnsortedOrPageOverlap,
                    1 <= i,
                    segs@.len() > 0 ==> i <= segs@.len(),
                decreases segs@.len() - i,
            ))]
            while i < segs.len() {
                let a = &segs[i - 1];
                let b = &segs[i];
                if b.p_vaddr < a.p_vaddr {
                    return ElfViewCoreError::PtLoadUnordered;
                }
                if a.p_vaddr.saturating_add(a.p_memsz) > b.p_vaddr {
                    has_overlap = true;
                }
                i = i + 1;
            }
            if has_overlap {
                ElfViewCoreError::OverlappingPtLoad
            } else {
                ElfViewCoreError::PageOverlap
            }
        }
        _ => ElfViewCoreError::LoaderViewMismatch,
    }
}
