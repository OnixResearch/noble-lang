//! Verus-verified `#![no_std]` multi-ISA ELF64 header & code alignment validator
//! extending `elf64_loader` with `TargetIsa::Riscv64` (`EM_RISCV = 243`, 4-byte aligned
//! instructions) and `TargetIsa::Aarch64` (`EM_AARCH64 = 183`, 4-byte aligned instructions).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{
    checked_phdr_table_end, read_u16_le, read_u32_le, read_u64_le, Elf64HeaderInfo, ElfCoreError,
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64, EV_CURRENT, PN_XNUM,
};
#[cfg(verus_keep_ghost)]
use super::{spec_u16_le, spec_u32_le, spec_u64_le};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EM_AARCH64: u16 = 183;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EM_RISCV: u16 = 243;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const X86_64_INST_ALIGN: u64 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AARCH64_INST_ALIGN: u64 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RISCV64_INST_ALIGN: u64 = 4;

/// Closed native ELF64 target ISA enum (zero wildcard catch-alls).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TargetIsa {
    X86_64,
    Aarch64,
    Riscv64,
}

/// Fail-closed error enum for ISA-specific code alignment and slice placement checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TargetIsaAlignError {
    EmptyCodeSlice,
    OffsetOverflow,
    SliceOutOfBounds,
    MisalignedOffset,
    MisalignedLength,
    MisalignedEntryPoint,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_target_isa_machine(isa: TargetIsa) -> u16 {
    match isa {
        TargetIsa::X86_64 => EM_X86_64,
        TargetIsa::Aarch64 => EM_AARCH64,
        TargetIsa::Riscv64 => EM_RISCV,
    }
}

pub open spec fn spec_target_isa_align(isa: TargetIsa) -> u64 {
    match isa {
        TargetIsa::X86_64 => X86_64_INST_ALIGN,
        TargetIsa::Aarch64 => AARCH64_INST_ALIGN,
        TargetIsa::Riscv64 => RISCV64_INST_ALIGN,
    }
}

pub open spec fn spec_isa_code_slice_valid(
    isa: TargetIsa,
    offset: u64,
    len: u64,
    exec_text_len: u64,
) -> bool {
    let align = spec_target_isa_align(isa);
    len > 0u64
        && (offset as int) + (len as int) <= u64::MAX as int
        && (offset as int) + (len as int) <= exec_text_len as int
        && (offset % align) == 0u64
        && (len % align) == 0u64
}

pub open spec fn spec_isa_entry_aligned(isa: TargetIsa, e_entry: u64) -> bool {
    e_entry == 0u64 || (e_entry % spec_target_isa_align(isa)) == 0u64
}

pub proof fn lemma_riscv64_align_is_four()
    ensures
        spec_target_isa_machine(TargetIsa::Riscv64) == 243u16,
        spec_target_isa_align(TargetIsa::Riscv64) == 4u64,
        spec_target_isa_machine(TargetIsa::Aarch64) == 183u16,
        spec_target_isa_align(TargetIsa::Aarch64) == 4u64,
        spec_target_isa_machine(TargetIsa::X86_64) == 62u16,
        spec_target_isa_align(TargetIsa::X86_64) == 1u64,
{
}

} // verus!

/// Returns the ELF64 `e_machine` constant required for `isa`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_target_isa_machine(isa),
))]
pub fn target_isa_elf_machine(isa: TargetIsa) -> u16 {
    match isa {
        TargetIsa::X86_64 => EM_X86_64,
        TargetIsa::Aarch64 => EM_AARCH64,
        TargetIsa::Riscv64 => EM_RISCV,
    }
}

/// Returns the mandatory instruction alignment in bytes for `isa` (`4` for RISC-V 64 & AArch64, `1` for x86_64).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_target_isa_align(isa),
        res == 1u64 || res == 4u64,
))]
pub fn target_isa_code_align(isa: TargetIsa) -> u64 {
    match isa {
        TargetIsa::X86_64 => X86_64_INST_ALIGN,
        TargetIsa::Aarch64 => AARCH64_INST_ALIGN,
        TargetIsa::Riscv64 => RISCV64_INST_ALIGN,
    }
}

/// Validates that an executable code slice `[offset, offset + len)` inside `[0, exec_text_len)`
/// is non-empty, non-overflowing, bounds-contained, and aligned to `target_isa_code_align(isa)`
/// (4-byte aligned offset & length for `TargetIsa::Riscv64` and `TargetIsa::Aarch64`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_isa_code_slice_valid(isa, offset, len, exec_text_len),
        match res {
            Ok(end) =>
                spec_isa_code_slice_valid(isa, offset, len, exec_text_len)
                && (end as int) == (offset as int) + (len as int)
                && end <= exec_text_len,
            Err(_) => !spec_isa_code_slice_valid(isa, offset, len, exec_text_len),
        },
))]
pub fn validate_isa_code_slice(
    isa: TargetIsa,
    offset: u64,
    len: u64,
    exec_text_len: u64,
) -> Result<u64, TargetIsaAlignError> {
    if len == 0u64 {
        return Err(TargetIsaAlignError::EmptyCodeSlice);
    }
    let end = match offset.checked_add(len) {
        Some(v) => v,
        None => return Err(TargetIsaAlignError::OffsetOverflow),
    };
    if end > exec_text_len {
        return Err(TargetIsaAlignError::SliceOutOfBounds);
    }
    let align = target_isa_code_align(isa);
    if (offset % align) != 0u64 {
        return Err(TargetIsaAlignError::MisalignedOffset);
    }
    if (len % align) != 0u64 {
        return Err(TargetIsaAlignError::MisalignedLength);
    }
    Ok(end)
}

/// Validates that a non-zero ELF64 entry point `e_entry` satisfies `isa`'s instruction alignment.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_isa_entry_aligned(isa, e_entry),
))]
pub fn validate_isa_entry_point(isa: TargetIsa, e_entry: u64) -> Result<(), TargetIsaAlignError> {
    if e_entry == 0u64 {
        return Ok(());
    }
    let align = target_isa_code_align(isa);
    if (e_entry % align) != 0u64 {
        return Err(TargetIsaAlignError::MisalignedEntryPoint);
    }
    Ok(())
}

/// Parses and validates an ELF64 little-endian header for an explicit [`TargetIsa`]
/// (`EM_X86_64 = 62`, `EM_AARCH64 = 183`, or `EM_RISCV = 243`), rejecting cross-ISA
/// machine substitution fail-closed with [`ElfCoreError::BadMachine`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) =>
                bytes@.len() >= ELF64_EHDR_SIZE as int
                && bytes@[0] == 0x7fu8
                && bytes@[1] == 0x45u8
                && bytes@[2] == 0x4cu8
                && bytes@[3] == 0x46u8
                && bytes@[4] == ELFCLASS64
                && bytes@[5] == ELFDATA2LSB
                && bytes@[6] == EV_CURRENT
                && spec_u16_le(bytes@, 18) == spec_target_isa_machine(expected_isa) as int
                && spec_u32_le(bytes@, 20) == EV_CURRENT as int
                && spec_u16_le(bytes@, 52) == ELF64_EHDR_SIZE as int
                && spec_u16_le(bytes@, 54) == ELF64_PHENTSIZE as int
                && hdr.e_type as int == spec_u16_le(bytes@, 16)
                && hdr.e_entry as int == spec_u64_le(bytes@, 24)
                && hdr.e_phoff as int == spec_u64_le(bytes@, 32)
                && hdr.e_shoff as int == spec_u64_le(bytes@, 40)
                && hdr.e_phnum as int == spec_u16_le(bytes@, 56)
                && hdr.e_shentsize as int == spec_u16_le(bytes@, 58)
                && hdr.e_shnum as int == spec_u16_le(bytes@, 60)
                && hdr.e_shstrndx as int == spec_u16_le(bytes@, 62)
                && hdr.e_phnum < PN_XNUM
                && (hdr.e_phnum > 0 ==> hdr.e_phoff >= ELF64_EHDR_SIZE as u64)
                && (hdr.e_phoff as int) + (hdr.e_phnum as int) * (ELF64_PHENTSIZE as int)
                    == (hdr.phdr_table_end as int)
                && (hdr.phdr_table_end as int) <= bytes@.len(),
            Err(_) => true,
        },
))]
pub fn parse_elf64_header_for_isa(
    bytes: &[u8],
    expected_isa: TargetIsa,
) -> Result<Elf64HeaderInfo, ElfCoreError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(ElfCoreError::TruncatedHeader);
    }
    if bytes[0] != 0x7f || bytes[1] != 0x45 || bytes[2] != 0x4c || bytes[3] != 0x46 {
        return Err(ElfCoreError::BadMagic);
    }
    if bytes[4] != ELFCLASS64 {
        return Err(ElfCoreError::BadClass);
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(ElfCoreError::BadEndian);
    }
    if bytes[6] != EV_CURRENT {
        return Err(ElfCoreError::BadVersion);
    }

    let e_type = match read_u16_le(bytes, 16) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_machine = match read_u16_le(bytes, 18) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let expected_machine = target_isa_elf_machine(expected_isa);
    if e_machine != expected_machine {
        return Err(ElfCoreError::BadMachine);
    }
    let e_version = match read_u32_le(bytes, 20) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    if e_version != EV_CURRENT as u32 {
        return Err(ElfCoreError::BadVersion);
    }
    let e_entry = match read_u64_le(bytes, 24) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_phoff = match read_u64_le(bytes, 32) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_shoff = match read_u64_le(bytes, 40) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_ehsize = match read_u16_le(bytes, 52) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    if e_ehsize as usize != ELF64_EHDR_SIZE {
        return Err(ElfCoreError::BadEhsize);
    }
    let e_phentsize = match read_u16_le(bytes, 54) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    if e_phentsize != ELF64_PHENTSIZE {
        return Err(ElfCoreError::BadPhentsize);
    }
    let e_phnum = match read_u16_le(bytes, 56) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    if e_phnum == PN_XNUM {
        return Err(ElfCoreError::ExtendedPhnum);
    }
    let e_shentsize = match read_u16_le(bytes, 58) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_shnum = match read_u16_le(bytes, 60) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };
    let e_shstrndx = match read_u16_le(bytes, 62) {
        Some(v) => v,
        None => return Err(ElfCoreError::TruncatedHeader),
    };

    if e_phnum > 0 && e_phoff < ELF64_EHDR_SIZE as u64 {
        return Err(ElfCoreError::PhdrTableOutOfBounds);
    }
    let phdr_table_end = match checked_phdr_table_end(e_phoff, e_phnum) {
        Some(end) => end,
        None => return Err(ElfCoreError::PhdrTableOutOfBounds),
    };
    if phdr_table_end > bytes.len() as u64 {
        return Err(ElfCoreError::PhdrTableOutOfBounds);
    }

    Ok(Elf64HeaderInfo {
        e_type,
        e_entry,
        e_phoff,
        e_shoff,
        e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
        phdr_table_end,
    })
}

/// Convenience Verus-verified wrapper requiring `TargetIsa::Riscv64` (`EM_RISCV = 243`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) =>
                bytes@.len() >= ELF64_EHDR_SIZE as int
                && spec_u16_le(bytes@, 18) == EM_RISCV as int
                && (hdr.phdr_table_end as int) <= bytes@.len(),
            Err(_) => true,
        },
))]
pub fn parse_elf64_header_riscv64(bytes: &[u8]) -> Result<Elf64HeaderInfo, ElfCoreError> {
    parse_elf64_header_for_isa(bytes, TargetIsa::Riscv64)
}
