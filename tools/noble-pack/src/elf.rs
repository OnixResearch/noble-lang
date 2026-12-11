use alloc::vec::Vec;
use core::fmt;

pub const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_SIZE: usize = 56;
const MAX_PHDRS: usize = 128;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElfKind {
    Exec,
    Dyn,
}

impl ElfKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Exec => "ET_EXEC",
            Self::Dyn => "ET_DYN",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedElfExec {
    pub kind: ElfKind,
    pub e_machine: u16,
    pub entry_vaddr: u64,
    pub text_vaddr: u64,
    pub text_file_offset: u64,
    pub exec_text: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElfError {
    TooShort,
    BadMagic,
    UnsupportedClassOrEndian,
    UnsupportedType(u16),
    BadProgramHeaderTable,
    WritableAndExecutableSegment,
    ExpectedSingleExecLoadSegment(usize),
    ExecSegmentOutOfBounds,
    ExecSegmentEmpty,
    ExecSegmentMemszMismatch,
}

impl fmt::Display for ElfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort => write!(f, "E_ELF_TOO_SHORT: input smaller than 64-byte ELF64 header"),
            Self::BadMagic => write!(f, "E_ELF_BAD_MAGIC: missing 0x7f ELF magic"),
            Self::UnsupportedClassOrEndian => {
                write!(f, "E_ELF_UNSUPPORTED_FORMAT: require ELF64 little-endian")
            }
            Self::UnsupportedType(t) => {
                write!(f, "E_ELF_UNSUPPORTED_TYPE: expected ET_EXEC(2) or ET_DYN(3), got {t}")
            }
            Self::BadProgramHeaderTable => {
                write!(f, "E_ELF_BAD_PHDR_TABLE: malformed or out-of-bounds ELF64 program headers")
            }
            Self::WritableAndExecutableSegment => {
                write!(f, "E_ELF_WX_VIOLATION: PT_LOAD segment has both PF_W and PF_X")
            }
            Self::ExpectedSingleExecLoadSegment(count) => write!(
                f,
                "E_ELF_EXEC_SEGMENT_COUNT: expected exactly 1 PF_X PT_LOAD segment, found {count}"
            ),
            Self::ExecSegmentOutOfBounds => {
                write!(f, "E_ELF_EXEC_OOB: PF_X PT_LOAD file slice exceeds ELF byte length")
            }
            Self::ExecSegmentEmpty => {
                write!(f, "E_ELF_EXEC_EMPTY: PF_X PT_LOAD segment has zero file bytes")
            }
            Self::ExecSegmentMemszMismatch => {
                write!(f, "E_ELF_EXEC_MEMSZ_MISMATCH: PF_X PT_LOAD has p_memsz != p_filesz")
            }
        }
    }
}

impl core::error::Error for ElfError {}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

pub fn extract_elf64_exec(bytes: &[u8]) -> Result<ExtractedElfExec, ElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(ElfError::TooShort);
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(ElfError::BadMagic);
    }
    if bytes[4] != ELFCLASS64 || bytes[5] != ELFDATA2LSB {
        return Err(ElfError::UnsupportedClassOrEndian);
    }

    let e_type = read_u16_le(bytes, 16).ok_or(ElfError::TooShort)?;
    let kind = match e_type {
        ET_EXEC => ElfKind::Exec,
        ET_DYN => ElfKind::Dyn,
        other => return Err(ElfError::UnsupportedType(other)),
    };
    let e_machine = read_u16_le(bytes, 18).ok_or(ElfError::TooShort)?;

    let entry_vaddr = read_u64_le(bytes, 24).ok_or(ElfError::TooShort)?;
    let e_phoff = read_u64_le(bytes, 32).ok_or(ElfError::TooShort)?;
    let e_phentsize = read_u16_le(bytes, 54).ok_or(ElfError::TooShort)?;
    let e_phnum = read_u16_le(bytes, 56).ok_or(ElfError::TooShort)?;

    if usize::from(e_phentsize) != ELF64_PHDR_SIZE
        || e_phnum == 0
        || usize::from(e_phnum) > MAX_PHDRS
    {
        return Err(ElfError::BadProgramHeaderTable);
    }

    let phoff = usize::try_from(e_phoff).map_err(|_| ElfError::BadProgramHeaderTable)?;
    let ph_table_bytes = usize::from(e_phnum)
        .checked_mul(ELF64_PHDR_SIZE)
        .ok_or(ElfError::BadProgramHeaderTable)?;
    let ph_table_end = phoff
        .checked_add(ph_table_bytes)
        .ok_or(ElfError::BadProgramHeaderTable)?;
    if ph_table_end > bytes.len() {
        return Err(ElfError::BadProgramHeaderTable);
    }

    let mut exec_seg: Option<(u64, u64, usize, usize)> = None;
    let mut exec_count: usize = 0;

    for idx in 0..usize::from(e_phnum) {
        let base = phoff + idx * ELF64_PHDR_SIZE;
        let p_type = read_u32_le(bytes, base).ok_or(ElfError::BadProgramHeaderTable)?;
        if p_type != PT_LOAD {
            continue;
        }
        let p_flags = read_u32_le(bytes, base + 4).ok_or(ElfError::BadProgramHeaderTable)?;
        if (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
            return Err(ElfError::WritableAndExecutableSegment);
        }
        if (p_flags & PF_X) != 0 {
            exec_count += 1;
            let p_offset = read_u64_le(bytes, base + 8).ok_or(ElfError::BadProgramHeaderTable)?;
            let p_vaddr = read_u64_le(bytes, base + 16).ok_or(ElfError::BadProgramHeaderTable)?;
            let p_filesz = read_u64_le(bytes, base + 32).ok_or(ElfError::BadProgramHeaderTable)?;
            let p_memsz = read_u64_le(bytes, base + 40).ok_or(ElfError::BadProgramHeaderTable)?;
            if p_memsz != p_filesz {
                return Err(ElfError::ExecSegmentMemszMismatch);
            }
            let off_usize =
                usize::try_from(p_offset).map_err(|_| ElfError::ExecSegmentOutOfBounds)?;
            let sz_usize =
                usize::try_from(p_filesz).map_err(|_| ElfError::ExecSegmentOutOfBounds)?;
            exec_seg = Some((p_vaddr, p_offset, off_usize, sz_usize));
        }
    }

    if exec_count != 1 {
        return Err(ElfError::ExpectedSingleExecLoadSegment(exec_count));
    }
    let (text_vaddr, text_file_offset, off_usize, sz_usize) =
        exec_seg.ok_or(ElfError::ExpectedSingleExecLoadSegment(0))?;
    if sz_usize == 0 {
        return Err(ElfError::ExecSegmentEmpty);
    }
    let end = off_usize
        .checked_add(sz_usize)
        .ok_or(ElfError::ExecSegmentOutOfBounds)?;
    let slice = bytes
        .get(off_usize..end)
        .ok_or(ElfError::ExecSegmentOutOfBounds)?;

    Ok(ExtractedElfExec {
        kind,
        e_machine,
        entry_vaddr,
        text_vaddr,
        text_file_offset,
        exec_text: slice.to_vec(),
    })
}

const SHT_SYMTAB: u32 = 2;
const ELF64_SHDR_SIZE: usize = 64;
const ELF64_SYM_SIZE: usize = 24;

/// Best-effort lookup of a named symbol `(st_value, st_size)` in an ELF64 `.symtab` section.
pub fn find_elf64_symtab_symbol(bytes: &[u8], target: &str) -> Option<(u64, u64)> {
    if bytes.len() < ELF64_EHDR_SIZE || bytes[0..4] != ELF_MAGIC {
        return None;
    }
    let e_shoff = usize::try_from(read_u64_le(bytes, 40)?).ok()?;
    let e_shentsize = usize::from(read_u16_le(bytes, 58)?);
    let e_shnum = usize::from(read_u16_le(bytes, 60)?);
    if e_shoff == 0 || e_shentsize != ELF64_SHDR_SIZE || e_shnum == 0 || e_shnum > 256 {
        return None;
    }
    let sh_end = e_shoff.checked_add(e_shnum.checked_mul(ELF64_SHDR_SIZE)?)?;
    if sh_end > bytes.len() {
        return None;
    }

    for i in 0..e_shnum {
        let sh = e_shoff + i * ELF64_SHDR_SIZE;
        let sh_type = read_u32_le(bytes, sh + 4)?;
        if sh_type != SHT_SYMTAB {
            continue;
        }
        let sym_off = usize::try_from(read_u64_le(bytes, sh + 24)?).ok()?;
        let sym_sz = usize::try_from(read_u64_le(bytes, sh + 32)?).ok()?;
        let strtab_idx = usize::try_from(read_u32_le(bytes, sh + 40)?).ok()?;
        if strtab_idx >= e_shnum {
            continue;
        }
        let str_sh = e_shoff + strtab_idx * ELF64_SHDR_SIZE;
        let str_off = usize::try_from(read_u64_le(bytes, str_sh + 24)?).ok()?;
        let str_sz = usize::try_from(read_u64_le(bytes, str_sh + 32)?).ok()?;
        let str_slice = bytes.get(str_off..str_off.checked_add(str_sz)?)?;
        let sym_slice = bytes.get(sym_off..sym_off.checked_add(sym_sz)?)?;

        let count = sym_slice.len() / ELF64_SYM_SIZE;
        for s in 0..count {
            let base = s * ELF64_SYM_SIZE;
            let st_name = usize::try_from(read_u32_le(sym_slice, base)?).ok()?;
            let st_value = read_u64_le(sym_slice, base + 8)?;
            let st_size = read_u64_le(sym_slice, base + 16)?;
            let tail = str_slice.get(st_name..)?;
            let nul = tail.iter().position(|&b| b == 0)?;
            if core::str::from_utf8(&tail[..nul]).ok() == Some(target) {
                return Some((st_value, st_size));
            }
        }
    }
    None
}
