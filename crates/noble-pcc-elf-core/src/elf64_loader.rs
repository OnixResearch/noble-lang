//! Verus-verified `#![no_std]` ELF64 loader-view geometry, PHDR header validation,
//! PVH physical placement, `O(log n)` single-segment containment, and SysV/GNU hashes.
#[path = "elf64_loader/riscv64.rs"] pub mod riscv64; pub use riscv64::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF_MAGIC: [u8; 4] = [0x7fu8, 0x45u8, 0x4cu8, 0x46u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELFCLASS64: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELFDATA2LSB: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EV_CURRENT: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EM_X86_64: u16 = 62;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ET_EXEC: u16 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ET_DYN: u16 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_EHDR_SIZE: usize = 64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_PHENTSIZE: u16 = 56;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_SHENTSIZE: u16 = 64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PN_XNUM: u16 = 0xffff;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_LOAD: u32 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_DYNAMIC: u32 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_INTERP: u32 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_TLS: u32 = 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_GNU_STACK: u32 = 0x6474_e551;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_RELA: u32 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_DYNAMIC: u32 = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_REL: u32 = 9;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_RELR: u32 = 19;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PF_X: u32 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PF_W: u32 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PF_R: u32 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PAGE_SIZE: u64 = 4096;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Elf64HeaderInfo {
    pub e_type: u16,
    pub e_entry: u64,
    pub e_phoff: u64,
    pub e_shoff: u64,
    pub e_phnum: u16,
    pub e_shentsize: u16,
    pub e_shnum: u16,
    pub e_shstrndx: u16,
    pub phdr_table_end: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct PtLoadEntry {
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ElfCoreError {
    TruncatedHeader,
    BadMagic,
    BadClass,
    BadEndian,
    BadVersion,
    BadMachine,
    BadEhsize,
    BadPhentsize,
    ExtendedPhnum,
    PhdrTableOutOfBounds,
    SegmentFileszExceedsMemsz,
    SegmentFileOutOfBounds,
    SegmentVaddrOverflow,
    SegmentPaddrOverflow,
    SegmentWxViolation,
    SegmentUnsortedOrPageOverlap,
    PvhPaddrVaddrMismatch,
    PvhPhysicalOverlap,
    VaddrRangeOverflow,
    VaddrNotContained,
    SegmentFlagsMismatch,
    StaticPvhRequiresEtExec,
    BadElfType,
    ForbiddenDynamicPhdr,
    ExecutableGnuStack,
    ShdrTableOutOfBounds,
    ForbiddenRelocOrDynamicShdr,
    SegmentPageCongruenceViolation,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_u16_le(bytes: Seq<u8>, off: int) -> int {
    (bytes[off] as int)
        + (bytes[off + 1] as int) * 0x100
}

pub open spec fn spec_u16_le_bits(bytes: Seq<u8>, off: int) -> u16 {
    (bytes[off] as u16)
        | ((bytes[off + 1] as u16) << 8u16)
}

pub open spec fn spec_u32_le(bytes: Seq<u8>, off: int) -> int {
    (bytes[off] as int)
        + (bytes[off + 1] as int) * 0x100
        + (bytes[off + 2] as int) * 0x1_0000
        + (bytes[off + 3] as int) * 0x100_0000
}

pub open spec fn spec_u32_le_bits(bytes: Seq<u8>, off: int) -> u32 {
    (bytes[off] as u32)
        | ((bytes[off + 1] as u32) << 8u32)
        | ((bytes[off + 2] as u32) << 16u32)
        | ((bytes[off + 3] as u32) << 24u32)
}

pub open spec fn spec_u64_le(bytes: Seq<u8>, off: int) -> int {
    (bytes[off] as int)
        + (bytes[off + 1] as int) * 0x100
        + (bytes[off + 2] as int) * 0x1_0000
        + (bytes[off + 3] as int) * 0x100_0000
        + (bytes[off + 4] as int) * 0x1_0000_0000
        + (bytes[off + 5] as int) * 0x100_0000_0000
        + (bytes[off + 6] as int) * 0x1_0000_0000_0000
        + (bytes[off + 7] as int) * 0x100_0000_0000_0000
}

pub open spec fn spec_u64_le_bits(bytes: Seq<u8>, off: int) -> u64 {
    (bytes[off] as u64)
        | ((bytes[off + 1] as u64) << 8u64)
        | ((bytes[off + 2] as u64) << 16u64)
        | ((bytes[off + 3] as u64) << 24u64)
        | ((bytes[off + 4] as u64) << 32u64)
        | ((bytes[off + 5] as u64) << 40u64)
        | ((bytes[off + 6] as u64) << 48u64)
        | ((bytes[off + 7] as u64) << 56u64)
}

proof fn lemma_u16_le_bits_eq_arith(b0: u8, b1: u8)
    ensures
        ((b0 as u16) | ((b1 as u16) << 8u16)) == ((b0 as u16) + ((b1 as u16) * 256u16)),
{
    assert(((b0 as u16) | ((b1 as u16) << 8u16)) == add(b0 as u16, mul(b1 as u16, 256u16)))
        by (bit_vector);
}

proof fn lemma_u32_le_bits_eq_arith(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        ((b0 as u32)
            | ((b1 as u32) << 8u32)
            | ((b2 as u32) << 16u32)
            | ((b3 as u32) << 24u32)) as int
            == (b0 as int)
                + (b1 as int) * 0x100
                + (b2 as int) * 0x1_0000
                + (b3 as int) * 0x100_0000,
{
    assert(
        ((b0 as u32)
            | ((b1 as u32) << 8u32)
            | ((b2 as u32) << 16u32)
            | ((b3 as u32) << 24u32))
            == add(
                add(
                    add(b0 as u32, mul(b1 as u32, 0x100u32)),
                    mul(b2 as u32, 0x1_0000u32),
                ),
                mul(b3 as u32, 0x100_0000u32),
            )
    ) by (bit_vector);
}

proof fn lemma_u64_le_bits_eq_arith(
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    b5: u8,
    b6: u8,
    b7: u8,
)
    ensures
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)) as int
            == (b0 as int)
                + (b1 as int) * 0x100
                + (b2 as int) * 0x1_0000
                + (b3 as int) * 0x100_0000
                + (b4 as int) * 0x1_0000_0000
                + (b5 as int) * 0x100_0000_0000
                + (b6 as int) * 0x1_0000_0000_0000
                + (b7 as int) * 0x100_0000_0000_0000,
{
    assert(
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64))
            == add(
                add(
                    add(
                        add(
                            add(
                                add(
                                    add(b0 as u64, mul(b1 as u64, 0x100u64)),
                                    mul(b2 as u64, 0x1_0000u64),
                                ),
                                mul(b3 as u64, 0x100_0000u64),
                            ),
                            mul(b4 as u64, 0x1_0000_0000u64),
                        ),
                        mul(b5 as u64, 0x100_0000_0000u64),
                    ),
                    mul(b6 as u64, 0x1_0000_0000_0000u64),
                ),
                mul(b7 as u64, 0x100_0000_0000_0000u64),
            )
    ) by (bit_vector);
}

pub open spec fn spec_page_start(vaddr: int) -> int {
    (vaddr / 4096) * 4096
}

pub open spec fn spec_page_end(vaddr: int, memsz: int) -> int {
    (((vaddr + memsz - 1) / 4096) + 1) * 4096
}

pub open spec fn spec_pt_load_sorted_nonoverlapping(segs: Seq<PtLoadEntry>) -> bool {
    (forall|i: int| #![trigger segs[i]]
        0 <= i < segs.len() ==>
            (segs[i].p_vaddr as int) + (segs[i].p_memsz as int) <= u64::MAX as int)
    && (forall|a: int, b: int| #![trigger segs[a], segs[b]]
        0 <= a < b < segs.len() ==>
            (segs[a].p_vaddr as int) < (segs[b].p_vaddr as int)
            && (segs[a].p_vaddr as int) + (segs[a].p_memsz as int) <= (segs[b].p_vaddr as int))
}

pub open spec fn spec_pt_load_page_disjoint(segs: Seq<PtLoadEntry>) -> bool {
    forall|a: int, b: int| #![trigger segs[a], segs[b]]
        0 <= a < b < segs.len() && segs[a].p_memsz > 0 && segs[b].p_memsz > 0 ==>
            spec_page_end(segs[a].p_vaddr as int, segs[a].p_memsz as int)
                <= spec_page_start(segs[b].p_vaddr as int)
}

pub open spec fn spec_pt_load_geometry_valid(segs: Seq<PtLoadEntry>, elf_len: u64) -> bool {
    (forall|i: int| #![trigger segs[i]]
        0 <= i < segs.len() ==>
            segs[i].p_filesz <= segs[i].p_memsz
            && (segs[i].p_offset as int) + (segs[i].p_filesz as int) <= (elf_len as int)
            && (segs[i].p_vaddr as int) + (segs[i].p_memsz as int) <= u64::MAX as int
            && (segs[i].p_paddr as int) + (segs[i].p_memsz as int) <= u64::MAX as int
            && ((segs[i].p_flags & PF_W) == 0u32 || (segs[i].p_flags & PF_X) == 0u32))
    && spec_pt_load_sorted_nonoverlapping(segs)
    && spec_pt_load_page_disjoint(segs)
}

pub open spec fn spec_pvh_physical_valid(segs: Seq<PtLoadEntry>) -> bool {
    (forall|i: int| #![trigger segs[i]]
        0 <= i < segs.len() ==>
            segs[i].p_paddr == segs[i].p_vaddr
            && (segs[i].p_paddr as int) + (segs[i].p_memsz as int) <= u64::MAX as int)
    && (forall|i: int, j: int| #![trigger segs[i], segs[j]]
        0 <= i < j < segs.len() && segs[i].p_memsz > 0 && segs[j].p_memsz > 0 ==>
            (segs[i].p_paddr as int) + (segs[i].p_memsz as int) <= (segs[j].p_paddr as int)
            || (segs[j].p_paddr as int) + (segs[j].p_memsz as int) <= (segs[i].p_paddr as int))
}

pub open spec fn spec_pt_load_contains(seg: PtLoadEntry, vaddr: int, len: int) -> bool {
    (seg.p_vaddr as int) <= vaddr
        && vaddr + len <= (seg.p_vaddr as int) + (seg.p_memsz as int)
}

pub open spec fn spec_wrapping_add_u32(a: u32, b: u32) -> u32 {
    (((a as int) + (b as int)) % 0x1_0000_0000) as u32
}

pub open spec fn spec_wrapping_mul_u32(a: u32, b: u32) -> u32 {
    (((a as int) * (b as int)) % 0x1_0000_0000) as u32
}

pub open spec fn spec_sysv_hash_step(h: u32, b: u8) -> u32 {
    let h1: u32 = spec_wrapping_add_u32(h << 4u32, b as u32);
    let g: u32 = h1 & 0xf000_0000u32;
    let h2: u32 = if g != 0u32 { h1 ^ (g >> 24u32) } else { h1 };
    h2 & !g
}

pub open spec fn spec_sysv_hash(name: Seq<u8>) -> u32
    decreases name.len(),
{
    if name.len() == 0 {
        0u32
    } else {
        spec_sysv_hash_step(spec_sysv_hash(name.drop_last()), name.last())
    }
}

pub open spec fn spec_gnu_hash_step(h: u32, b: u8) -> u32 {
    spec_wrapping_add_u32(spec_wrapping_mul_u32(h, 33u32), b as u32)
}

pub open spec fn spec_gnu_hash(name: Seq<u8>) -> u32
    decreases name.len(),
{
    if name.len() == 0 {
        5381u32
    } else {
        spec_gnu_hash_step(spec_gnu_hash(name.drop_last()), name.last())
    }
}

proof fn lemma_sysv_hash_top_nibble_zero(h: u32, b: u8)
    ensures
        (spec_sysv_hash_step(h, b) & 0xf000_0000u32) == 0u32,
{
    let h1: u32 = spec_wrapping_add_u32(h << 4u32, b as u32);
    let g: u32 = h1 & 0xf000_0000u32;
    let h2: u32 = if g != 0u32 { h1 ^ (g >> 24u32) } else { h1 };
    assert(((h2 & !g) & 0xf000_0000u32) == 0u32) by (bit_vector)
        requires
            g == (h1 & 0xf000_0000u32),
            h2 == (if g != 0u32 { h1 ^ (g >> 24u32) } else { h1 }),
    ;
}

proof fn lemma_zero_top_nibble()
    ensures
        (0u32 & 0xf000_0000u32) == 0u32,
{
    assert((0u32 & 0xf000_0000u32) == 0u32) by (bit_vector);
}

proof fn lemma_page_div_monotone(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        a / 4096 <= b / 4096,
{
}

/// Exact predicate identifying forbidden dynamic/TLS program header types in a StaticPvh image (`[P1-3]`).
pub open spec fn spec_is_forbidden_static_pvh_phdr_type(p_type: int) -> bool {
    p_type == (PT_DYNAMIC as int)
        || p_type == (PT_INTERP as int)
        || p_type == (PT_TLS as int)
}

/// Exact predicate identifying forbidden relocation/dynamic section header types in a StaticPvh image (`[P1-3]`).
pub open spec fn spec_is_forbidden_static_pvh_shdr_type(sh_type: int) -> bool {
    sh_type == (SHT_REL as int)
        || sh_type == (SHT_RELA as int)
        || sh_type == (SHT_RELR as int)
        || sh_type == (SHT_DYNAMIC as int)
}

/// Per-PHDR StaticPvh validity predicate at PHDR index `i` (`[P1-3]`).
pub open spec fn spec_static_pvh_phdr_ok(bytes: Seq<u8>, hdr: Elf64HeaderInfo, i: int) -> bool {
    let ph_off = (hdr.e_phoff as int) + i * (ELF64_PHENTSIZE as int);
    let p_type = spec_u32_le(bytes, ph_off);
    let p_flags = spec_u32_le_bits(bytes, ph_off + 4);
    !spec_is_forbidden_static_pvh_phdr_type(p_type)
        && !(p_type == (PT_GNU_STACK as int) && (p_flags & PF_X) != 0u32)
}

/// Exact PHDR validity predicate for StaticPvh images: in-bounds PHDR table,
/// zero `PT_DYNAMIC`/`PT_INTERP`/`PT_TLS`, and zero executable `PT_GNU_STACK` (`[P1-3]`).
pub open spec fn spec_static_pvh_phdrs_valid(bytes: Seq<u8>, hdr: Elf64HeaderInfo) -> bool {
    (hdr.e_phoff as int) + (hdr.e_phnum as int) * (ELF64_PHENTSIZE as int) == (hdr.phdr_table_end as int)
        && (hdr.phdr_table_end as int) <= bytes.len()
        && forall|i: int|
            0 <= i < (hdr.e_phnum as int) ==> #[trigger] spec_static_pvh_phdr_ok(bytes, hdr, i)
}

/// Per-SHDR StaticPvh validity predicate at SHDR index `i` (`[P1-3]`).
pub open spec fn spec_static_pvh_shdr_ok(bytes: Seq<u8>, hdr: Elf64HeaderInfo, i: int) -> bool {
    let sh_off = (hdr.e_shoff as int) + i * (ELF64_SHENTSIZE as int);
    !spec_is_forbidden_static_pvh_shdr_type(spec_u32_le(bytes, sh_off + 4))
}

/// Exact SHDR validity predicate for StaticPvh images: either stripped (`e_shoff == 0 && e_shnum == 0`)
/// or valid in-bounds 64-byte SHDR table with zero `SHT_REL`/`SHT_RELA`/`SHT_RELR`/`SHT_DYNAMIC` (`[P1-3]`).
pub open spec fn spec_static_pvh_shdrs_valid(bytes: Seq<u8>, hdr: Elf64HeaderInfo) -> bool {
    (hdr.e_shoff == 0u64 && hdr.e_shnum == 0u16)
        || (hdr.e_shoff > 0u64
            && hdr.e_shnum > 0u16
            && hdr.e_shentsize == ELF64_SHENTSIZE
            && (hdr.e_shoff as int) + (hdr.e_shnum as int) * (ELF64_SHENTSIZE as int) <= bytes.len()
            && forall|i: int|
                0 <= i < (hdr.e_shnum as int) ==> #[trigger] spec_static_pvh_shdr_ok(bytes, hdr, i))
}

/// Complete StaticPvh header, PHDR, and SHDR validity predicate (`[P1-3]`).
pub open spec fn spec_static_pvh_phdr_and_shdr_valid(bytes: Seq<u8>, hdr: Elf64HeaderInfo) -> bool {
    hdr.e_type == ET_EXEC
        && spec_static_pvh_phdrs_valid(bytes, hdr)
        && spec_static_pvh_shdrs_valid(bytes, hdr)
}

/// Exact DynamicCarrier header (`ET_DYN | ET_EXEC`) and 4 KiB page-congruence predicate (`[P1-3]`).
pub open spec fn spec_dynamic_carrier_valid(
    hdr: Elf64HeaderInfo,
    pt_loads: Seq<PtLoadEntry>,
) -> bool {
    (hdr.e_type == ET_DYN || hdr.e_type == ET_EXEC)
        && forall|i: int| #![trigger pt_loads[i]]
            0 <= i < pt_loads.len() ==>
                (pt_loads[i].p_offset & 0xfffu64) == (pt_loads[i].p_vaddr & 0xfffu64)
}

} // verus!

/// Checked little-endian `u16` reader (panic-free).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> (off as int) + 2 <= bytes@.len(),
        match res {
            Some(v) => v as int == spec_u16_le(bytes@, off as int)
                && v == spec_u16_le_bits(bytes@, off as int),
            None => true,
        },
))]
pub fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    if bytes.len() < 2 || off > (bytes.len()).saturating_sub(2) {
        return None;
    }
    let b0 = bytes[off];
    let b1 = bytes[off.saturating_add(1)];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u16_le_bits_eq_arith(b0, b1);
    }
    Some((b0 as u16) | ((b1 as u16) << 8))
}

/// Checked little-endian `u32` reader (panic-free).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> (off as int) + 4 <= bytes@.len(),
        match res {
            Some(v) => v as int == spec_u32_le(bytes@, off as int)
                && v == spec_u32_le_bits(bytes@, off as int),
            None => true,
        },
))]
pub fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    if bytes.len() < 4 || off > (bytes.len()).saturating_sub(4) {
        return None;
    }
    let b0 = bytes[off];
    let b1 = bytes[off.saturating_add(1)];
    let b2 = bytes[off.saturating_add(2)];
    let b3 = bytes[off.saturating_add(3)];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32_le_bits_eq_arith(b0, b1, b2, b3);
    }
    Some(
        (b0 as u32)
            | ((b1 as u32) << 8)
            | ((b2 as u32) << 16)
            | ((b3 as u32) << 24),
    )
}

/// Checked little-endian `u64` reader (panic-free).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> (off as int) + 8 <= bytes@.len(),
        match res {
            Some(v) => v as int == spec_u64_le(bytes@, off as int)
                && v == spec_u64_le_bits(bytes@, off as int),
            None => true,
        },
))]
pub fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    if bytes.len() < 8 || off > (bytes.len()).saturating_sub(8) {
        return None;
    }
    let b0 = bytes[off];
    let b1 = bytes[off.saturating_add(1)];
    let b2 = bytes[off.saturating_add(2)];
    let b3 = bytes[off.saturating_add(3)];
    let b4 = bytes[off.saturating_add(4)];
    let b5 = bytes[off.saturating_add(5)];
    let b6 = bytes[off.saturating_add(6)];
    let b7 = bytes[off.saturating_add(7)];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u64_le_bits_eq_arith(b0, b1, b2, b3, b4, b5, b6, b7);
    }
    Some(
        (b0 as u64)
            | ((b1 as u64) << 8)
            | ((b2 as u64) << 16)
            | ((b3 as u64) << 24)
            | ((b4 as u64) << 32)
            | ((b5 as u64) << 40)
            | ((b6 as u64) << 48)
            | ((b7 as u64) << 56),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(end) => (e_phoff as int) + (e_phnum as int) * (ELF64_PHENTSIZE as int) == end as int
                && (end as int) <= u64::MAX as int,
            None => (e_phoff as int) + (e_phnum as int) * (ELF64_PHENTSIZE as int) > u64::MAX as int,
        },
))]
fn checked_phdr_table_end(e_phoff: u64, e_phnum: u16) -> Option<u64> {
    let table_bytes: u64 = match (e_phnum as u64).checked_mul(ELF64_PHENTSIZE as u64) {
        Some(v) => v,
        None => return None,
    };
    e_phoff.checked_add(table_bytes)
}

/// Parses and validates an ELF64 little-endian x86_64 header and verifies
/// that the program header table lies completely within `bytes`.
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
                && spec_u16_le(bytes@, 18) == EM_X86_64 as int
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
pub fn parse_elf64_header(bytes: &[u8]) -> Result<Elf64HeaderInfo, ElfCoreError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(ElfCoreError::TruncatedHeader);
    }
    if bytes[0] != 0x7f
        || bytes[1] != 0x45
        || bytes[2] != 0x4c
        || bytes[3] != 0x46
    {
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

    let e_type = match read_u16_le(bytes, 16) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_machine = match read_u16_le(bytes, 18) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    if e_machine != EM_X86_64 {
        return Err(ElfCoreError::BadMachine);
    }
    let e_version = match read_u32_le(bytes, 20) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    if e_version != EV_CURRENT as u32 {
        return Err(ElfCoreError::BadVersion);
    }
    let e_entry = match read_u64_le(bytes, 24) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_phoff = match read_u64_le(bytes, 32) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_shoff = match read_u64_le(bytes, 40) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_ehsize = match read_u16_le(bytes, 52) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    if e_ehsize as usize != ELF64_EHDR_SIZE {
        return Err(ElfCoreError::BadEhsize);
    }
    let e_phentsize = match read_u16_le(bytes, 54) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    if e_phentsize != ELF64_PHENTSIZE {
        return Err(ElfCoreError::BadPhentsize);
    }
    let e_phnum = match read_u16_le(bytes, 56) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    if e_phnum == PN_XNUM {
        return Err(ElfCoreError::ExtendedPhnum);
    }
    let e_shentsize = match read_u16_le(bytes, 58) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_shnum = match read_u16_le(bytes, 60) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };
    let e_shstrndx = match read_u16_le(bytes, 62) { Some(v) => v, None => return Err(ElfCoreError::TruncatedHeader) };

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

/// Validates `PT_LOAD` segment file/memory bounds, no-overflow guarantees,
/// strict W^X permissions, strictly ascending non-overlapping virtual ranges,
/// and pairwise 4 KiB page-disjointness for all non-empty segments.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_pt_load_geometry_valid(segs@, elf_len),
))]
pub fn validate_pt_load_geometry(segs: &[PtLoadEntry], elf_len: u64) -> Result<(), ElfCoreError> {
    let mut i: usize = 0;
    let mut prev_vaddr: u64 = 0;
    let mut prev_vend: u64 = 0;
    let mut has_nonempty: bool = false;
    #[cfg(verus_keep_ghost)]
    let mut last_nonempty_idx: usize = 0;
    let mut last_nonempty_end_page: u64 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= segs@.len(),
            forall|k: int| #![trigger segs@[k]]
                0 <= k < i ==>
                    segs@[k].p_filesz <= segs@[k].p_memsz
                    && (segs@[k].p_offset as int) + (segs@[k].p_filesz as int) <= (elf_len as int)
                    && (segs@[k].p_vaddr as int) + (segs@[k].p_memsz as int) <= u64::MAX as int
                    && (segs@[k].p_paddr as int) + (segs@[k].p_memsz as int) <= u64::MAX as int
                    && ((segs@[k].p_flags & PF_W) == 0u32 || (segs@[k].p_flags & PF_X) == 0u32),
            forall|a: int, b: int| #![trigger segs@[a], segs@[b]]
                0 <= a < b < i ==>
                    (segs@[a].p_vaddr as int) < (segs@[b].p_vaddr as int)
                    && (segs@[a].p_vaddr as int) + (segs@[a].p_memsz as int) <= (segs@[b].p_vaddr as int),
            forall|a: int, b: int| #![trigger segs@[a], segs@[b]]
                0 <= a < b < i && segs@[a].p_memsz > 0 && segs@[b].p_memsz > 0 ==>
                    spec_page_end(segs@[a].p_vaddr as int, segs@[a].p_memsz as int)
                        <= spec_page_start(segs@[b].p_vaddr as int),
            i > 0 ==> prev_vaddr == segs@[i - 1].p_vaddr,
            i > 0 ==> (prev_vend as int) == (segs@[i - 1].p_vaddr as int) + (segs@[i - 1].p_memsz as int),
            !has_nonempty ==> forall|k: int| #![trigger segs@[k]] 0 <= k < i ==> segs@[k].p_memsz == 0,
            has_nonempty ==> (
                (last_nonempty_idx as int) < i
                && segs@[last_nonempty_idx as int].p_memsz > 0
                && spec_page_end(
                    segs@[last_nonempty_idx as int].p_vaddr as int,
                    segs@[last_nonempty_idx as int].p_memsz as int,
                ) == ((last_nonempty_end_page as int) + 1) * 4096
                && forall|k: int| #![trigger segs@[k]]
                    0 <= k < i && segs@[k].p_memsz > 0 ==>
                        spec_page_end(segs@[k].p_vaddr as int, segs@[k].p_memsz as int)
                            <= ((last_nonempty_end_page as int) + 1) * 4096
            ),
        decreases segs@.len() - i,
    ))]
    while i < segs.len() {
        let seg = &segs[i];

        if seg.p_filesz > seg.p_memsz {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!(segs@[i as int].p_filesz <= segs@[i as int].p_memsz));
            }
            return Err(ElfCoreError::SegmentFileszExceedsMemsz);
        }
        let file_end = match seg.p_offset.checked_add(seg.p_filesz) {
            Some(end) => end,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((segs@[i as int].p_offset as int) + (segs@[i as int].p_filesz as int) > elf_len as int);
                }
                return Err(ElfCoreError::SegmentFileOutOfBounds);
            }
        };
        if file_end > elf_len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((segs@[i as int].p_offset as int) + (segs@[i as int].p_filesz as int) > elf_len as int);
            }
            return Err(ElfCoreError::SegmentFileOutOfBounds);
        }
        let vend = match seg.p_vaddr.checked_add(seg.p_memsz) {
            Some(end) => end,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((segs@[i as int].p_vaddr as int) + (segs@[i as int].p_memsz as int) > u64::MAX as int);
                }
                return Err(ElfCoreError::SegmentVaddrOverflow);
            }
        };
        if seg.p_paddr.checked_add(seg.p_memsz).is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((segs@[i as int].p_paddr as int) + (segs@[i as int].p_memsz as int) > u64::MAX as int);
            }
            return Err(ElfCoreError::SegmentPaddrOverflow);
        }
        if (seg.p_flags & PF_W) != 0 && (seg.p_flags & PF_X) != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!((segs@[i as int].p_flags & PF_W) == 0u32 || (segs@[i as int].p_flags & PF_X) == 0u32));
            }
            return Err(ElfCoreError::SegmentWxViolation);
        }

        if i > 0 && (seg.p_vaddr <= prev_vaddr || seg.p_vaddr < prev_vend) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let a = (i - 1) as int;
                let b = i as int;
                assert(0 <= a < b < segs@.len());
                assert(!((segs@[a].p_vaddr as int) < (segs@[b].p_vaddr as int)
                    && (segs@[a].p_vaddr as int) + (segs@[a].p_memsz as int) <= (segs@[b].p_vaddr as int)));
            }
            return Err(ElfCoreError::SegmentUnsortedOrPageOverlap);
        }

        if seg.p_memsz > 0 {
            let first_page: u64 = seg.p_vaddr / PAGE_SIZE;
            let last_page: u64 = vend.saturating_sub(1) / PAGE_SIZE;
            if has_nonempty && last_nonempty_end_page >= first_page {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let a = last_nonempty_idx as int;
                    let b = i as int;
                    assert(0 <= a < b < segs@.len());
                    assert(segs@[a].p_memsz > 0 && segs@[b].p_memsz > 0);
                    assert(spec_page_end(segs@[a].p_vaddr as int, segs@[a].p_memsz as int)
                        > spec_page_start(segs@[b].p_vaddr as int));
                }
                return Err(ElfCoreError::SegmentUnsortedOrPageOverlap);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_page_div_monotone(seg.p_vaddr as int, (vend - 1) as int);
                if has_nonempty {
                    assert(((last_nonempty_end_page as int) + 1) * 4096
                        <= spec_page_start(seg.p_vaddr as int));
                }
            }
            has_nonempty = true;
            #[cfg(verus_keep_ghost)]
            {
                last_nonempty_idx = i;
            }
            last_nonempty_end_page = last_page;
        }

        prev_vaddr = seg.p_vaddr;
        prev_vend = vend;
        i = i.saturating_add(1);
    }

    Ok(())
}

/// Validates static PVH physical placement: every segment has `p_paddr == p_vaddr`,
/// no physical address overflow, and all non-empty physical intervals are pairwise
/// strictly disjoint.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_pvh_physical_valid(segs@),
))]
pub fn validate_pvh_physical_placement(segs: &[PtLoadEntry]) -> Result<(), ElfCoreError> {
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= segs@.len(),
            forall|k: int| #![trigger segs@[k]]
                0 <= k < i ==>
                    segs@[k].p_paddr == segs@[k].p_vaddr
                    && (segs@[k].p_paddr as int) + (segs@[k].p_memsz as int) <= u64::MAX as int,
            forall|a: int, b: int| #![trigger segs@[a], segs@[b]]
                0 <= a < b < i && segs@[a].p_memsz > 0 && segs@[b].p_memsz > 0 ==>
                    (segs@[a].p_paddr as int) + (segs@[a].p_memsz as int) <= (segs@[b].p_paddr as int)
                    || (segs@[b].p_paddr as int) + (segs@[b].p_memsz as int) <= (segs@[a].p_paddr as int),
        decreases segs@.len() - i,
    ))]
    while i < segs.len() {
        let seg_i = &segs[i];
        if seg_i.p_paddr != seg_i.p_vaddr {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(segs@[i as int].p_paddr != segs@[i as int].p_vaddr);
            }
            return Err(ElfCoreError::PvhPaddrVaddrMismatch);
        }
        let end_i = match seg_i.p_paddr.checked_add(seg_i.p_memsz) {
            Some(end) => end,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((segs@[i as int].p_paddr as int) + (segs@[i as int].p_memsz as int) > u64::MAX as int);
                }
                return Err(ElfCoreError::SegmentPaddrOverflow);
            }
        };

        if seg_i.p_memsz > 0 {
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= j <= i < segs@.len(),
                    seg_i == &segs@[i as int],
                    (end_i as int) == (seg_i.p_paddr as int) + (seg_i.p_memsz as int),
                    seg_i.p_memsz > 0,
                    forall|k: int| #![trigger segs@[k]]
                        0 <= k < i ==>
                            segs@[k].p_paddr == segs@[k].p_vaddr
                            && (segs@[k].p_paddr as int) + (segs@[k].p_memsz as int) <= u64::MAX as int,
                    forall|a: int| #![trigger segs@[a]]
                        0 <= a < j && segs@[a].p_memsz > 0 ==>
                            (segs@[a].p_paddr as int) + (segs@[a].p_memsz as int) <= (seg_i.p_paddr as int)
                            || (end_i as int) <= (segs@[a].p_paddr as int),
                decreases i - j,
            ))]
            while j < i {
                let seg_j = &segs[j];
                if seg_j.p_memsz > 0 {
                    let end_j = seg_j.p_paddr.saturating_add(seg_j.p_memsz);
                    if !(end_j <= seg_i.p_paddr || end_i <= seg_j.p_paddr) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let a = j as int;
                            let b = i as int;
                            assert(0 <= a < b < segs@.len());
                            assert(segs@[a].p_memsz > 0 && segs@[b].p_memsz > 0);
                            assert(!((segs@[a].p_paddr as int) + (segs@[a].p_memsz as int) <= (segs@[b].p_paddr as int)
                                || (segs@[b].p_paddr as int) + (segs@[b].p_memsz as int) <= (segs@[a].p_paddr as int)));
                        }
                        return Err(ElfCoreError::PvhPhysicalOverlap);
                    }
                }
                j = j.saturating_add(1);
            }
        }

        i = i.saturating_add(1);
    }

    Ok(())
}

/// Binary-searches sorted non-overlapping `PT_LOAD` segments for the unique segment
/// wholly containing `[vaddr, vaddr + len)` and checks required/forbidden flags.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_load_sorted_nonoverlapping(segs@),
    ensures
        match res {
            Ok(idx) =>
                len > 0
                && idx < segs@.len()
                && spec_pt_load_contains(segs@[idx as int], vaddr as int, len as int)
                && (segs@[idx as int].p_flags & require_flags) == require_flags
                && (segs@[idx as int].p_flags & forbid_flags) == 0u32,
            Err(ElfCoreError::VaddrRangeOverflow) =>
                len > 0 && (vaddr as int) + (len as int) > u64::MAX as int,
            Err(ElfCoreError::VaddrNotContained) =>
                len == 0
                || ((vaddr as int) + (len as int) <= u64::MAX as int
                    && forall|j: int| #![trigger segs@[j]]
                        0 <= j < segs@.len() ==>
                            !spec_pt_load_contains(segs@[j], vaddr as int, len as int)),
            Err(ElfCoreError::SegmentFlagsMismatch) =>
                len > 0
                && exists|j: int| #![trigger segs@[j]]
                    0 <= j < segs@.len()
                    && spec_pt_load_contains(segs@[j], vaddr as int, len as int)
                    && ((segs@[j].p_flags & require_flags) != require_flags
                        || (segs@[j].p_flags & forbid_flags) != 0u32),
            Err(_) => false,
        },
))]
pub fn find_containing_pt_load(
    segs: &[PtLoadEntry],
    vaddr: u64,
    len: u64,
    require_flags: u32,
    forbid_flags: u32,
) -> Result<usize, ElfCoreError> {
    if len == 0 {
        return Err(ElfCoreError::VaddrNotContained);
    }
    let req_end = match vaddr.checked_add(len) {
        Some(end) => end,
        None => return Err(ElfCoreError::VaddrRangeOverflow),
    };

    let mut lo: usize = 0;
    let mut hi: usize = segs.len();

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_load_sorted_nonoverlapping(segs@),
            len > 0,
            (req_end as int) == (vaddr as int) + (len as int),
            0 <= lo <= hi <= segs@.len(),
            forall|j: int| #![trigger segs@[j]]
                0 <= j < lo ==>
                    (segs@[j].p_vaddr as int) + (segs@[j].p_memsz as int) <= (vaddr as int),
            forall|j: int| #![trigger segs@[j]]
                hi <= j < segs@.len() ==>
                    (vaddr as int) < (segs@[j].p_vaddr as int),
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
        let seg = &segs[mid];
        let seg_end = seg.p_vaddr.saturating_add(seg.p_memsz);

        if vaddr < seg.p_vaddr {
            hi = mid;
        } else if vaddr >= seg_end {
            lo = mid.saturating_add(1);
        } else {
            if req_end > seg_end {
                return Err(ElfCoreError::VaddrNotContained);
            }
            if (seg.p_flags & require_flags) != require_flags
                || (seg.p_flags & forbid_flags) != 0
            {
                return Err(ElfCoreError::SegmentFlagsMismatch);
            }
            return Ok(mid);
        }
    }

    Err(ElfCoreError::VaddrNotContained)
}

/// Standard System V ELF symbol hash (`_dl_elf_hash`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_sysv_hash(name@),
        (res & 0xf000_0000u32) == 0u32,
))]
pub fn elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 0;
    let mut i: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_zero_top_nibble();
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= name@.len(),
            h == spec_sysv_hash(name@.take(i as int)),
            (h & 0xf000_0000u32) == 0u32,
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        let b = name[i];
        let h1: u32 = (h << 4).wrapping_add(b as u32);
        let g: u32 = h1 & 0xf000_0000u32;
        let h2: u32 = if g != 0 { h1 ^ (g >> 24) } else { h1 };
        let next_h: u32 = h2 & !g;
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix_next = name@.take((i + 1) as int);
            assert(prefix_next.drop_last() =~= name@.take(i as int));
            assert(prefix_next.last() == b);
            assert(h1 == spec_wrapping_add_u32(h << 4u32, b as u32));
            assert(next_h == spec_sysv_hash_step(h, b));
            lemma_sysv_hash_top_nibble_zero(h, b);
        }
        h = next_h;
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(name@.take(name@.len() as int) =~= name@);
    }
    h
}

/// Standard GNU ELF symbol hash (`dl_new_hash` / DJB2).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_gnu_hash(name@),
))]
pub fn elf_gnu_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 5381;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= name@.len(),
            h == spec_gnu_hash(name@.take(i as int)),
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        let b = name[i];
        let h_mul: u32 = h.wrapping_mul(33u32);
        let next_h: u32 = h_mul.wrapping_add(b as u32);
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix_next = name@.take((i + 1) as int);
            assert(prefix_next.drop_last() =~= name@.take(i as int));
            assert(prefix_next.last() == b);
            assert(h_mul == spec_wrapping_mul_u32(h, 33u32));
            assert(next_h == spec_gnu_hash_step(h, b));
        }
        h = next_h;
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(name@.take(name@.len() as int) =~= name@);
    }
    h
}

/// Validates StaticPvh ELF64 `e_type == ET_EXEC`, PHDR table (rejecting `PT_DYNAMIC`,
/// `PT_INTERP`, `PT_TLS`, and executable `PT_GNU_STACK`), and SHDR table (allowing
/// stripped ELFs with `e_shoff == 0 && e_shnum == 0`, otherwise rejecting out-of-bounds
/// tables and `SHT_REL`/`SHT_RELA`/`SHT_RELR`/`SHT_DYNAMIC`) (`[P1-3]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_static_pvh_phdr_and_shdr_valid(bytes@, *hdr),
))]
pub fn validate_static_pvh_phdr_and_shdr(
    bytes: &[u8],
    hdr: &Elf64HeaderInfo,
) -> Result<(), ElfCoreError> {
    if hdr.e_type != ET_EXEC {
        return Err(ElfCoreError::StaticPvhRequiresEtExec);
    }
    let expected_phdr_end = match checked_phdr_table_end(hdr.e_phoff, hdr.e_phnum) {
        Some(end) => end,
        None => return Err(ElfCoreError::PhdrTableOutOfBounds),
    };
    let bytes_len: usize = bytes.len();
    if expected_phdr_end != hdr.phdr_table_end || hdr.phdr_table_end > bytes_len as u64 {
        return Err(ElfCoreError::PhdrTableOutOfBounds);
    }

    let phoff_usize: usize = hdr.e_phoff as usize;
    let phnum_usize: usize = hdr.e_phnum as usize;
    let phent_usize: usize = ELF64_PHENTSIZE as usize;

    let mut i: usize = 0;
    let mut ph_off: usize = phoff_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hdr.e_type == ET_EXEC,
            bytes_len == bytes@.len(),
            phnum_usize == hdr.e_phnum as usize,
            phent_usize == ELF64_PHENTSIZE as usize,
            phoff_usize as int == hdr.e_phoff as int,
            (hdr.e_phoff as int) + (hdr.e_phnum as int) * (ELF64_PHENTSIZE as int) == (hdr.phdr_table_end as int),
            (hdr.phdr_table_end as int) <= bytes_len as int,
            0 <= i <= phnum_usize,
            ph_off as int == (hdr.e_phoff as int) + (i as int) * (ELF64_PHENTSIZE as int),
            forall|k: int|
                0 <= k < i ==> #[trigger] spec_static_pvh_phdr_ok(bytes@, *hdr, k),
        decreases phnum_usize - i,
    ))]
    while i < phnum_usize {
        let p_type = match read_u32_le(bytes, ph_off) {
            Some(v) => v,
            None => return Err(ElfCoreError::PhdrTableOutOfBounds),
        };
        let p_flags = match read_u32_le(bytes, ph_off + 4) {
            Some(v) => v,
            None => return Err(ElfCoreError::PhdrTableOutOfBounds),
        };
        if p_type == PT_DYNAMIC || p_type == PT_INTERP || p_type == PT_TLS {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k = i as int;
                assert(0 <= k < hdr.e_phnum as int);
                assert(!spec_static_pvh_phdr_ok(bytes@, *hdr, k));
            }
            return Err(ElfCoreError::ForbiddenDynamicPhdr);
        }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0u32 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k = i as int;
                assert(0 <= k < hdr.e_phnum as int);
                assert(!spec_static_pvh_phdr_ok(bytes@, *hdr, k));
            }
            return Err(ElfCoreError::ExecutableGnuStack);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_static_pvh_phdr_ok(bytes@, *hdr, i as int));
        }
        ph_off = ph_off + phent_usize;
        i = i + 1;
    }

    if hdr.e_shoff == 0u64 && hdr.e_shnum == 0u16 {
        return Ok(());
    }

    if hdr.e_shoff == 0u64 || hdr.e_shnum == 0u16 || hdr.e_shentsize != ELF64_SHENTSIZE {
        return Err(ElfCoreError::ShdrTableOutOfBounds);
    }
    let sh_bytes: u64 = match (hdr.e_shnum as u64).checked_mul(ELF64_SHENTSIZE as u64) {
        Some(v) => v,
        None => return Err(ElfCoreError::ShdrTableOutOfBounds),
    };
    let sh_end: u64 = match hdr.e_shoff.checked_add(sh_bytes) {
        Some(v) => v,
        None => return Err(ElfCoreError::ShdrTableOutOfBounds),
    };
    if sh_end > bytes_len as u64 {
        return Err(ElfCoreError::ShdrTableOutOfBounds);
    }

    let shoff_usize: usize = hdr.e_shoff as usize;
    let shnum_usize: usize = hdr.e_shnum as usize;
    let shent_usize: usize = ELF64_SHENTSIZE as usize;

    let mut j: usize = 0;
    let mut sh_off: usize = shoff_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hdr.e_type == ET_EXEC,
            bytes_len == bytes@.len(),
            spec_static_pvh_phdrs_valid(bytes@, *hdr),
            hdr.e_shoff > 0u64,
            hdr.e_shnum > 0u16,
            hdr.e_shentsize == ELF64_SHENTSIZE,
            shnum_usize == hdr.e_shnum as usize,
            shent_usize == ELF64_SHENTSIZE as usize,
            shoff_usize as int == hdr.e_shoff as int,
            (hdr.e_shoff as int) + (hdr.e_shnum as int) * (ELF64_SHENTSIZE as int) <= bytes_len as int,
            0 <= j <= shnum_usize,
            sh_off as int == (hdr.e_shoff as int) + (j as int) * (ELF64_SHENTSIZE as int),
            forall|k: int|
                0 <= k < j ==> #[trigger] spec_static_pvh_shdr_ok(bytes@, *hdr, k),
        decreases shnum_usize - j,
    ))]
    while j < shnum_usize {
        let sh_type = match read_u32_le(bytes, sh_off + 4) {
            Some(v) => v,
            None => return Err(ElfCoreError::ShdrTableOutOfBounds),
        };
        if sh_type == SHT_REL || sh_type == SHT_RELA || sh_type == SHT_RELR || sh_type == SHT_DYNAMIC {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k = j as int;
                assert(0 <= k < hdr.e_shnum as int);
                assert(!spec_static_pvh_shdr_ok(bytes@, *hdr, k));
            }
            return Err(ElfCoreError::ForbiddenRelocOrDynamicShdr);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_static_pvh_shdr_ok(bytes@, *hdr, j as int));
        }
        sh_off = sh_off + shent_usize;
        j = j + 1;
    }

    Ok(())
}

/// Validates DynamicCarrier ELF64 `e_type ∈ {ET_DYN, ET_EXEC}` and 4 KiB page congruence
/// `(p_offset & 0xfff) == (p_vaddr & 0xfff)` across all `PT_LOAD` segments (`[P1-3]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_dynamic_carrier_valid(*hdr, pt_loads@),
))]
pub fn validate_dynamic_carrier_header_and_pt_loads(
    hdr: &Elf64HeaderInfo,
    pt_loads: &[PtLoadEntry],
) -> Result<(), ElfCoreError> {
    if hdr.e_type != ET_DYN && hdr.e_type != ET_EXEC {
        return Err(ElfCoreError::BadElfType);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hdr.e_type == ET_DYN || hdr.e_type == ET_EXEC,
            0 <= i <= pt_loads@.len(),
            forall|k: int| #![trigger pt_loads@[k]]
                0 <= k < i ==> (pt_loads@[k].p_offset & 0xfffu64) == (pt_loads@[k].p_vaddr & 0xfffu64),
        decreases pt_loads@.len() - i,
    ))]
    while i < pt_loads.len() {
        let seg = &pt_loads[i];
        if (seg.p_offset & 0xfffu64) != (seg.p_vaddr & 0xfffu64) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((pt_loads@[i as int].p_offset & 0xfffu64) != (pt_loads@[i as int].p_vaddr & 0xfffu64));
            }
            return Err(ElfCoreError::SegmentPageCongruenceViolation);
        }
        i = i.saturating_add(1);
    }
    Ok(())
}
