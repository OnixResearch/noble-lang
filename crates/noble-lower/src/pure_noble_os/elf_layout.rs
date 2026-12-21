#![forbid(unsafe_code)]
//! Static 4-level 4 KiB W^X page tables, GDT/IDT, PVH ELF64 emitters & loader-view self-audits.

use noble_ssa::nssa_call_ir::CallError;

use super::asm_bridge::nos4_idt_stub_delta;
use super::layout::*;

// ============================================================================
// 3. Static 4-Level 4 KiB W^X Page Tables + 64-bit GDT + PVH ELF64 Emission
// ============================================================================

pub(super) fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

pub(super) fn write_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

pub(super) fn write_u16_le(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

pub(super) fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, CallError> {
    let slice = buf
        .get(off..off + 2)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u16 read"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

pub(super) fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, CallError> {
    let slice = buf
        .get(off..off + 4)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u32 read"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

pub(super) fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, CallError> {
    let slice = buf
        .get(off..off + 8)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u64 read"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

pub(super) fn populate_static_wx_page_tables_and_gdt(rw_segment: &mut [u8]) {
    debug_assert_eq!(rw_segment.len(), RW_LOAD_FILESZ);

    // Page 0 of RW segment (0x0020_C000): PML4
    // Entry 0 -> PDPT at 0x0020_D000 (P=1, RW=1, NX=0; strict W^X enforced at leaf PTEs)
    write_u64_le(rw_segment, 0, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 of RW segment (0x0020_D000): PDPT
    // Entry 0 -> PD at 0x0020_E000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 of RW segment (0x0020_E000): PD
    // Entry 0: 0x0000_0000..0x0020_0000 (2 MiB identity page, P=1, RW=1, PS=1, NX=1) for PVH boot info
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 0x0020_0000..0x0040_0000 -> 4 KiB PT at 0x0020_F000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 of RW segment (0x0020_F000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..12 (0x0020_0000..0x0020_C000): strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..12usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 12..27 (0x0020_C000..0x0021_B000): strict hardware R+W+NX (P=1, RW=1, NX=1)
    for i in 12..27usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 27 (0x0021_B000): UNMAPPED P=0 hardware stack guard page (remains 0)
    write_u64_le(rw_segment, pt_off + 27 * 8, 0);

    // Pages 28..32 (0x0021_C000..0x0022_0000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in 28..32usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 of RW segment (0x0021_0000): 64-bit GDT + GDTR descriptor
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at 0x0021_0018 (limit = 23, base = 0x0021_0000)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, GDT_VADDR);
}

pub(super) fn emit_pvh_elf64(trampoline: &[u8], verified_kernel: &[u8]) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!("trampoline size {} exceeds page-0 budget", trampoline.len()),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > RX_LOAD_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "verified kernel size {} overflows PT_LOAD[0] ({})",
                verified_kernel.len(),
                RX_LOAD_SIZE
            ),
        ));
    }

    let mut elf = vec![0u8; PURE_OS_ELF_TOTAL_BYTES];

    // ------------------------------------------------------------------------
    // ELF64 Header (64 B)
    // ------------------------------------------------------------------------
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1); // e_version
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR); // e_entry
    write_u64_le(&mut elf, 32, 64); // e_phoff
    write_u64_le(&mut elf, 40, 0); // e_shoff (pure loader-view, zero sections)
    write_u32_le(&mut elf, 48, 0); // e_flags
    write_u16_le(&mut elf, 52, 64); // e_ehsize
    write_u16_le(&mut elf, 54, 56); // e_phentsize
    write_u16_le(&mut elf, 56, 3); // e_phnum: PT_LOAD[0] RX, PT_LOAD[1] RW, PT_NOTE PVH
    write_u16_le(&mut elf, 58, 0); // e_shentsize
    write_u16_le(&mut elf, 60, 0); // e_shnum
    write_u16_le(&mut elf, 62, 0); // e_shstrndx

    // ------------------------------------------------------------------------
    // Program Headers (3 * 56 B starting at offset 64)
    // ------------------------------------------------------------------------
    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + XEN note + 41,219 B Lean-proved kernel
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT + os_world + io_buf + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY (type = 18, owner = "Xen\0", entry = 0x0020_0000)
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // ------------------------------------------------------------------------
    // PT_LOAD[0] Payload (0x1000..0xD000): int3 trap-filled, then trampoline + note + verified kernel
    // ------------------------------------------------------------------------
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc); // int3 trap sled in unused RX space

    // Trampoline at 0x0020_0000
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    // XEN_ELFNOTE_PHYS32_ENTRY at 0x0020_0F00 (file offset 0x1F00)
    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4); // n_namesz = 4 ("Xen\0")
    write_u32_le(&mut elf, note_off + 4, 4); // n_descsz = 4 (u32 phys32 entry)
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY); // type = 18
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    // Lean-proved 41,219 B Pure Noble OS kernel at 0x0020_1000
    let kernel_file_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kernel_file_off..kernel_file_off + verified_kernel.len()].copy_from_slice(verified_kernel);

    // ------------------------------------------------------------------------
    // PT_LOAD[1] Payload (0xD000..0x12000): Static 4-level W^X page tables + 64-bit GDT
    // ------------------------------------------------------------------------
    let rw_start = RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + RW_LOAD_FILESZ;
    populate_static_wx_page_tables_and_gdt(&mut elf[rw_start..rw_end]);

    Ok(elf)
}

// ============================================================================
// 4. Fail-Closed Post-Emission Loader-View & W^X Self-Audit
// ============================================================================

/// Strictly audit the emitted PVH ELF64 binary (loader-view headers, 0 W+X `PT_LOAD`s,
/// valid `XEN_ELFNOTE_PHYS32_ENTRY`, exact 41,219 B Lean-proved kernel payload at
/// `0x0020_1000`, and static 4-level W^X + unmapped stack guard page-table invariants).
pub fn audit_pure_noble_os_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel_bytes: &[u8],
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid ELF64 little-endian identification header",
        ));
    }
    if read_u16_le(elf_bytes, 16)? != ET_EXEC || read_u16_le(elf_bytes, 18)? != EM_X86_64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "expected ET_EXEC + EM_X86_64",
        ));
    }
    if read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected e_entry (expected 0x00200000)",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum == 0 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid program header table geometry",
        ));
    }

    let mut load_ranges: Vec<(u64, u64)> = Vec::new();
    let mut exec_ranges: Vec<(u64, u64, usize)> = Vec::new();
    let mut rw_page_table_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff
            .checked_add(idx * phentsize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let p_align = read_u64_le(elf_bytes, base + 48)?;

        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment file range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                format!("segment {idx} exceeds ELF file bounds"),
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("PT_LOAD[{idx}] violates W^X (flags=0x{p_flags:x})"),
                    ));
                }
                if p_vaddr != p_paddr
                    || !p_vaddr.is_multiple_of(PAGE_SIZE as u64)
                    || !p_offset.is_multiple_of(PAGE_SIZE as u64)
                    || p_align != PAGE_SIZE as u64
                    || p_memsz < p_filesz
                {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("PT_LOAD[{idx}] failed 4 KiB identity alignment/size check"),
                    ));
                }
                let v_end = p_vaddr
                    .checked_add(p_memsz)
                    .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "vaddr overflow"))?;
                for &(prev_lo, prev_hi) in &load_ranges {
                    if p_vaddr < prev_hi && prev_lo < v_end {
                        return Err(CallError::new(
                            "E_PURE_OS_ELF_AUDIT",
                            format!("PT_LOAD[{idx}] overlaps previous PT_LOAD"),
                        ));
                    }
                }
                load_ranges.push((p_vaddr, v_end));
                if (p_flags & PF_X) != 0 {
                    exec_ranges.push((p_vaddr, p_vaddr + p_filesz, p_offset as usize));
                } else if (p_flags & PF_W) != 0 && p_vaddr == PML4_VADDR {
                    rw_page_table_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20 {
                    let namesz = read_u32_le(note, 0)?;
                    let descsz = read_u32_le(note, 4)?;
                    let n_type = read_u32_le(note, 8)?;
                    if namesz == 4
                        && descsz == 4
                        && n_type == XEN_ELFNOTE_PHYS32_ENTRY
                        && &note[12..16] == XEN_NOTE_OWNER
                    {
                        pvh_entry32 = Some(read_u32_le(note, 16)?);
                    }
                }
            }
            _ => {}
        }
    }

    // Verify valid PT_NOTE PVH entry inside executable PT_LOAD
    let entry32 = pvh_entry32.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing XEN_ELFNOTE_PHYS32_ENTRY (type=18, owner=\"Xen\\0\")",
        )
    })?;
    if u64::from(entry32) != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            format!("unexpected PVH phys32 entry 0x{entry32:08x}"),
        ));
    }

    // Extract and verify the exact 41,219 B Lean-proved kernel payload at 0x0020_1000
    let (rx_lo, rx_hi, rx_file_off) = exec_ranges
        .iter()
        .copied()
        .find(|&(lo, hi, _)| {
            KERNEL_TEXT_VADDR >= lo
                && KERNEL_TEXT_VADDR + (expected_kernel_bytes.len() as u64) <= hi
        })
        .ok_or_else(|| {
            CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "executable PT_LOAD missing 0x00201000 kernel range",
            )
        })?;
    let _ = rx_hi;
    let payload_off = rx_file_off + (KERNEL_TEXT_VADDR - rx_lo) as usize;
    let payload = &elf_bytes[payload_off..payload_off + expected_kernel_bytes.len()];
    if payload != expected_kernel_bytes {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "emitted ELF bytes at 0x00201000 do not match Lean-proved kernel bytes",
        ));
    }
    let payload_b3 = blake3::hash(payload).to_hex().to_string();
    if payload_b3 != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            format!(
                "emitted kernel payload BLAKE3 `{payload_b3}` != expected `{EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3}`"
            ),
        ));
    }

    // Verify static 4-level W^X + P=0 stack guard page table invariants
    let pt_base_off = rw_page_table_off.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "missing RW PT_LOAD segment at 0x0020C000 containing static page tables",
        )
    })?;
    let pt_off = pt_base_off + 3 * PAGE_SIZE;
    for i in 0..12usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0 check"),
            ));
        }
    }
    for i in 12..27usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + 27 * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("stack guard page 0x0021B000 PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in 28..32usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4B. NOS-4 Static 4-Level W^X Page Tables + GDT + 64-bit IDT + PVH ELF64
// ============================================================================

pub(super) fn populate_nos4_static_wx_page_tables_gdt_idt(rw_segment: &mut [u8], idt_stubs_off: usize) {
    debug_assert_eq!(rw_segment.len(), NOS4_RW_LOAD_FILESZ);

    // Page 0 (0x0020_E000): PML4 -> PDPT at 0x0020_F000
    write_u64_le(rw_segment, 0, NOS4_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0020_F000): PDPT -> PD at 0x0021_0000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS4_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_0000): PD
    // Entry 0: 0..2 MiB identity RW+NX (PVH boot info)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 2..4 MiB -> 4 KiB PT at 0x0021_1000
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS4_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_1000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..14 (0x0020_0000..0x0020_E000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS4_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 14..54 (0x0020_E000..0x0023_6000): strict R+W+NX (P=1, RW=1, NX=1)
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 54 (0x0023_6000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 55..59 (0x0023_7000..0x0023_B000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_2000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at +0x18 (0x0021_2018)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS4_GDT_VADDR);
    // IDTR at +0x28 (0x0021_2028): limit = 32*16 - 1 = 511, base = 0x0021_2100
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS4_IDT_VADDR);

    // 32 x 16-byte 64-bit Interrupt Gates at +0x100 (0x0021_2100..0x0021_2300)
    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008); // 64-bit code selector
        rw_segment[off + 4] = 0x00; // IST = 0
        rw_segment[off + 5] = 0x8e; // Present | DPL=0 | 64-bit Interrupt Gate
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }
}

pub(super) fn emit_nos4_pvh_elf64(
    trampoline: &[u8],
    verified_kernel: &[u8],
    net_frame_kernel: &[u8],
    blk_ring_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_NOS4_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-4 trampoline size {} exceeds page-0 budget",
                trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if net_frame_kernel.len() > PAGE_SIZE || blk_ring_kernel.len() > PAGE_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "extra Lean-proved kernel exceeds 4 KiB page slot",
        ));
    }

    let mut elf = vec![0u8; NOS4_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 48,444 B Lean-proved kernels (10 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT/IDT + os_world + VirtIO DMA + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS4_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS4_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS4_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + note + 3 Lean-proved kernel images
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS4_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let k_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[k_off..k_off + verified_kernel.len()].copy_from_slice(verified_kernel);
    let nf_off = rx_start + NOS4_NET_FRAME_OFFSET_IN_RX;
    elf[nf_off..nf_off + net_frame_kernel.len()].copy_from_slice(net_frame_kernel);
    let br_off = rx_start + NOS4_BLK_RING_OFFSET_IN_RX;
    elf[br_off..br_off + blk_ring_kernel.len()].copy_from_slice(blk_ring_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 64-bit IDT
    let rw_start = NOS4_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS4_RW_LOAD_FILESZ;
    populate_nos4_static_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], idt_stubs_off);

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 3-kernel BLAKE3, and 64-bit IDT self-audit for NOS-4.
pub fn audit_nos4_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel: &[u8],
    expected_net_frame: &[u8],
    expected_blk_ring: &[u8],
    idt_stubs_off: usize,
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-4 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-4 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-4 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-4 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS4_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RW segment"))?;

    // Verify all 3 Lean-proved kernel payloads & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 3] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            expected_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            expected_net_frame,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            expected_blk_ring,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-4 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs + P=0 guard page
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS4_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-4 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates point to exact exception stubs in Page 0
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-4 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4C. NOS-7 Static 4-Level W^X Page Tables + GDT + IDT + Config + PVH ELF64
// ============================================================================

pub(super) fn populate_nos7_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    idt_stubs_off: usize,
    cfg_page: &[u8; PAGE_SIZE],
) {
    debug_assert_eq!(rw_segment.len(), NOS7_RW_LOAD_FILESZ);

    // Page 0 (0x0021_2000): PML4 -> PDPT at 0x0021_3000
    write_u64_le(rw_segment, 0, NOS7_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0021_3000): PDPT -> PD at 0x0021_4000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS7_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_4000): PD
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS7_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_5000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..18 (0x0020_0000..0x0021_2000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS7_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 18..63 (0x0021_2000..0x0023_F000): strict R+W+NX (includes CODE_STAGE at page 62!)
    for i in NOS7_RX_LOAD_PAGES..NOS7_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 63 (0x0023_F000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS7_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 64..68 (0x0024_0000..0x0024_4000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS7_STACK_GUARD_PAGE_IDX + 1)..(NOS7_RX_LOAD_PAGES + NOS7_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_6000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS7_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS7_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5 (0x0021_7000): NOS-7 static config data page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(cfg_page);
}

pub(super) struct Nos7ElfPayloads<'a> {
    pub(super) trampoline: &'a [u8],
    pub(super) verified_kernel: &'a [u8],
    pub(super) net_frame_kernel: &'a [u8],
    pub(super) blk_ring_kernel: &'a [u8],
    pub(super) blake3_auth_kernel: &'a [u8],
    pub(super) cap_policy_kernel: &'a [u8],
    pub(super) smp_sched_kernel: &'a [u8],
    pub(super) cfg_page: &'a [u8; PAGE_SIZE],
    pub(super) idt_stubs_off: usize,
}

pub(super) fn emit_nos7_pvh_elf64(p: &Nos7ElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-7 trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if p.net_frame_kernel.len() > PAGE_SIZE
        || p.blk_ring_kernel.len() > PAGE_SIZE
        || p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.cap_policy_kernel.len() > PAGE_SIZE
        || p.smp_sched_kernel.len() > 2 * PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "NOS-7 extra Lean-proved kernel exceeds page slot",
        ));
    }

    let mut elf = vec![0u8; NOS7_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 62,988 B Lean-proved kernels (13 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS7_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS7_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + staging + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS7_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS7_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS7_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS7_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS7_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + all 6 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS7_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (NOS4_NET_FRAME_OFFSET_IN_RX, p.net_frame_kernel),
        (NOS4_BLK_RING_OFFSET_IN_RX, p.blk_ring_kernel),
        (NOS7_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (NOS7_CAP_POLICY_OFFSET_IN_RX, p.cap_policy_kernel),
        (NOS7_SMP_SCHED_CODE_OFFSET_IN_RX, p.smp_sched_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    // PT_LOAD[1] RW payload: static W^X page tables + GDT + IDT + NOS-7 config page
    let rw_start = NOS7_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS7_RW_LOAD_FILESZ;
    populate_nos7_static_wx_page_tables_gdt_idt_cfg(
        &mut elf[rw_start..rw_end],
        p.idt_stubs_off,
        p.cfg_page,
    );

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 6-slot (13-kernel) BLAKE3, unseen-capsule-absent-from-RX,
/// and 64-bit IDT self-audit for NOS-7.
pub(super) fn audit_nos7_pvh_elf(elf_bytes: &[u8], p: &Nos7ElfPayloads<'_>) -> Result<(), CallError> {
    if elf_bytes.len() < 64
        || elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-7 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-7 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "NOS-7 segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-7 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-7 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS7_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid NOS-7 XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-7 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-7 RW segment"))?;

    // Verify the unseen Code-Over-Wire kernel bytes are NOT present anywhere inside PT_LOAD[0]!
    let rx_slice = &elf_bytes[rx_off..rx_off + NOS7_RX_LOAD_SIZE];
    if rx_slice
        .windows(9)
        .any(|w| w == &NOS7_UNSEEN_CAPSULE_CODE[..9])
    {
        return Err(CallError::new(
            "E_PURE_OS_CAPSULE_IN_RX",
            "unseen Code-Over-Wire capsule bytes MUST NOT exist in PT_LOAD[0]",
        ));
    }

    // Verify all 6 Lean-proved kernel slots (13 kernels total) & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 6] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            p.verified_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            p.net_frame_kernel,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            p.blk_ring_kernel,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
        (
            "os_blake3_auth",
            NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
            p.blake3_auth_kernel,
            EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        ),
        (
            "os_cap_policy",
            NOS7_CAP_POLICY_OFFSET_IN_RX,
            p.cap_policy_kernel,
            EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3,
        ),
        (
            "os_smp_sched",
            NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
            p.smp_sched_kernel,
            EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-7 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs (including staging page 62 strictly RW+NX and guard page 63 P=0)
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS7_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS7_RX_LOAD_PAGES..NOS7_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS7_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-7 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS7_STACK_GUARD_PAGE_IDX + 1)..(NOS7_RX_LOAD_PAGES + NOS7_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates point to exact exception stubs in Page 0
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (p.idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-7 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4D. NOS-10 Static 4-Level W^X Page Tables + GDT + IDT + Config + PVH ELF64
// ============================================================================

pub(super) fn populate_nos10_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    idt_stubs_off: usize,
    cfg_page: &[u8; PAGE_SIZE],
) {
    debug_assert_eq!(rw_segment.len(), NOS10_RW_LOAD_FILESZ);

    // Page 0 (0x0021_5000): PML4 -> PDPT at 0x0021_6000
    write_u64_le(rw_segment, 0, NOS10_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0021_6000): PDPT -> PD at 0x0021_7000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS10_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_7000): PD
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS10_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_8000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..21 (0x0020_0000..0x0021_5000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS10_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 21..37 (0x0021_5000..0x0022_5000): strict R+W+NX
    for i in NOS10_RX_LOAD_PAGES..NOS10_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 37 (0x0022_5000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS10_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 38..42 (0x0022_6000..0x0022_A000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS10_STACK_GUARD_PAGE_IDX + 1)..(NOS10_RX_LOAD_PAGES + NOS10_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_9000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS10_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS10_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5 (0x0021_A000): NOS-10 static config data page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(cfg_page);
}

pub(super) struct Nos10ElfPayloads<'a> {
    pub(super) trampoline: &'a [u8],
    pub(super) verified_kernel: &'a [u8],
    pub(super) net_frame_kernel: &'a [u8],
    pub(super) blk_ring_kernel: &'a [u8],
    pub(super) blake3_auth_kernel: &'a [u8],
    pub(super) cap_policy_kernel: &'a [u8],
    pub(super) smp_sched_kernel: &'a [u8],
    pub(super) aead_chacha_kernel: &'a [u8],
    pub(super) merkle_cafs_kernel: &'a [u8],
    pub(super) gossip_peer_kernel: &'a [u8],
    pub(super) cfg_page: &'a [u8; PAGE_SIZE],
    pub(super) idt_stubs_off: usize,
}

pub(super) fn emit_nos10_pvh_elf64(p: &Nos10ElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-10 trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if p.net_frame_kernel.len() > PAGE_SIZE
        || p.blk_ring_kernel.len() > PAGE_SIZE
        || p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.cap_policy_kernel.len() > PAGE_SIZE
        || p.smp_sched_kernel.len() > 2 * PAGE_SIZE
        || p.aead_chacha_kernel.len() > PAGE_SIZE
        || p.merkle_cafs_kernel.len() > 2 * PAGE_SIZE
        || p.gossip_peer_kernel.len() > PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "NOS-10 extra Lean-proved kernel exceeds page slot",
        ));
    }

    let mut elf = vec![0u8; NOS10_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 75,205 B Lean-proved kernels (16 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS10_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS10_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS10_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS10_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS10_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS10_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS10_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + all 9 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS10_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (NOS4_NET_FRAME_OFFSET_IN_RX, p.net_frame_kernel),
        (NOS4_BLK_RING_OFFSET_IN_RX, p.blk_ring_kernel),
        (NOS7_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (NOS7_CAP_POLICY_OFFSET_IN_RX, p.cap_policy_kernel),
        (NOS7_SMP_SCHED_CODE_OFFSET_IN_RX, p.smp_sched_kernel),
        (NOS10_AEAD_CHACHA_OFFSET_IN_RX, p.aead_chacha_kernel),
        (NOS10_MERKLE_CAFS_OFFSET_IN_RX, p.merkle_cafs_kernel),
        (NOS10_GOSSIP_PEER_OFFSET_IN_RX, p.gossip_peer_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    let rw_start = NOS10_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS10_RW_LOAD_FILESZ;
    populate_nos10_static_wx_page_tables_gdt_idt_cfg(
        &mut elf[rw_start..rw_end],
        p.idt_stubs_off,
        p.cfg_page,
    );

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 9-slot (16-kernel) BLAKE3, and 64-bit IDT self-audit for NOS-10.
pub(super) fn audit_nos10_pvh_elf(elf_bytes: &[u8], p: &Nos10ElfPayloads<'_>) -> Result<(), CallError> {
    if elf_bytes.len() < 64
        || elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-10 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-10 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "NOS-10 segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-10 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-10 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS10_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid NOS-10 XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-10 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-10 RW segment"))?;

    // Verify all 9 Lean-proved kernel slots (16 kernels total = 75,205 B) & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 9] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            p.verified_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            p.net_frame_kernel,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            p.blk_ring_kernel,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
        (
            "os_blake3_auth",
            NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
            p.blake3_auth_kernel,
            EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        ),
        (
            "os_cap_policy",
            NOS7_CAP_POLICY_OFFSET_IN_RX,
            p.cap_policy_kernel,
            EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3,
        ),
        (
            "os_smp_sched",
            NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
            p.smp_sched_kernel,
            EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3,
        ),
        (
            "os_aead_chacha",
            NOS10_AEAD_CHACHA_OFFSET_IN_RX,
            p.aead_chacha_kernel,
            EXPECTED_OS_AEAD_CHACHA_RAW_TEXT_BLAKE3,
        ),
        (
            "os_merkle_cafs",
            NOS10_MERKLE_CAFS_OFFSET_IN_RX,
            p.merkle_cafs_kernel,
            EXPECTED_OS_MERKLE_CAFS_RAW_TEXT_BLAKE3,
        ),
        (
            "os_gossip_peer",
            NOS10_GOSSIP_PEER_OFFSET_IN_RX,
            p.gossip_peer_kernel,
            EXPECTED_OS_GOSSIP_PEER_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-10 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs + P=0 stack guard page
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS10_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS10_RX_LOAD_PAGES..NOS10_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS10_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-10 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS10_STACK_GUARD_PAGE_IDX + 1)..(NOS10_RX_LOAD_PAGES + NOS10_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (p.idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-10 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4D2. Round 5 Track 3 (`--r5-hw`) Static 4 KiB W^X Page Tables + PVH ELF64
// ============================================================================

pub(super) struct R5HwElfPayloads<'a> {
    pub(super) trampoline: &'a [u8],
    pub(super) verified_kernel: &'a [u8],
    pub(super) blake3_auth_kernel: &'a [u8],
    pub(super) nvme_queue_kernel: &'a [u8],
    pub(super) gpu_compositor_kernel: &'a [u8],
    pub(super) cfg_page: &'a [u8; PAGE_SIZE],
    pub(super) idt_stubs_off: usize,
    pub(super) irq0_off: usize,
    pub(super) irq_spurious_off: usize,
}

pub(super) fn r5_hw_idt_target(p: &R5HwElfPayloads<'_>, vec: usize) -> u64 {
    let off = if vec < NOS4_IDT_VECTORS {
        p.idt_stubs_off + nos4_idt_stub_delta(vec)
    } else if vec == 0x20 {
        p.irq0_off
    } else {
        p.irq_spurious_off
    };
    RX_LOAD_VADDR + off as u64
}

pub(super) fn populate_r5_hw_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    p: &R5HwElfPayloads<'_>,
) {
    debug_assert_eq!(rw_segment.len(), R5_RW_LOAD_FILESZ);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, R5_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        R5_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );
    // Page 2: PD (0..2 MiB RW+NX 2 MiB; 2..4 MiB -> 4 KiB PT)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        R5_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..15 (0x0020_0000..0x0020_F000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..R5_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 15..48 (0x0020_F000..0x0023_0000): strict R+W+NX
    for i in R5_RX_LOAD_PAGES..R5_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 48 (0x0023_0000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + R5_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 49..53 (0x0023_1000..0x0023_5000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (R5_STACK_GUARD_PAGE_IDX + 1)..(R5_RX_LOAD_PAGES + R5_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: 64-bit GDT + GDTR + IDTR + 48-entry 64-bit IDT (0..31 exceptions + 32 IRQ0 + 33..47 PIC)
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, R5_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (R5_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, R5_IDT_VADDR);

    for vec in 0..R5_IDT_VECTORS {
        let handler_vaddr = r5_hw_idt_target(p, vec);
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5: R5-HW static config page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(p.cfg_page);
}

pub(super) fn emit_r5_hw_pvh_elf64(p: &R5HwElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "R5-HW trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > R5_BLAKE3_AUTH_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_blake3_auth page",
        ));
    }
    if p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.nvme_queue_kernel.len() > PAGE_SIZE
        || p.gpu_compositor_kernel.len() > PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "R5-HW extra Lean-proved kernel exceeds 4 KiB page slot",
        ));
    }

    let mut elf = vec![0u8; R5_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 52,610 B Lean-proved kernels (11 kernels)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, R5_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, R5_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, R5_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, R5_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, R5_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, R5_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, R5_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + 4 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + R5_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (R5_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (R5_NVME_QUEUE_OFFSET_IN_RX, p.nvme_queue_kernel),
        (R5_GPU_COMPOSITOR_OFFSET_IN_RX, p.gpu_compositor_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    let rw_start = R5_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + R5_RW_LOAD_FILESZ;
    populate_r5_hw_static_wx_page_tables_gdt_idt_cfg(&mut elf[rw_start..rw_end], p);

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 4-slot (11-kernel) BLAKE3, and 48-vector 64-bit IDT self-audit for R5-HW.
pub(super) fn audit_r5_hw_pvh_elf(elf_bytes: &[u8], p: &R5HwElfPayloads<'_>) -> Result<(), CallError> {
    const PT_DYNAMIC: u32 = 2;
    const PT_INTERP: u32 = 3;

    if elf_bytes.len() != R5_ELF_TOTAL_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_ELF_SIZE",
            format!(
                "R5-HW ELF size {} != expected {}",
                elf_bytes.len(),
                R5_ELF_TOTAL_BYTES
            ),
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
    {
        return Err(CallError::new("E_PURE_OS_ELF_HEADER", "invalid ELF64 header"));
    }
    if read_u16_le(elf_bytes, 16)? != ET_EXEC || read_u16_le(elf_bytes, 18)? != EM_X86_64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_HEADER",
            "R5-HW ELF must be static ET_EXEC + EM_X86_64",
        ));
    }
    if read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_HEADER",
            "R5-HW ELF unexpected e_entry (expected RX_LOAD_VADDR)",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_PHNUM",
            format!("expected 3 program headers of 56 B, got {phnum} x {phentsize} B"),
        ));
    }

    let mut phys_load_ranges: Vec<(u64, u64)> = Vec::new();
    let mut exec_load_segs: Vec<(u64, u64, usize)> = Vec::new();
    let mut rw_load_segs: Vec<(u64, u64, usize)> = Vec::new();

    for i in 0..phnum {
        let off = phoff
            .checked_add(i * phentsize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, off)?;
        let p_flags = read_u32_le(elf_bytes, off + 4)?;
        let p_offset = read_u64_le(elf_bytes, off + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, off + 16)?;
        let p_paddr = read_u64_le(elf_bytes, off + 24)?;
        let p_filesz = read_u64_le(elf_bytes, off + 32)?;
        let p_memsz = read_u64_le(elf_bytes, off + 40)?;
        let p_align = read_u64_le(elf_bytes, off + 48)?;

        if p_type == PT_DYNAMIC || p_type == PT_INTERP {
            return Err(CallError::new(
                "E_PURE_OS_DYNAMIC_FORBIDDEN",
                format!("R5-HW static PVH ELF forbids PT_DYNAMIC/PT_INTERP (p_type={p_type})"),
            ));
        }

        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment file range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                format!("segment {i} exceeds ELF file bounds"),
            ));
        }

        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                return Err(CallError::new(
                    "E_PURE_OS_WX_VIOLATION",
                    format!("PT_LOAD[{i}] has W+X flags 0x{p_flags:x}"),
                ));
            }
            if p_paddr != p_vaddr
                || !p_vaddr.is_multiple_of(PAGE_SIZE as u64)
                || !p_offset.is_multiple_of(PAGE_SIZE as u64)
                || p_align != PAGE_SIZE as u64
                || p_memsz < p_filesz
            {
                return Err(CallError::new(
                    "E_PURE_OS_ELF_AUDIT",
                    format!("PT_LOAD[{i}] failed identity p_paddr==p_vaddr / alignment / size check"),
                ));
            }
            let p_end = p_paddr
                .checked_add(p_memsz)
                .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "p_paddr + p_memsz overflow"))?;
            for &(prev_lo, prev_hi) in &phys_load_ranges {
                if p_paddr < prev_hi && prev_lo < p_end {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("PT_LOAD[{i}] physical range overlaps previous PT_LOAD"),
                    ));
                }
            }
            phys_load_ranges.push((p_paddr, p_end));

            let v_file_end = p_vaddr
                .checked_add(p_filesz)
                .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "p_vaddr + p_filesz overflow"))?;
            if (p_flags & PF_X) != 0 {
                exec_load_segs.push((p_vaddr, v_file_end, p_offset as usize));
            } else if (p_flags & PF_W) != 0 {
                rw_load_segs.push((p_vaddr, v_file_end, p_offset as usize));
            }
        }
    }

    // Resolve each kernel slot strictly through the validated executable PT_LOAD table (never hardcoded file offsets)
    let resolve_vaddr_slice = |segs: &[(u64, u64, usize)], vaddr: u64, len: usize, label: &str| -> Result<&[u8], CallError> {
        let end_vaddr = vaddr
            .checked_add(len as u64)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", format!("{label} vaddr overflow")))?;
        let &(seg_lo, _seg_hi, seg_file_off) = segs
            .iter()
            .find(|&&(lo, hi, _)| vaddr >= lo && end_vaddr <= hi)
            .ok_or_else(|| {
                CallError::new(
                    "E_PURE_OS_ELF_AUDIT",
                    format!("R5-HW validated PT_LOAD table missing {label} at 0x{vaddr:08x}"),
                )
            })?;
        let file_off = seg_file_off + (vaddr - seg_lo) as usize;
        Ok(&elf_bytes[file_off..file_off + len])
    };

    for (label, vaddr, expected) in [
        ("os_pure_kernel", KERNEL_TEXT_VADDR, p.verified_kernel),
        ("os_blake3_auth", R5_BLAKE3_AUTH_VADDR, p.blake3_auth_kernel),
        ("os_nvme_queue", R5_NVME_QUEUE_VADDR, p.nvme_queue_kernel),
        ("os_gpu_compositor", R5_GPU_COMPOSITOR_VADDR, p.gpu_compositor_kernel),
    ] {
        let actual = resolve_vaddr_slice(&exec_load_segs, vaddr, expected.len(), label)?;
        if blake3::hash(actual) != blake3::hash(expected) {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("R5-HW loader-view {label} at 0x{vaddr:08x} failed BLAKE3 self-audit"),
            ));
        }
    }

    // Verify strict 4 KiB W^X page tables + P=0 stack guard page via validated RW PT_LOAD
    let pt_bytes = resolve_vaddr_slice(&rw_load_segs, R5_PT_VADDR, PAGE_SIZE, "R5_PT")?;
    for i in 0..R5_RX_LOAD_PAGES {
        let pte = read_u64_le(pt_bytes, i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PT_WX",
                format!("R5-HW RX page {i} PTE 0x{pte:016x} violates strict R+X"),
            ));
        }
    }
    let guard_pte = read_u64_le(pt_bytes, R5_STACK_GUARD_PAGE_IDX * 8)?;
    if guard_pte != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("R5-HW stack guard page PTE 0x{guard_pte:016x} must be 0"),
        ));
    }

    // Verify all 48 64-bit IDT gates (0..31 exceptions + 32 PIT IRQ0 + 33..47 PIC) via validated RW PT_LOAD
    let idt_bytes = resolve_vaddr_slice(&rw_load_segs, R5_IDT_VADDR, R5_IDT_VECTORS * 16, "R5_IDT")?;
    for vec in 0..R5_IDT_VECTORS {
        let off = vec * 16;
        let lo = u64::from(read_u16_le(idt_bytes, off)?);
        let sel = read_u16_le(idt_bytes, off + 2)?;
        let attr = idt_bytes[off + 5];
        let mid = u64::from(read_u16_le(idt_bytes, off + 6)?);
        let hi = u64::from(read_u32_le(idt_bytes, off + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = r5_hw_idt_target(p, vec);
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "R5-HW IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

