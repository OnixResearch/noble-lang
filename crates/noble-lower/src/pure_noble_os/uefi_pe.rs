#![forbid(unsafe_code)]
//! Zero-C11 bare-metal UEFI PE32+ emitter and self-audit (`--uefi`).

use noble_ssa::nssa_call_ir::CallError;

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, DispKind::*, Gpr::*, MemWidth::*,
    OsBridgeInst::*, PortIoWidth, SibScale::*, StringOp::*, WordWidth::*,
};

use super::asm_bridge::TrampolineAsm;
use super::elf_layout::{read_u16_le, read_u32_le, write_u16_le, write_u32_le, write_u64_le};
use super::layout::*;

// ============================================================================
// 4E. Zero-C11 Bare-Metal UEFI PE32+ Emitter (`--uefi`)
// ============================================================================

/// Assemble 100% position-independent x86-64 UEFI `efi_main(rcx=ImageHandle, rdx=SystemTable) -> EFI_STATUS`
/// (MS x64 ABI -> System V AMD64 ABI bridge) that boots live under real EDK2/OVMF UEFI firmware:
/// initializes COM1 (`0x3F8`), resolves `.data` `os_world` + `io_buf` via `RIP`-relative `lea`,
/// invokes the embedded `41,219 B` Lean-proved `os_pure_kernel_step` (`BOOT_INIT` + interactive
/// COM1 serial shell loop), prints `NOBLE_UEFI_SHUTDOWN`, and powers off cleanly via ACPI S5
/// (`outw 0x604, 0x2000`) / `SystemTable->RuntimeServices->ResetSystem(EfiResetShutdown=2, 0, 0, NULL)`.
pub fn assemble_uefi_efi_main() -> Result<Vec<u8>, CallError> {
    let mut a = TrampolineAsm::with_capacity(UEFI_KERNEL_OFFSET_IN_TEXT);

    // 1. Prologue: save MS x64 callee-saved regs (rbx, rbp, rdi, rsi, r12..r15).
    //    On entry rsp % 16 == 8; 8 pushes -> rsp % 16 == 8; sub rsp, 40 -> rsp % 16 == 0 + 32 B shadow space.
    a.insts(&[
        PushReg(Rbx),
        PushReg(Rbp),
        PushReg(Rdi),
        PushReg(Rsi),
        PushReg(R12),
        PushReg(R13),
        PushReg(R14),
        PushReg(R15),
        AluRI8 { width: W64, op: Sub, dst: Rsp, imm8: 40 },
        MovRR { width: U64, dst: R15, src: Rdx },
        Cli,
        Cld,
    ])?;

    // 2. RIP-relative pointers to .data: r14 = &os_world, rbp = &io_buf (zero fixed physical addresses!)
    let next_rva_r14 = UEFI_TEXT_RVA + (a.pos() as u32) + 7;
    let disp_r14 = (UEFI_DATA_RVA as i64 - next_rva_r14 as i64) as i32;
    a.inst(Lea { is_64: true, dst: R14, mem: BridgeMem::RipRel { disp32: disp_r14 } })?;

    let next_rva_rbp = UEFI_TEXT_RVA + (a.pos() as u32) + 7;
    let disp_rbp = ((UEFI_DATA_RVA + 16_384) as i64 - next_rva_rbp as i64) as i32;
    a.inst(Lea { is_64: true, dst: Rbp, mem: BridgeMem::RipRel { disp32: disp_rbp } })?;

    // 3. Initialize COM1 (0x3F8, 115200 8N1, FIFO enabled) via compact (dl, al) table
    a.inst(Lea { is_64: true, dst: Rsi, mem: BridgeMem::RipRel { disp32: 0 } })?;
    let disp_com1_tbl = a.pos() - 4;
    a.insts(&[
        MovImm16 { dst: Rdx, imm16: 0x0300 },
        PushImm8(7),
        PopReg(Rcx),
    ])?;
    let com1_loop = a.pos();
    a.insts(&[
        StringInst { rep: false, op: Lods, width: U8 },
        MovRR { width: U8, dst: Rdx, src: Rax },
        StringInst { rep: false, op: Lods, width: U8 },
        OutDx { width: PortIoWidth::U8 },
    ])?;
    a.emit_loop_rel8_to(com1_loop)?; // loop com1_loop (exits with rcx == 0!)

    // 4. Boot Init: os_pure_kernel_step(os_world, io_buf, BOOT_INIT=0, arg=0) + drain_tx
    //    (rcx is already 0 from com1_loop!)
    a.inst(AluRR { width: W32, op: Bxor, dst: Rdx, src: Rdx })?;
    let call_boot_step = a.emit_call_rel32_placeholder()?;

    // 5. Main Interactive COM1 Serial Loop (exact parity with PVH trampoline; dh == 0x03 from drain_tx)
    let main_loop = a.pos();
    a.inst(AluRR { width: W32, op: Bxor, dst: Rbx, src: Rbx })?;

    let rx_wait = a.pos();
    a.insts(&[
        MovImm8 { dst: Rdx, imm8: 0xfd },
        InDx { is_32: false },
        TestAlImm8(1),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait)?; // jz rx_wait
    a.insts(&[
        MovImm8 { dst: Rdx, imm8: 0xf8 },
        InDx { is_32: false },
        CmpAlImm8(0x0d),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait)?; // je rx_wait
    a.inst(CmpAlImm8(0x0a))?;
    let je_rx_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?; // je rx_done
    a.inst(CmpR8Imm8 { lhs: Rbx, imm8: 0xff })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Uge), rx_wait)?; // jae rx_wait
    a.insts(&[
        StoreMem { width: U8, mem: BridgeMem::Sib { base: Rbp, idx: Rbx, scale: Scale1, disp: Disp8(8) }, src: Rax },
        IncReg { is_64: false, reg: Rbx },
    ])?;
    a.emit_jmp_rel8_to(rx_wait)?; // jmp rx_wait

    // rx_done:
    a.patch_rel8_here(je_rx_done)?;
    a.insts(&[
        StoreMem { width: U64, mem: BridgeMem::BaseDisp { base: Rbp, disp: Disp8(0) }, src: Rbx },
        PushImm8(1),
        PopReg(Rdx),
        MovRR { width: U32, dst: Rcx, src: Rbx },
    ])?;
    let call_shell_step = a.emit_call_rel32_placeholder()?;
    a.inst(TestRR { width: U8, lhs: Rbx, rhs: Rbx })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), main_loop)?; // jz main_loop

    // 6. Clean UEFI Shutdown: print "NOBLE_UEFI_SHUTDOWN\n", flush COM1, ACPI S5 + ResetSystem
    a.inst(Lea { is_64: true, dst: Rsi, mem: BridgeMem::RipRel { disp32: 0 } })?;
    let disp_shutdown_str = a.pos() - 4;
    a.inst(MovImm8 { dst: Rcx, imm8: 0x14 })?;
    let call_drain_shutdown = a.emit_call_rel32_placeholder()?;

    // Flush COM1 transmitter (LSR.TEMT bit 6 == 1)
    a.inst(MovImm8 { dst: Rdx, imm8: 0xfd })?;
    let flush_wait = a.pos();
    a.insts(&[
        InDx { is_32: false },
        TestAlImm8(0x40),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), flush_wait)?; // jz flush_wait

    // ACPI S5 poweroff (QEMU PIIX4/Q35)
    a.emit_outw_imm(0x0604, 0x2000)?;

    // UEFI SystemTable->RuntimeServices->ResetSystem(EfiResetShutdown=2, 0, 0, NULL)
    a.insts(&[
        LoadMem { width: U64, dst: Rax, mem: BridgeMem::BaseDisp { base: R15, disp: Disp8(88) } },
        PushImm8(2),
        PopReg(Rcx),
        AluRR { width: W32, op: Bxor, dst: Rdx, src: Rdx },
        AluRR { width: W32, op: Bxor, dst: R8, src: R8 },
        AluRR { width: W32, op: Bxor, dst: R9, src: R9 },
        CallMem64 { mem: BridgeMem::BaseDisp { base: Rax, disp: Disp8(104) } },
    ])?;

    // Fallback halt loop
    let halt_off = a.pos();
    a.insts(&[
        Cli,
        Hlt,
    ])?;
    a.emit_jmp_rel8_to(halt_off)?;

    // 7. Helper: step_and_drain(edx=op, rcx=arg) -> ebx=action; drains io_buf[8..8+tx_len] to COM1
    a.patch_call_rel32_here(call_boot_step)?;
    a.patch_call_rel32_here(call_shell_step)?;
    a.insts(&[
        MovRR { width: U64, dst: Rdi, src: R14 },
        MovRR { width: U64, dst: Rsi, src: Rbp },
        PushReg(Rbx),
    ])?;
    let next_rva_call = UEFI_TEXT_RVA + (a.pos() as u32) + 5;
    let rel_call = (UEFI_KERNEL_RVA as i64 - next_rva_call as i64) as i32;
    a.insts(&[
        CallRel32 { rel32: rel_call },
        PopReg(Rdx),
        MovRR { width: U32, dst: Rbx, src: Rax },
        MovRR { width: U64, dst: Rsi, src: Rbp },
        StringInst { rep: false, op: Lods, width: U64 },
        XchgAcc { is_64: true, reg: Rcx },
        MovImm32Z { dst: Rax, imm32: 0x00000200 },
        CmpRR { width: W64, lhs: Rcx, rhs: Rax },
        Cmovcc64 { cc: Ugt, dst: Rcx, src: Rax },
    ])?;

    // Alternate entry: drain_tx_buf(rsi=ptr, rcx=len) -> unconditionally leaves rcx=0, dh=0x03
    a.patch_call_rel32_here(call_drain_shutdown)?;
    a.inst(MovImm16 { dst: Rdx, imm16: 0x03fd })?;
    let jrcxz_done = a.emit_jrcxz_rel8_placeholder()?; // jrcxz done
    let tx_loop = a.pos();
    a.insts(&[
        MovImm8 { dst: Rdx, imm8: 0xfd },
        InDx { is_32: false },
        TestAlImm8(0x20),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), tx_loop)?; // jz tx_loop
    a.insts(&[
        StringInst { rep: false, op: Lods, width: U8 },
        MovImm8 { dst: Rdx, imm8: 0xf8 },
        OutDx { width: PortIoWidth::U8 },
    ])?;
    a.emit_loop_rel8_to(tx_loop)?; // loop tx_loop
    a.patch_rel8_here(jrcxz_done)?;
    a.inst(Ret)?;

    // 8. Embedded read-only data inside `.text` stub slot (strictly R+X, RIP-relative)
    a.patch_call_rel32_here(disp_com1_tbl)?;
    a.emit_rodata(&[
        0xf9, 0x00, // IER = 0 (polling mode)
        0xfb, 0x80, // LCR = 0x80 (DLAB = 1)
        0xf8, 0x01, // DLL = 1 (115200 baud)
        0xf9, 0x00, // DLM = 0
        0xfb, 0x03, // LCR = 0x03 (8N1, DLAB = 0)
        0xfa, 0xc7, // FCR = 0xC7 (FIFO enable + clear)
        0xfc, 0x03, // MCR = 0x03 (DTR | RTS)
    ]);

    a.patch_call_rel32_here(disp_shutdown_str)?;
    a.emit_rodata(b"NOBLE_UEFI_SHUTDOWN\n");

    if a.code.len() > UEFI_KERNEL_OFFSET_IN_TEXT {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            format!(
                "UEFI efi_main ({} B) exceeds {} B stub slot",
                a.code.len(),
                UEFI_KERNEL_OFFSET_IN_TEXT
            ),
        ));
    }
    Ok(a.code)
}

/// Emit a spec-valid, strict W^X x86-64 UEFI PE32+ executable (`*.efi`) directly in pure Rust
/// (**0 C11, 0 Clang, 0 `lld-link`**) embedding the `41,219 B` Lean-proved `os_pure_kernel_step`.
pub fn emit_uefi_pe32_plus(efi_main: &[u8], verified_kernel: &[u8]) -> Result<Vec<u8>, CallError> {
    if efi_main.len() > UEFI_KERNEL_OFFSET_IN_TEXT {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            "efi_main exceeds 0x100 slot",
        ));
    }
    if verified_kernel.len() != EXPECTED_PURE_OS_KERNEL_LEN {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            format!(
                "verified kernel len {} != expected {}",
                verified_kernel.len(),
                EXPECTED_PURE_OS_KERNEL_LEN
            ),
        ));
    }

    let mut pe = vec![0u8; UEFI_PE_TOTAL_BYTES];

    // 1. DOS Header (0x00..0x40): "MZ" + e_lfanew = 0x80
    write_u16_le(&mut pe, 0x00, UEFI_PE_DOS_MAGIC);
    write_u32_le(&mut pe, 0x3c, UEFI_PE_LFANEW);

    // 2. PE Signature (0x80..0x84): "PE\0\0"
    let pe_off = UEFI_PE_LFANEW as usize;
    pe[pe_off..pe_off + 4].copy_from_slice(&UEFI_PE_SIGNATURE);

    // 3. COFF File Header (0x84..0x98, 20 B)
    let coff = pe_off + 4;
    write_u16_le(&mut pe, coff, UEFI_COFF_MACHINE_AMD64); // Machine = AMD64
    write_u16_le(&mut pe, coff + 2, 2); // NumberOfSections = 2 (.text, .data)
    write_u32_le(&mut pe, coff + 4, 0); // TimeDateStamp = 0 (deterministic)
    write_u32_le(&mut pe, coff + 8, 0); // PointerToSymbolTable
    write_u32_le(&mut pe, coff + 12, 0); // NumberOfSymbols
    write_u16_le(&mut pe, coff + 16, 240); // SizeOfOptionalHeader = 240 (PE32+ + 16 data dirs)
    write_u16_le(&mut pe, coff + 18, UEFI_COFF_CHARACTERISTICS);

    // 4. Optional Header PE32+ (0x98..0x188, 240 B)
    let opt = coff + 20;
    write_u16_le(&mut pe, opt, UEFI_OPT_MAGIC_PE32_PLUS); // Magic = 0x020B
    pe[opt + 2] = 1; // MajorLinkerVersion
    pe[opt + 3] = 0; // MinorLinkerVersion
    write_u32_le(&mut pe, opt + 4, UEFI_TEXT_RAW_SIZE); // SizeOfCode
    write_u32_le(&mut pe, opt + 8, UEFI_DATA_RAW_SIZE); // SizeOfInitializedData
    write_u32_le(&mut pe, opt + 12, 0); // SizeOfUninitializedData
    write_u32_le(&mut pe, opt + 16, UEFI_TEXT_RVA); // AddressOfEntryPoint = 0x1000
    write_u32_le(&mut pe, opt + 20, UEFI_TEXT_RVA); // BaseOfCode = 0x1000
    write_u64_le(&mut pe, opt + 24, UEFI_IMAGE_BASE); // ImageBase
    write_u32_le(&mut pe, opt + 32, UEFI_SECTION_ALIGNMENT); // SectionAlignment = 4096
    write_u32_le(&mut pe, opt + 36, UEFI_FILE_ALIGNMENT); // FileAlignment = 512
    write_u16_le(&mut pe, opt + 44, 1); // MajorImageVersion
    write_u32_le(&mut pe, opt + 56, UEFI_SIZE_OF_IMAGE); // SizeOfImage
    write_u32_le(&mut pe, opt + 60, UEFI_SIZE_OF_HEADERS); // SizeOfHeaders = 512
    write_u32_le(&mut pe, opt + 64, 0); // CheckSum
    write_u16_le(&mut pe, opt + 68, UEFI_SUBSYSTEM_EFI_APPLICATION); // Subsystem = 10 EFI_APPLICATION
    write_u16_le(&mut pe, opt + 70, 0x0100); // DllCharacteristics = NX_COMPAT
    write_u64_le(&mut pe, opt + 72, 0x10000); // SizeOfStackReserve
    write_u64_le(&mut pe, opt + 80, 0x4000); // SizeOfStackCommit
    write_u64_le(&mut pe, opt + 88, 0x10000); // SizeOfHeapReserve
    write_u64_le(&mut pe, opt + 96, 0x1000); // SizeOfHeapCommit
    write_u32_le(&mut pe, opt + 104, 0); // LoaderFlags
    write_u32_le(&mut pe, opt + 108, 16); // NumberOfRvaAndSizes = 16

    // 5. Section Headers (0x188..0x1D8, 2 * 40 B)
    let sh0 = opt + 240;
    pe[sh0..sh0 + 8].copy_from_slice(b".text\0\0\0");
    write_u32_le(&mut pe, sh0 + 8, UEFI_TEXT_VSIZE);
    write_u32_le(&mut pe, sh0 + 12, UEFI_TEXT_RVA);
    write_u32_le(&mut pe, sh0 + 16, UEFI_TEXT_RAW_SIZE);
    write_u32_le(&mut pe, sh0 + 20, UEFI_TEXT_RAW_OFFSET);
    write_u32_le(&mut pe, sh0 + 36, UEFI_SCN_TEXT_CHARS); // CODE | EXECUTE | READ (NO WRITE!)

    let sh1 = sh0 + 40;
    pe[sh1..sh1 + 8].copy_from_slice(b".data\0\0\0");
    write_u32_le(&mut pe, sh1 + 8, UEFI_DATA_VSIZE);
    write_u32_le(&mut pe, sh1 + 12, UEFI_DATA_RVA);
    write_u32_le(&mut pe, sh1 + 16, UEFI_DATA_RAW_SIZE);
    write_u32_le(&mut pe, sh1 + 20, UEFI_DATA_RAW_OFFSET);
    write_u32_le(&mut pe, sh1 + 36, UEFI_SCN_DATA_CHARS); // INITIALIZED_DATA | READ | WRITE (NO EXECUTE!)

    // 6. `.text` raw section: int3 trap sled + efi_main at +0x000 + Lean-proved os_pure_kernel_step at +0x100
    let text_start = UEFI_TEXT_RAW_OFFSET as usize;
    let text_end = text_start + UEFI_TEXT_RAW_SIZE as usize;
    pe[text_start..text_end].fill(0xcc);
    pe[text_start..text_start + efi_main.len()].copy_from_slice(efi_main);
    let kern_start = text_start + UEFI_KERNEL_OFFSET_IN_TEXT;
    pe[kern_start..kern_start + verified_kernel.len()].copy_from_slice(verified_kernel);

    // 7. `.data` raw section: zero-initialized os_world (16 KiB) + io_buf (4 KiB)
    Ok(pe)
}

/// Fail-closed PE32+ header, strict W^X, and embedded Lean-proved kernel BLAKE3 self-audit for `--uefi`.
pub fn audit_uefi_pe32_plus(pe: &[u8], expected_kernel: &[u8]) -> Result<(), CallError> {
    if pe.len() < UEFI_SIZE_OF_HEADERS as usize {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "UEFI PE32+ image truncated",
        ));
    }
    if read_u16_le(pe, 0x00)? != UEFI_PE_DOS_MAGIC {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid DOS MZ magic",
        ));
    }
    let lfanew = read_u32_le(pe, 0x3c)? as usize;
    if lfanew != UEFI_PE_LFANEW as usize || pe[lfanew..lfanew + 4] != UEFI_PE_SIGNATURE {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid e_lfanew or PE signature",
        ));
    }

    let coff = lfanew + 4;
    let machine = read_u16_le(pe, coff)?;
    let num_sections = read_u16_le(pe, coff + 2)? as usize;
    let opt_size = read_u16_le(pe, coff + 16)? as usize;
    let chars = read_u16_le(pe, coff + 18)?;
    if machine != UEFI_COFF_MACHINE_AMD64
        || num_sections != 2
        || opt_size != 240
        || chars != UEFI_COFF_CHARACTERISTICS
    {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid COFF AMD64 header",
        ));
    }

    let opt = coff + 20;
    let magic = read_u16_le(pe, opt)?;
    let entry_rva = read_u32_le(pe, opt + 16)?;
    let sec_align = read_u32_le(pe, opt + 32)?;
    let file_align = read_u32_le(pe, opt + 36)?;
    let subsystem = read_u16_le(pe, opt + 68)?;
    if magic != UEFI_OPT_MAGIC_PE32_PLUS
        || entry_rva != UEFI_TEXT_RVA
        || sec_align != UEFI_SECTION_ALIGNMENT
        || file_align != UEFI_FILE_ALIGNMENT
        || subsystem != UEFI_SUBSYSTEM_EFI_APPLICATION
    {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid PE32+ Optional Header or non-EFI_APPLICATION subsystem",
        ));
    }

    let mut text_raw_off: Option<usize> = None;
    let mut saw_data = false;
    for idx in 0..num_sections {
        let sh = opt + opt_size + idx * 40;
        let name = &pe[sh..sh + 8];
        let raw_size = read_u32_le(pe, sh + 16)? as usize;
        let raw_ptr = read_u32_le(pe, sh + 20)? as usize;
        let scn_chars = read_u32_le(pe, sh + 36)?;

        if raw_ptr
            .checked_add(raw_size)
            .is_none_or(|end| end > pe.len())
        {
            return Err(CallError::new(
                "E_PURE_OS_UEFI_AUDIT",
                "PE32+ section exceeds image bounds",
            ));
        }
        // Strict W^X across every section!
        if (scn_chars & (UEFI_SCN_MEM_WRITE | UEFI_SCN_MEM_EXECUTE))
            == (UEFI_SCN_MEM_WRITE | UEFI_SCN_MEM_EXECUTE)
        {
            return Err(CallError::new(
                "E_PURE_OS_UEFI_WX_VIOLATION",
                format!("PE32+ section {idx} violates strict W^X"),
            ));
        }
        if name == b".text\0\0\0" {
            if scn_chars != UEFI_SCN_TEXT_CHARS {
                return Err(CallError::new(
                    "E_PURE_OS_UEFI_WX_VIOLATION",
                    ".text section must be strictly CODE | EXECUTE | READ (no WRITE)",
                ));
            }
            text_raw_off = Some(raw_ptr);
        } else if name == b".data\0\0\0" {
            if scn_chars != UEFI_SCN_DATA_CHARS {
                return Err(CallError::new(
                    "E_PURE_OS_UEFI_WX_VIOLATION",
                    ".data section must be strictly INITIALIZED_DATA | READ | WRITE (no EXECUTE)",
                ));
            }
            saw_data = true;
        }
    }

    let text_off = text_raw_off
        .ok_or_else(|| CallError::new("E_PURE_OS_UEFI_AUDIT", "missing .text section"))?;
    if !saw_data {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "missing .data section",
        ));
    }

    let kern_start = text_off + UEFI_KERNEL_OFFSET_IN_TEXT;
    let payload = &pe[kern_start..kern_start + expected_kernel.len()];
    if payload != expected_kernel
        || blake3::hash(payload).to_hex().as_str() != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
    {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "UEFI PE32+ .text os_pure_kernel_step payload or BLAKE3 mismatch",
        ));
    }

    Ok(())
}

