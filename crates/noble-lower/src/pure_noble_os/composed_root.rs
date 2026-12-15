#![forbid(unsafe_code)]
//! Wave 2 Track 2C: Pure Composed-Root Zero-Bypass PVH Target.

use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, CodeBodySubrange, SwLinkCalleeInput, SwLinkInputTable,
    UntrustedSwLinkSpec,
};
use serde::{Deserialize, Serialize};

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, DataSegReg::*, DispKind::*, Gpr::*, MemWidth::*,
    OsBridgeInst::*, PortIoWidth, StringOp::*, WordWidth::*, ZxSrcWidth,
};

use super::asm_bridge::{
    emit_nos4_com1_putc, emit_nos4_idt_stubs, emit_nos4_poweroff, nos4_idt_stub_delta,
    TrampolineAsm,
};
use crate::store_world_emit::{
    compile_store_world_ssa_to_linked_elf, compile_store_world_ssa_with_link_inputs,
};
use super::elf_layout::{
    read_u16_le, read_u32_le, read_u64_le, write_u16_le, write_u32_le, write_u64_le,
};
use super::layout::*;

// ============================================================================
// 6. Wave 2 Track 2C: Pure Composed-Root Zero-Bypass PVH Target
//    (`os_step_root_exec` -> `os_cap_arena_exec` + `os_gpu_compositor_auth_exec` + `os_nvme_queue_exec`)
// ============================================================================

/// Placement of one linked non-root subsystem child inside the composed-root PVH `PT_LOAD[0]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComposedRootCalleePlacement {
    pub name: String,
    pub fn_name: String,
    pub vaddr: u64,
    pub target_offset_in_linked: usize,
    pub byte_len: usize,
    pub raw_text_blake3: String,
}

/// Complete in-memory compiled Pure Noble OS Composed-Root (`os_step_root_exec`) PVH ELF64 image.
///
/// Enforces Astra 6.2's single-root zero-bypass discipline:
/// - Linked strictly via untrusted [`SwLinkInputTable`] (ZERO synthetic proof records).
/// - Hardware bridge emits **ZERO** direct calls to any non-root subsystem; EVERY exit from
///   the bridge targets ONLY exact `os_step_vaddr` (`KERNEL_TEXT_VADDR`).
#[derive(Clone, Debug)]
pub struct CompiledComposedRootOsImage {
    pub elf_bytes: Vec<u8>,
    pub bridge_bytes: Vec<u8>,
    pub pm32_boot_len: usize,
    pub idt_entry_vaddrs: Vec<u64>,
    pub linked_kernel_bytes: Vec<u8>,
    pub root_caller_len: usize,
    pub os_step_vaddr: u64,
    pub rx_load_pages: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

pub(super) struct ComposedRootLayout {
    rx_load_pages: usize,
    rx_load_size: usize,
    rw_load_vaddr: u64,
    rw_load_file_offset: u64,
    rw_load_filesz: usize,
    rw_load_memsz: usize,
    rw_load_mem_pages: usize,
    elf_total_bytes: usize,
    pml4_vaddr: u64,
    pdpt_vaddr: u64,
    pd_vaddr: u64,
    pt_vaddr: u64,
    gdt_vaddr: u64,
    gdtr_vaddr: u64,
    idtr_vaddr: u64,
    idt_vaddr: u64,
    os_world_vaddr: u64,
    io_buf_vaddr: u64,
    stack_guard_page_idx: usize,
    stack_top_vaddr: u64,
}

impl ComposedRootLayout {
    fn for_linked_kernel_len(linked_len: usize) -> Result<Self, CallError> {
        if linked_len == 0 {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "composed-root linked kernel must be non-empty",
            ));
        }
        let kernel_pages = linked_len.div_ceil(PAGE_SIZE);
        let rx_load_pages = 1 + kernel_pages;
        let rw_load_file_pages = 5usize; // PML4, PDPT, PD, PT, GDT+IDT
        let rw_load_mem_pages = 15usize; // 5 tables + 4 os_world + 1 io_buf + 1 guard + 4 stack
        if rx_load_pages + rw_load_mem_pages > 512 {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                format!(
                    "composed-root total pages {} exceeds single 4 KiB PT capacity (512)",
                    rx_load_pages + rw_load_mem_pages
                ),
            ));
        }
        let rx_load_size = rx_load_pages * PAGE_SIZE;
        let rw_load_vaddr = RX_LOAD_VADDR + rx_load_size as u64;
        let rw_load_file_offset = RX_LOAD_FILE_OFFSET + rx_load_size as u64;
        let rw_load_filesz = rw_load_file_pages * PAGE_SIZE;
        let rw_load_memsz = rw_load_mem_pages * PAGE_SIZE;
        let elf_total_bytes = RX_LOAD_FILE_OFFSET as usize + rx_load_size + rw_load_filesz;

        let pml4_vaddr = rw_load_vaddr;
        let pdpt_vaddr = rw_load_vaddr + PAGE_SIZE as u64;
        let pd_vaddr = rw_load_vaddr + (2 * PAGE_SIZE) as u64;
        let pt_vaddr = rw_load_vaddr + (3 * PAGE_SIZE) as u64;
        let gdt_vaddr = rw_load_vaddr + (4 * PAGE_SIZE) as u64;
        let gdtr_vaddr = gdt_vaddr + 0x18;
        let idtr_vaddr = gdt_vaddr + 0x28;
        let idt_vaddr = gdt_vaddr + 0x100;
        let os_world_vaddr = rw_load_vaddr + (5 * PAGE_SIZE) as u64;
        let io_buf_vaddr = rw_load_vaddr + (9 * PAGE_SIZE) as u64;
        let stack_guard_page_idx = rx_load_pages + 10;
        let stack_top_vaddr = rw_load_vaddr + (15 * PAGE_SIZE) as u64;

        Ok(Self {
            rx_load_pages,
            rx_load_size,
            rw_load_vaddr,
            rw_load_file_offset,
            rw_load_filesz,
            rw_load_memsz,
            rw_load_mem_pages,
            elf_total_bytes,
            pml4_vaddr,
            pdpt_vaddr,
            pd_vaddr,
            pt_vaddr,
            gdt_vaddr,
            gdtr_vaddr,
            idtr_vaddr,
            idt_vaddr,
            os_world_vaddr,
            io_buf_vaddr,
            stack_guard_page_idx,
            stack_top_vaddr,
        })
    }
}

pub(super) struct CompiledComposedRootKernel {
    linked_text_bytes: Vec<u8>,
    caller_len: usize,
    raw_linked_text_blake3: String,
    linked_text_blake3: String,
    callees: Vec<ComposedRootCalleePlacement>,
}

pub(super) const COMPOSED_ROOT_CHILD_SOURCES: [(&str, &str); 3] = [
    ("os_cap_arena", OS_CAP_ARENA_SSA),
    ("os_gpu_compositor_auth", OS_GPU_COMPOSITOR_AUTH_SSA),
    ("os_nvme_queue", OS_NVME_QUEUE_SSA),
];

/// Compile `os_cap_arena_exec`, `os_gpu_compositor_auth_exec`, and `os_nvme_queue_exec` into a
/// strictly untrusted [`SwLinkInputTable`] and link `kernels/os/os_step_root_composed.nssa`.
pub(super) fn compile_composed_root_os_kernel() -> Result<CompiledComposedRootKernel, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut label_by_fn: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();

    for (module_label, src) in COMPOSED_ROOT_CHILD_SOURCES {
        let parsed = parse_store_world_ssa(src, &reg)?;
        let art = compile_store_world_ssa_to_linked_elf(src, None)?;
        if module_label == "os_gpu_compositor_auth" {
            if art.linked_text_bytes.len() != EXPECTED_OS_GPU_COMPOSITOR_AUTH_LEN {
                return Err(CallError::new(
                    "E_PURE_OS_GPU_AUTH_LEN_DRIFT",
                    format!(
                        "compiled os_gpu_compositor_auth_exec len {} != expected {}",
                        art.linked_text_bytes.len(),
                        EXPECTED_OS_GPU_COMPOSITOR_AUTH_LEN
                    ),
                ));
            }
            if art.raw_linked_text_blake3 != EXPECTED_OS_GPU_COMPOSITOR_AUTH_RAW_TEXT_BLAKE3 {
                return Err(CallError::new(
                    "E_PURE_OS_GPU_AUTH_HASH_DRIFT",
                    format!(
                        "compiled os_gpu_compositor_auth_exec hash `{}` != expected `{}`",
                        art.raw_linked_text_blake3,
                        EXPECTED_OS_GPU_COMPOSITOR_AUTH_RAW_TEXT_BLAKE3
                    ),
                ));
            }
        } else if module_label == "os_nvme_queue" {
            if art.linked_text_bytes.len() != EXPECTED_OS_NVME_QUEUE_LEN {
                return Err(CallError::new(
                    "E_PURE_OS_NVME_QUEUE_LEN_DRIFT",
                    format!(
                        "compiled os_nvme_queue_exec len {} != expected {}",
                        art.linked_text_bytes.len(),
                        EXPECTED_OS_NVME_QUEUE_LEN
                    ),
                ));
            }
            if art.raw_linked_text_blake3 != EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3 {
                return Err(CallError::new(
                    "E_PURE_OS_NVME_QUEUE_HASH_DRIFT",
                    format!(
                        "compiled os_nvme_queue_exec hash `{}` != expected `{}`",
                        art.raw_linked_text_blake3, EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3
                    ),
                ));
            }
        }

        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })?;
        label_by_fn.insert(parsed.fn_name().to_string(), module_label.to_string());
        link_table.register(link_in)?;
    }

    let root_art =
        compile_store_world_ssa_with_link_inputs(OS_STEP_ROOT_COMPOSED_SSA, None, &link_table)?;

    let mut callees = Vec::with_capacity(root_art.witness.callees.len());
    for cw in &root_art.witness.callees {
        let label = label_by_fn
            .get(&cw.name)
            .cloned()
            .unwrap_or_else(|| cw.name.clone());
        callees.push(ComposedRootCalleePlacement {
            name: label,
            fn_name: cw.name.clone(),
            vaddr: KERNEL_TEXT_VADDR + cw.target_offset as u64,
            target_offset_in_linked: cw.target_offset,
            byte_len: cw.byte_len,
            raw_text_blake3: cw.raw_text_blake3.clone(),
        });
    }
    if callees.len() != 3 {
        return Err(CallError::new(
            "E_PURE_OS_COMPOSED_ROOT_CALLEES",
            format!(
                "expected 3 linked subsystem callees in os_step_root_exec, got {}",
                callees.len()
            ),
        ));
    }

    Ok(CompiledComposedRootKernel {
        linked_text_bytes: root_art.linked_text_bytes,
        caller_len: root_art.caller_len,
        raw_linked_text_blake3: root_art.raw_linked_text_blake3,
        linked_text_blake3: root_art.linked_text_blake3,
        callees,
    })
}

/// Assemble the minimal zero-bypass PVH hardware bridge for `os_step_root_exec`:
/// - 32-bit PVH entry (`0x0020_0000`) -> strict 4 KiB W^X paging + 64-bit GDT -> far jump to 64-bit.
/// - 64-bit setup: 16-byte-aligned Ring-0 stack, 32-vector IDT, zero `os_world + io_buf`, COM1 init.
/// - Boot call & COM1 event loop dispatch **STRICTLY** to `KERNEL_TEXT_VADDR` (`os_step_root_exec`).
/// - **ZERO** direct calls to any non-root subsystem (`bridge_to_nonroot_subsystem_edges == 0`).
///
/// Returns `(bridge_bytes, pm32_boot_len, idt_stubs_off)`.
pub(super) fn assemble_composed_root_pvh_bridge(
    layout: &ComposedRootLayout,
) -> Result<(Vec<u8>, usize, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(512);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit_pvh_pm32_entry(layout.pml4_vaddr as u32, layout.gdtr_vaddr as u32)?;
    let pm32_boot_len = a.pos();

    // 2. 64-bit Long Mode Entry + 32-vector IDT + Zero `os_world + io_buf` + COM1 Init
    a.insts(&[
        MovImm32Z { dst: Rsp, imm32: layout.stack_top_vaddr as u32 },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z { dst: Rax, imm32: layout.idtr_vaddr as u32 },
        LidtMem { mem: BridgeMem::BaseDisp { base: Rax, disp: Zero } },
    ])?;

    // Zero os_world (16 KiB) + io_buf (4 KiB) = 20,480 B = 2,560 qwords
    a.insts(&[
        MovImm32Z { dst: Rdi, imm32: layout.os_world_vaddr as u32 },
        MovImm32Z { dst: Rcx, imm32: 0x00000a00 },
        AluRR { width: W32, op: Bxor, dst: Rax, src: Rax },
        StringInst { rep: true, op: Stos, width: U64 },
    ])?;

    // COM1 init (115200 8N1, polling mode)
    a.inst(MovImm16 { dst: Rdx, imm16: 0x03f9 })?;
    for (dl, val) in [
        (0xf9u8, 0x00u8),
        (0xfb, 0x80),
        (0xf8, 0x01),
        (0xf9, 0x00),
        (0xfb, 0x03),
        (0xfa, 0xc7),
        (0xfc, 0x03),
    ] {
        a.insts(&[
            MovImm8 { dst: Rdx, imm8: dl },
            MovImm8 { dst: Rax, imm8: val },
            OutDx { width: PortIoWidth::U8 },
        ])?;
    }
    let jmp_boot_main = a.emit_jmp_rel32_placeholder()?;

    // 3. Minimal Hardware-Only Subroutines (COM1 putc, ACPI S5 poweroff, IDT fault stubs)
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;

    // 4. `_boot_main` + Event Bridge Loop: EVERY outgoing call targets ONLY `os_step_root_exec`!
    a.patch_call_rel32_here(jmp_boot_main)?;

    // Boot init: os_step_root_exec(os_world, io_buf, event=0, arg=0)
    a.insts(&[
        MovImm32Z { dst: Rdi, imm32: layout.os_world_vaddr as u32 },
        MovImm32Z { dst: Rsi, imm32: layout.io_buf_vaddr as u32 },
        AluRR { width: W32, op: Bxor, dst: Rdx, src: Rdx },
        AluRR { width: W32, op: Bxor, dst: Rcx, src: Rcx },
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.inst(MovImm8 { dst: Rax, imm8: 0x42 })?;
    a.emit_call_rel32_to(fn_com1_putc)?;

    // Event loop: read command byte ('0'..'4' -> event 0..4 into os_step_root_exec; 'q' -> poweroff)
    let main_loop = a.pos();
    a.inst(MovImm16 { dst: Rdx, imm16: 0x03fd })?;
    let rx_wait = a.pos();
    a.insts(&[
        InDx { is_32: false },
        TestAlImm8(1),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait)?;
    a.insts(&[
        MovImm8 { dst: Rdx, imm8: 0xf8 },
        InDx { is_32: false },
        CmpAlImm8(0x71),
    ])?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Eq), fn_poweroff)?;
    a.insts(&[
        AluAlImm8 { op: Sub, imm8: 0x30 },
        CmpAlImm8(5),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Uge), main_loop)?;
    a.insts(&[
        Movzx32FromReg { src_width: ZxSrcWidth::U8, dst: Rdx, src: Rax },
        AluRR { width: W32, op: Bxor, dst: Rcx, src: Rcx },
        MovImm32Z { dst: Rdi, imm32: layout.os_world_vaddr as u32 },
        MovImm32Z { dst: Rsi, imm32: layout.io_buf_vaddr as u32 },
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.inst(TestRR { width: U64, lhs: Rax, rhs: Rax })?;
    let js_err = a.emit_jcc_rel8_placeholder(BridgeCond::Sign)?;
    a.inst(MovImm8 { dst: Rax, imm8: 0x2b })?;
    let jmp_ack = a.emit_jmp_rel8_placeholder()?;
    a.patch_rel8_here(js_err)?;
    a.inst(MovImm8 { dst: Rax, imm8: 0x2d })?;
    a.patch_rel8_here(jmp_ack)?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel32_to(main_loop)?;

    if a.code.len() > MAX_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "composed-root bridge size {} exceeds budget {}",
                a.code.len(),
                MAX_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, pm32_boot_len, idt_stubs_off))
}

pub(super) fn populate_composed_root_wx_page_tables_gdt_idt(
    rw_segment: &mut [u8],
    layout: &ComposedRootLayout,
    idt_stubs_off: usize,
) {
    debug_assert_eq!(rw_segment.len(), layout.rw_load_filesz);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, layout.pdpt_vaddr | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        layout.pd_vaddr | PTE_PRESENT | PTE_WRITABLE,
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
        layout.pt_vaddr | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // RX pages: strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..layout.rx_load_pages {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // RW pages below stack guard: strict hardware R+W+NX
    for i in layout.rx_load_pages..layout.stack_guard_page_idx {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Unmapped P=0 stack guard page
    write_u64_le(rw_segment, pt_off + layout.stack_guard_page_idx * 8, 0);
    // 16 KiB Ring-0 stack: strict R+W+NX
    for i in (layout.stack_guard_page_idx + 1)..(layout.rx_load_pages + layout.rw_load_mem_pages) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: 64-bit GDT + GDTR + IDTR + 32-vector 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, layout.gdt_vaddr);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, layout.idt_vaddr);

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
}

pub(super) fn emit_composed_root_pvh_elf64(
    layout: &ComposedRootLayout,
    bridge: &[u8],
    linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if bridge.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "composed-root bridge overlaps PVH note",
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + linked_kernel.len() > layout.rx_load_size {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "composed-root linked kernel overflows PT_LOAD[0]",
        ));
    }

    let mut elf = vec![0u8; layout.elf_total_bytes];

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

    // PHDR 0: PT_LOAD (PF_R | PF_X)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, layout.rx_load_size as u64);
    write_u64_le(&mut elf, ph0 + 40, layout.rx_load_size as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W)
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, layout.rw_load_file_offset);
    write_u64_le(&mut elf, ph1 + 16, layout.rw_load_vaddr);
    write_u64_le(&mut elf, ph1 + 24, layout.rw_load_vaddr);
    write_u64_le(&mut elf, ph1 + 32, layout.rw_load_filesz as u64);
    write_u64_le(&mut elf, ph1 + 40, layout.rw_load_memsz as u64);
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

    // PT_LOAD[0] RX payload: 0xCC INT3 trap sled, then bridge + PVH note + linked os_step_root_exec
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + layout.rx_load_size;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + bridge.len()].copy_from_slice(bridge);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let kern_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kern_off..kern_off + linked_kernel.len()].copy_from_slice(linked_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 32-vector IDT
    let rw_start = layout.rw_load_file_offset as usize;
    let rw_end = rw_start + layout.rw_load_filesz;
    populate_composed_root_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], layout, idt_stubs_off);

    Ok(elf)
}

pub(super) fn audit_composed_root_pvh_elf(
    elf_bytes: &[u8],
    layout: &ComposedRootLayout,
    expected_linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<(), CallError> {
    if elf_bytes.len() != layout.elf_total_bytes {
        return Err(CallError::new(
            "E_PURE_OS_ELF_SIZE",
            format!(
                "composed-root ELF len {} != expected {}",
                elf_bytes.len(),
                layout.elf_total_bytes
            ),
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
            "E_PURE_OS_ELF_HEADER",
            "invalid composed-root PVH ELF64 header",
        ));
    }

    let rx_off = RX_LOAD_FILE_OFFSET as usize;
    let kern_start = rx_off + KERNEL_TEXT_OFFSET_IN_RX;
    let payload = &elf_bytes[kern_start..kern_start + expected_linked_kernel.len()];
    if blake3::hash(payload) != blake3::hash(expected_linked_kernel) {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "composed-root linked kernel payload BLAKE3 mismatch in PT_LOAD[0]",
        ));
    }

    let rw_off = layout.rw_load_file_offset as usize;
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..layout.rx_load_pages {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PT_WX",
                format!("composed-root RX page {i} PTE 0x{pte:016x} violates strict R+X"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + layout.stack_guard_page_idx * 8)?;
    if guard_pte != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("composed-root stack guard page PTE 0x{guard_pte:016x} must be 0"),
        ));
    }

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
                format!("composed-root IDT vector {vec} invalid"),
            ));
        }
    }

    Ok(())
}

/// Compile `kernels/os/os_step_root_composed.nssa` + its 3 subsystem callees (`os_cap_arena_exec`,
/// `os_gpu_compositor_auth_exec`, `os_nvme_queue_exec`) strictly via untrusted [`SwLinkInputTable`]
/// and emit a zero-bypass static `ET_EXEC` PVH ELF64 where EVERY exit from the hardware bridge
/// targets ONLY exact `os_step_root_exec` (`bridge_to_nonroot_subsystem_edges == 0`).
pub fn build_pure_noble_os_composed_root_image() -> Result<CompiledComposedRootOsImage, CallError> {
    let compiled = compile_composed_root_os_kernel()?;
    let layout = ComposedRootLayout::for_linked_kernel_len(compiled.linked_text_bytes.len())?;
    let (bridge_bytes, pm32_boot_len, idt_stubs_off) = assemble_composed_root_pvh_bridge(&layout)?;
    let elf_bytes =
        emit_composed_root_pvh_elf64(&layout, &bridge_bytes, &compiled.linked_text_bytes, idt_stubs_off)?;
    audit_composed_root_pvh_elf(
        &elf_bytes,
        &layout,
        &compiled.linked_text_bytes,
        idt_stubs_off,
    )?;

    let idt_entry_vaddrs = [0usize, 4, 8, 12]
        .into_iter()
        .map(|delta| RX_LOAD_VADDR + (idt_stubs_off + delta) as u64)
        .collect();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledComposedRootOsImage {
        elf_bytes,
        bridge_bytes,
        pm32_boot_len,
        idt_entry_vaddrs,
        linked_kernel_bytes: compiled.linked_text_bytes,
        root_caller_len: compiled.caller_len,
        os_step_vaddr: KERNEL_TEXT_VADDR,
        rx_load_pages: layout.rx_load_pages,
        raw_linked_text_blake3: compiled.raw_linked_text_blake3,
        linked_text_blake3: compiled.linked_text_blake3,
        elf_blake3,
        callees: compiled.callees,
    })
}

