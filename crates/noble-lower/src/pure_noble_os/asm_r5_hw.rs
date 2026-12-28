#![forbid(unsafe_code)]
//! Round 5 Track 3 (`--r5-hw`) config page & x86-64 hardware-bridge trampoline.

use noble_ssa::nssa_call_ir::CallError;

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, DataSegReg::*, DispKind::*, Gpr::*, MemWidth::*,
    OsBridgeInst::*, PortIoWidth, ShiftOp::*, SibScale::*, StringOp::*, WordWidth::*,
};

use super::asm_bridge::*;
use super::asm_nos::{emit_boot_verify_with_spec, emit_nos7_str_helpers, BootVerifySpec};
use super::elf_layout::write_u64_le;
use super::layout::*;

// ============================================================================
// 2D. Round 5 Track 3 (`--r5-hw`) Hardware Bridge Trampoline
// (In-Guest BLAKE3 Boot RX + Real PCIe NVMe + Bochs VGA LFB + PIT/PIC IRQ0)
// ============================================================================

pub(super) struct R5HwStrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    nvme_write_ok: u32,
    nvme_read_ok: u32,
    nvme_read_empty: u32,
    nvme_err: u32,
    nvme_partial_pfx: u32,
    dma_neg_pfx: u32,
    gpu_draw_ok: u32,
    gpu_err: u32,
    irq_stat_pfx: u32,
    s_gen: u32,
    s_payload: u32,
    s_valid: u32,
    s_after: u32,
    s_surf: u32,
    s_prompt: u32,
    s_nl: u32,
}

pub(super) fn build_r5_hw_config_page(
    verified_kernel: &[u8],
) -> Result<([u8; PAGE_SIZE], R5HwStrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash window",
        ));
    }
    let mut cfg = [0u8; PAGE_SIZE];

    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut cfg, R5_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut cfg, R5_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 4 verified RGBA32 surfaces for `os_gpu_compositor_exec` (each 8 u64s = 64 B):
    // [id, owner_sip=1, x, y, w, h, rgba32 (0x00RRGGBB for Bochs VBE 32bpp), z_order]
    let surfaces: [[u64; 8]; 4] = [
        [0, 1, 0, 0, 16, 16, 0x0010_2030, 0], // Background: dark slate (R=0x10, G=0x20, B=0x30)
        [1, 1, 1, 1, 6, 6, 0x00E0_4020, 1],   // Panel 1: red-orange (R=0xE0, G=0x40, B=0x20)
        [2, 1, 8, 2, 7, 6, 0x0020_C060, 2],   // Panel 2: emerald (R=0x20, G=0xC0, B=0x60)
        [3, 1, 2, 10, 12, 4, 0x0030_80F0, 3], // Bar 3: cobalt (R=0x30, G=0x80, B=0xF0)
    ];
    for (si, surf) in surfaces.iter().enumerate() {
        let base = R5_CFG_SURFACES_OFF + si * 64;
        for (wi, &val) in surf.iter().enumerate() {
            write_u64_le(&mut cfg, base + wi * 8, val);
        }
    }

    let mut cur = R5_CFG_STRINGS_OFF;
    let mut put_str = |s: &[u8]| -> u32 {
        let addr = (R5_CONFIG_VADDR + cur as u64) as u32;
        cfg[cur..cur + s.len()].copy_from_slice(s);
        cfg[cur + s.len()] = 0;
        cur += s.len() + 1;
        addr
    };

    let strs = R5HwStrAddrs {
        boot_ok: put_str(b"BOOT_RX_OK\n"),
        boot_tamper: put_str(b"BOOT_RX_TAMPER\n"),
        nvme_write_ok: put_str(b"NVME_WRITE_OK lba="),
        nvme_read_ok: put_str(b"NVME_READ_OK gen="),
        nvme_read_empty: put_str(b"NVME_READ_EMPTY\nnoble> "),
        nvme_err: put_str(b"NVME_ERR rc="),
        nvme_partial_pfx: put_str(b"NVME_PARTIAL_INFLIGHT lba="),
        dma_neg_pfx: put_str(b"DMA_NEG_OK rc=-99 sub_before="),
        gpu_draw_ok: put_str(b"GPU_DRAW_OK res=640x480 pixels="),
        gpu_err: put_str(b"GPU_ERR no_vga\nnoble> "),
        irq_stat_pfx: put_str(b"IRQ0_TICKS="),
        s_gen: put_str(b" gen="),
        s_payload: put_str(b" payload="),
        s_valid: put_str(b" valid_slots="),
        s_after: put_str(b" sub_after="),
        s_surf: put_str(b" surfaces=4\nnoble> "),
        s_prompt: put_str(b"\nnoble> "),
        s_nl: put_str(b"\n"),
    };

    Ok((cfg, strs))
}

/// Emit R5-HW IDT exception stubs (`0..31`) + hardware PIT IRQ0 handler (`vec 0x20`)
/// + spurious PIC IRQ handler (`vec 0x21..0x2F`).
pub(super) fn emit_r5_irq_stubs(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    fn_poweroff: usize,
) -> Result<(usize, usize, usize), CallError> {
    let idt_stubs_off = emit_nos4_idt_stubs(a, fn_com1_putc, fn_poweroff)?;

    // Vector 0x20 (32): Hardware PIT IRQ0 handler — increments real 64-bit tick counter + EOI
    let irq0_off = a.pos();
    a.insts(&[
        PushReg(Rax),
        IncMem64 {
            mem: BridgeMem::Abs32 {
                disp32: ((R5_STATE_VADDR + R5_ST_IRQ0_TICKS as u64) as u32) as i32,
            },
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x20,
        },
        OutImm8Al { port: 0x20 },
        PopReg(Rax),
        Iretq,
    ])?;

    // Vectors 0x21..0x2F (33..47): Spurious / unmasked PIC IRQ handler
    let irq_spurious_off = a.pos();
    a.insts(&[
        PushReg(Rax),
        MovImm8 {
            dst: Rax,
            imm8: 0x20,
        },
        OutImm8Al { port: 0xa0 },
        OutImm8Al { port: 0x20 },
        PopReg(Rax),
        Iretq,
    ])?;

    Ok((idt_stubs_off, irq0_off, irq_spurious_off))
}

/// Emit 8259A PIC remap (`0x20`/`0x28`, unmask IRQ0 only) + 8254 PIT Channel 0 (~100 Hz).
pub(super) fn emit_r5_pit_pic_init(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    for (port, val) in [
        (0x20u8, 0x11u8),
        (0xa0, 0x11),
        (0x21, 0x20),
        (0xa1, 0x28),
        (0x21, 0x04),
        (0xa1, 0x02),
        (0x21, 0x01),
        (0xa1, 0x01),
        (0x21, 0xfe), // unmask IRQ0 only
        (0xa1, 0xff), // mask all slave IRQs
        (0x43, 0x36), // PIT ch0 mode 3 lobyte/hibyte
        (0x40, 0x9c), // divisor 11932 (~100 Hz) lo
        (0x40, 0x2e), // divisor 11932 (~100 Hz) hi
    ] {
        a.insts(&[
            MovImm8 {
                dst: Rax,
                imm8: val,
            },
            OutImm8Al { port },
        ])?;
    }
    a.inst(Ret)?;
    Ok(fn_off)
}

/// Emit PCI bus 0 scanner + real PCIe NVMe Controller (BAR0 MMIO, Admin + I/O Queue setup)
/// and Bochs/QEMU standard VGA (`0x1234:0x1111`, BAR0 LFB mapping).
///
/// Requires `rbp = R5_STATE_VADDR`. Pushes `rbx, r12, r13` (16-byte stack aligned).
pub(super) fn emit_r5_pci_init_nvme_and_vga(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
    fn_map_mmio: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Initialize MMIO page-table pool bump pointer
    a.inst(StoreMemImm64S {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_MMIO_PT_NEXT),
        },
        imm32: (R5_MMIO_PT_POOL_VADDR as u32) as i32,
    })?;

    // Scan PCI bus 0 slots 0..31 (`r12d = 0x8000_0000`, step `r12w += 0x0800`)
    a.inst(MovImm32Z {
        dst: R12,
        imm32: 0x80000000,
    })?;
    let dev_loop = a.pos();

    a.inst(MovImm8 { dst: Rax, imm8: 0 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rax,
        imm8: -1,
    })?;
    let je_next0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;

    // Check Bochs/QEMU standard VGA: 0x1111_1234
    a.inst(CmpEaxImm32(0x11111234))?;
    let jne_vga = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Enable PCI Memory Space (bit 1) on VGA
    a.inst(MovImm8 { dst: Rax, imm8: 4 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Bor,
            dst: Rax,
            imm8: 2,
        },
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rax,
        },
        MovImm8 { dst: Rax, imm8: 4 },
    ])?;
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read VGA BAR0 (reg 0x10), mask low 4 bits, map 2 MiB UC RW+NX
    a.inst(MovImm8 {
        dst: Rax,
        imm8: 0x10,
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: -16,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_GPU_FB_BAR0),
            },
            src: Rax,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rax,
        },
    ])?;
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.inst(StoreMemImm64S {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5_ST_GPU_READY),
        },
        imm32: 1,
    })?;
    let jmp_after_vga = a.emit_jmp_rel32_placeholder()?;

    // Check NVMe class code: reg 0x08 >> 8 == 0x010802 (Mass Storage / NVM / NVMe)
    a.patch_call_rel32_here(jne_vga)?;
    a.inst(MovImm8 { dst: Rax, imm8: 8 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 8,
        },
        CmpEaxImm32(0x10802),
    ])?;
    let jne_nvme = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Enable PCI Memory Space + Bus Master (0x06) on NVMe
    a.inst(MovImm8 { dst: Rax, imm8: 4 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Bor,
            dst: Rax,
            imm8: 6,
        },
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rax,
        },
        MovImm8 { dst: Rax, imm8: 4 },
    ])?;
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read 64-bit BAR0 (reg 0x10 + 0x14) into rbx
    a.inst(MovImm8 {
        dst: Rax,
        imm8: 0x10,
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluEaxImm32 {
            op: Band,
            imm32: -4096,
        },
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rax,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x14,
        },
    ])?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        ShiftImm8 {
            is_64: true,
            op: Shl,
            dst: Rax,
            shamt: 0x20,
        },
        AluRR {
            width: W64,
            op: Bor,
            dst: Rbx,
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_BAR0),
            },
            src: Rbx,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
        },
    ])?;
    a.emit_call_rel32_to(fn_map_mmio)?;

    // Read CAP (+0x00), compute doorbell stride = 4 << ((CAP >> 32) & 0xF)
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Zero,
            },
        },
        ShiftImm8 {
            is_64: true,
            op: Shr,
            dst: Rax,
            shamt: 0x20,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 15,
        },
        MovRR {
            width: U8,
            dst: Rcx,
            src: Rax,
        },
        MovImm32Z { dst: Rax, imm32: 4 },
        Shift64Cl { op: Shl, dst: Rax },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_DB_STRIDE),
            },
            src: Rax,
        },
    ])?;

    // Disable NVMe controller: CC (+0x14) = 0, wait CSTS (+0x1C).RDY == 0
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(20),
        },
        imm32: 0,
    })?;
    let wait_rdy0 = a.pos();
    a.inst(TestMem32Imm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(28),
        },
        imm32: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), wait_rdy0)?;

    // Configure AQA (+0x24) = 0x000F_000F (16 entries), ASQ (+0x28), ACQ (+0x30)
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(36),
            },
            imm32: 0x000f000f,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5_NVME_ASQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(40),
            },
            src: Rax,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5_NVME_ACQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(48),
            },
            src: Rax,
        },
    ])?;

    // Enable NVMe controller: CC (+0x14) = 0x0046_0001 (IOCQES=4, IOSQES=6, EN=1), wait CSTS.RDY == 1
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(20),
        },
        imm32: 0x00460001,
    })?;
    let wait_rdy1 = a.pos();
    a.inst(TestMem32Imm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(28),
        },
        imm32: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_rdy1)?;

    // Admin Cmd 1: Create I/O CQ (qid=1, qsize=15, PC=1, PRP1=R5_NVME_IOCQ_VADDR)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_ASQ_VADDR as u32,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x00010005,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5_NVME_IOCQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(40),
            },
            imm32: 0x000f0001,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(44),
            },
            imm32: 1,
        },
    ])?;
    // Ring Admin SQ0 tail DB = 1
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp32(0x1000),
        },
        imm32: 1,
    })?;
    // Poll Admin CQ0[0].status (+14) phase bit == 1
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: (R5_NVME_ACQ_VADDR + 14) as u32,
    })?;
    let wait_acq0 = a.pos();
    a.inst(TestMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        imm8: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_acq0)?;
    // Ring Admin CQ0 head DB = 1
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_DB_STRIDE),
            },
        },
        StoreMemImm32 {
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            imm32: 1,
        },
    ])?;

    // Admin Cmd 2: Create I/O SQ (qid=1, qsize=15, cqid=1, PC=1, PRP1=R5_NVME_IOSQ_VADDR)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_NVME_ASQ_VADDR + 64) as u32,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x00020001,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5_NVME_IOSQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(40),
            },
            imm32: 0x000f0001,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(44),
            },
            imm32: 0x00010001,
        },
    ])?;
    // Ring Admin SQ0 tail DB = 2
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp32(0x1000),
        },
        imm32: 2,
    })?;
    // Poll Admin CQ0[1].status (+30) phase bit == 1
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: (R5_NVME_ACQ_VADDR + 30) as u32,
    })?;
    let wait_acq1 = a.pos();
    a.inst(TestMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        imm8: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_acq1)?;
    // Ring Admin CQ0 head DB = 2
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_DB_STRIDE),
            },
        },
        StoreMemImm32 {
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            imm32: 2,
        },
    ])?;

    // Initialize `os_nvme_queue_exec` state header: qsize=16, cq_phase=1, max_lba=2048
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_STATE_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x10,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(32),
            },
            imm32: 0x800,
        },
    ])?;

    a.inst(StoreMemImm64S {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5_ST_NVME_READY),
        },
        imm32: 1,
    })?;

    a.patch_call_rel32_here(je_next0)?;
    a.patch_call_rel32_here(jmp_after_vga)?;
    a.patch_call_rel32_here(jne_nvme)?;
    a.inst(AluR16Imm16 {
        op: Add,
        dst: R12,
        imm16: 0x0800,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Ne), dev_loop)?;

    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Emit DMA-guarded NVMe I/O executor backed by Lean-proved `os_nvme_queue_exec`:
/// `nvme_exec_io(rdi = opcode, rsi = slba, rdx = nlb, rcx = prp1_gpa) -> rax` (`0` = ok, `-99` = DMA OOB).
/// Pushes `rbx, r12, r13` (16-byte stack aligned).
pub(super) fn emit_r5_nvme_exec_io(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Check NVMe ready
    a.inst(CmpMemImm8 {
        is_64: true,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5_ST_NVME_READY),
        },
        imm8: 1,
    })?;
    let je_ready = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32S {
        dst: Rax,
        imm32: -98,
    })?;
    let jmp_done0 = a.emit_jmp_rel32_placeholder()?;
    a.patch_rel8_here(je_ready)?;

    // DMA Ownership Guard (fail-closed BEFORE calling `os_nvme_queue_exec` or ringing doorbell!):
    // Requires:
    //   - R5_DMA_WIN_START <= prp1_gpa (rcx) < R5_DMA_WIN_END
    //   - (prp1_gpa & 0xFFF) == 0 (4 KiB page aligned)
    //   - 1 <= nlb (rdx) <= 16 (at most 16 * 512 B = 8 KiB DMA window, preventing shift overflow)
    //   - prp1_gpa + nlb * 512 <= R5_DMA_WIN_END (strict NVMe 512 B sector extent check)
    a.inst(CmpRI32 {
        is_64: true,
        lhs: Rcx,
        imm32: (R5_DMA_WIN_START as u32) as i32,
    })?;
    let jb_dma = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;
    a.inst(CmpRI32 {
        is_64: true,
        lhs: Rcx,
        imm32: (R5_DMA_WIN_END as u32) as i32,
    })?;
    let jae_dma = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Uge))?;
    a.inst(TestRI32 {
        is_64: true,
        lhs: Rcx,
        imm32: 0xfff,
    })?;
    let jnz_dma_align = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(TestRR {
        width: U64,
        lhs: Rdx,
        rhs: Rdx,
    })?;
    let jz_nlb_zero = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rdx,
        imm8: 16,
    })?;
    let ja_nlb_max = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rax,
            src: Rdx,
        },
        ShiftImm8 {
            is_64: true,
            op: Shl,
            dst: Rax,
            shamt: 9,
        },
        AluRR {
            width: W64,
            op: Add,
            dst: Rax,
            src: Rcx,
        },
        CmpRaxImm32((R5_DMA_WIN_END as u32) as i32),
    ])?;
    let jbe_dma_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?;

    a.patch_rel8_here(jb_dma)?;
    a.patch_rel8_here(jae_dma)?;
    a.patch_rel8_here(jnz_dma_align)?;
    a.patch_rel8_here(jz_nlb_zero)?;
    a.patch_rel8_here(ja_nlb_max)?;
    a.inst(MovImm32S {
        dst: Rax,
        imm32: -99,
    })?;
    let jmp_done1 = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jbe_dma_ok)?;

    // Fill `R5_NVME_IO_VADDR` (r12 = R5_NVME_IO_VADDR)
    a.insts(&[
        MovImm32Z {
            dst: R12,
            imm32: R5_NVME_IO_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Zero,
            },
            src: Rdi,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(8),
            },
            imm32: 1,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(16),
            },
            src: Rsi,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(24),
            },
            src: Rdx,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(32),
            },
            src: Rcx,
        },
    ])?;

    // Save old sq_tail in r13
    a.inst(LoadMem {
        width: U64,
        dst: R13,
        mem: BridgeMem::Abs32 {
            disp32: ((R5_NVME_STATE_VADDR + 8) as u32) as i32,
        },
    })?;

    // Call Lean-proved `os_nvme_queue_exec(R5_NVME_STATE, R5_NVME_IO, op=1 SUBMIT, arg=0)`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_STATE_VADDR as u32,
        },
        MovRR {
            width: U64,
            dst: Rsi,
            src: R12,
        },
        PushImm8(1),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(R5_NVME_QUEUE_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_err = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Copy 64 B SQE from R5_NVME_STATE+64+(old_tail&15)*64 -> R5_NVME_IOSQ+(old_tail&15)*64
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Band,
            dst: R13,
            imm8: 15,
        },
        ShiftImm8 {
            is_64: false,
            op: Shl,
            dst: R13,
            shamt: 6,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: R13,
                disp: Disp32(((R5_NVME_STATE_VADDR + 64) as u32) as i32),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: R13,
                disp: Disp32((R5_NVME_IOSQ_VADDR as u32) as i32),
            },
        },
        PushImm8(8),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Ring I/O SQ1 tail doorbell: [bar0 + 0x1000 + 2*db_stride] = new_sq_tail ([r12+48])
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_BAR0),
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_DB_STRIDE),
            },
        },
        Shift64One { op: Shl, dst: Rcx },
        LoadMem {
            width: U32,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(48),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            src: Rax,
        },
    ])?;

    // Poll I/O CQ1 via Lean-proved `os_nvme_queue_exec(op=2 POLL)` with bounded deadline
    // (10_000_000 iterations; returns -100 ERR_NVME_TIMEOUT instead of spinning infinitely).
    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: 0x00989680,
    })?;
    let poll_lp = a.pos();
    a.insts(&[
        LoadMem {
            width: U64,
            dst: R13,
            mem: BridgeMem::Abs32 {
                disp32: ((R5_NVME_STATE_VADDR + 16) as u32) as i32,
            },
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: R13,
            imm8: 15,
        },
        ShiftImm8 {
            is_64: false,
            op: Shl,
            dst: R13,
            shamt: 4,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: R13,
                disp: Disp32((R5_NVME_IOCQ_VADDR as u32) as i32),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: R13,
                disp: Disp32(((R5_NVME_STATE_VADDR + 1088) as u32) as i32),
            },
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U64,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U64,
        },
    ])?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_STATE_VADDR as u32,
        },
        MovRR {
            width: U64,
            dst: Rsi,
            src: R12,
        },
        PushImm8(2),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(R5_NVME_QUEUE_VADDR)?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: 1,
    })?;
    let jne_cqe = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        Pause,
        DecReg {
            is_64: false,
            reg: Rbx,
        },
    ])?;
    let jz_timeout = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.emit_jmp_rel32_to(poll_lp)?;

    a.patch_rel8_here(jz_timeout)?;
    a.inst(MovImm32S {
        dst: Rax,
        imm32: -100,
    })?;
    let jmp_timeout_done = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jne_cqe)?;
    // Preserve kernel return code in r13. Both 0 (OK) and -96 (ERR_NVME_IO_ERROR)
    // consumed a phase-valid CQE and wrote new_cq_head to [r12+40], so the controller
    // CQ1 head doorbell MUST be rung in both cases to keep software/device CQ heads synced.
    a.insts(&[
        MovRR {
            width: U64,
            dst: R13,
            src: Rax,
        },
        TestRR {
            width: U64,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    let jz_ring_cq = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -96,
    })?;
    let jne_cqe_err = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;

    a.patch_rel8_here(jz_ring_cq)?;
    // Ring I/O CQ1 head doorbell: [bar0 + 0x1000 + 3*db_stride] = new_cq_head ([r12+40])
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_BAR0),
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_DB_STRIDE),
            },
        },
        Lea {
            is_64: true,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: Rcx,
                idx: Rcx,
                scale: Scale2,
                disp: Zero,
            },
        },
        LoadMem {
            width: U32,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(40),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            src: Rax,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: R13,
        },
    ])?;

    a.patch_rel8_here(jne_cqe_err)?;
    a.patch_call_rel32_here(jnz_err)?;
    a.patch_call_rel32_here(jmp_done0)?;
    a.patch_call_rel32_here(jmp_done1)?;
    a.patch_call_rel32_here(jmp_timeout_done)?;
    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Emit A/B NVMe slot scanner: reads LBA 0 -> DMA_BUF0 and LBA 1 -> DMA_BUF1, validates magic + checksum,
/// returns `rax = best_gen`, `rdx = best_payload`, `rcx = valid_slots_count`.
/// Pushes `rbx, r12, r13, r14, r15` (5 regs -> 16-byte stack aligned).
pub(super) fn emit_r5_nvme_scan_ab(
    a: &mut TrampolineAsm,
    fn_nvme_exec_io: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        PushReg(R14),
        PushReg(R15),
    ])?;

    // Read LBA 0 -> DMA_BUF0
    a.insts(&[
        PushImm8(2),
        PopReg(Rdi),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rsi,
            src: Rsi,
        },
        PushImm8(1),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    // Read LBA 1 -> DMA_BUF1
    a.insts(&[
        PushImm8(2),
        PopReg(Rdi),
        PushImm8(1),
        PopReg(Rsi),
        PushImm8(1),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: R5_NVME_DMA_BUF1_VADDR as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    // Validate both slots: r12 = best_gen (0), r13 = best_payload (0), r14 = valid_slots (0)
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: R12,
            src: R12,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R13,
            src: R13,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R14,
            src: R14,
        },
        MovImm32Z {
            dst: Rbx,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
        MovImm32Z { dst: R15, imm32: 2 },
    ])?;

    let slot_lp = a.pos();
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Zero,
            },
        },
        MovImm64 {
            dst: Rdx,
            imm64: R5_NVME_REC_MAGIC,
        },
        CmpRR {
            width: W64,
            lhs: Rax,
            rhs: Rdx,
        },
    ])?;
    let jne_bad0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;

    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(8),
            },
        },
        LoadMem {
            width: U64,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(16),
            },
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: Rcx,
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: Rsi,
        },
        MovImm64 {
            dst: Rdx,
            imm64: R5_NVME_REC_SEAL,
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: Rdx,
        },
        CmpRegMem {
            is_64: true,
            lhs: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(24),
            },
        },
    ])?;
    let jne_bad1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;

    // Valid slot!
    a.insts(&[
        IncReg {
            is_64: true,
            reg: R14,
        },
        CmpRR {
            width: W64,
            lhs: Rcx,
            rhs: R12,
        },
    ])?;
    let jbe_keep = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: R12,
            src: Rcx,
        },
        MovRR {
            width: U64,
            dst: R13,
            src: Rsi,
        },
    ])?;

    a.patch_rel8_here(jne_bad0)?;
    a.patch_rel8_here(jne_bad1)?;
    a.patch_rel8_here(jbe_keep)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Add,
            dst: Rbx,
            imm32: (PAGE_SIZE as u32) as i32,
        },
        DecReg {
            is_64: false,
            reg: R15,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), slot_lp)?;

    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_CUR_GEN),
            },
            src: R12,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: R12,
        },
        MovRR {
            width: U64,
            dst: Rdx,
            src: R13,
        },
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
        },
        PopReg(R15),
        PopReg(R14),
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Emit `nvme_write`, `nvme_read`, `nvme_partial`, and `dma_neg` serial command handlers.
/// Returns `(fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg)`.
pub(super) fn emit_r5_nvme_commands(
    a: &mut TrampolineAsm,
    fn_nvme_exec_io: usize,
    fn_nvme_scan_ab: usize,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    fn_drain_tx: usize,
    strs: &R5HwStrAddrs,
) -> Result<(usize, usize, usize, usize), CallError> {
    // 1. `nvme_write`
    let fn_nvme_write = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.insts(&[
        IncReg {
            is_64: true,
            reg: Rax,
        },
        MovRR {
            width: U64,
            dst: R12,
            src: Rax,
        },
        MovImm64 {
            dst: Rbx,
            imm64: R5_NVME_PAYLOAD_BASE,
        },
        AluRR {
            width: W64,
            op: Add,
            dst: Rbx,
            src: R12,
        },
        MovRR {
            width: U64,
            dst: R13,
            src: R12,
        },
        AluRI8 {
            width: W64,
            op: Band,
            dst: R13,
            imm8: 1,
        },
    ])?;

    // Populate DMA_BUF0 record
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
        MovImm64 {
            dst: Rax,
            imm64: R5_NVME_REC_MAGIC,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            src: R12,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(16),
            },
            src: Rbx,
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: R12,
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: Rbx,
        },
        MovImm64 {
            dst: Rdx,
            imm64: R5_NVME_REC_SEAL,
        },
        AluRR {
            width: W64,
            op: Bxor,
            dst: Rax,
            src: Rdx,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
    ])?;

    // Execute NVMe WRITE(1, slba=r13, nlb=1, prp1=DMA_BUF0)
    a.insts(&[
        PushImm8(1),
        PopReg(Rdi),
        MovRR {
            width: U64,
            dst: Rsi,
            src: R13,
        },
        PushImm8(1),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_nvme_exec_io)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_wr_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // Error format: NVME_ERR rc=<neg>\nnoble>
    a.insts(&[
        Neg64(Rax),
        MovRR {
            width: U64,
            dst: R12,
            src: Rax,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.nvme_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R12,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_wr_fin = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jz_wr_ok)?;
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_NVME_CUR_GEN),
            },
            src: R12,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.nvme_write_ok,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_gen,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R12,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_payload,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: Rbx,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_wr_fin)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;

    // 2. `nvme_read`
    let fn_nvme_read = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: R12,
            src: Rax,
        },
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rdx,
        },
        MovRR {
            width: U64,
            dst: R13,
            src: Rcx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        TestRR {
            width: U64,
            lhs: R12,
            rhs: R12,
        },
    ])?;
    let jnz_has = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.nvme_read_empty,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_rd_fin = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jnz_has)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.nvme_read_ok,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R12,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_payload,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: Rbx,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_valid,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_rd_fin)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;

    // 3. `nvme_partial` (torn mid-write into inactive slot, then stalls for SIGKILL crash test!)
    let fn_nvme_partial = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.insts(&[
        IncReg {
            is_64: true,
            reg: Rax,
        },
        MovRR {
            width: U64,
            dst: R12,
            src: Rax,
        },
        MovRR {
            width: U64,
            dst: R13,
            src: R12,
        },
        AluRI8 {
            width: W64,
            op: Band,
            dst: R13,
            imm8: 1,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
        MovImm64 {
            dst: Rax,
            imm64: R5_NVME_REC_MAGIC,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            src: R12,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(16),
            },
            imm32: 0xbad0000,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            imm32: 0xbadc504,
        },
    ])?;

    a.insts(&[
        PushImm8(1),
        PopReg(Rdi),
        MovRR {
            width: U64,
            dst: Rsi,
            src: R13,
        },
        PushImm8(1),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: R5_NVME_DMA_BUF0_VADDR as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.nvme_partial_pfx,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_gen,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R12,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_nl,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
    ])?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    // Spin waiting for simulated power-loss SIGKILL
    let stall_lp = a.pos();
    a.inst(Pause)?;
    a.emit_jmp_rel8_to(stall_lp)?;

    // 4. `dma_neg` (negative control: attempt DMA into RX kernel 0x0020_1000 -> rejected -99, submitted unchanged)
    let fn_dma_neg = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        LoadMem {
            width: U64,
            dst: R12,
            mem: BridgeMem::Abs32 {
                disp32: ((R5_NVME_STATE_VADDR + 40) as u32) as i32,
            },
        },
    ])?;

    a.insts(&[
        PushImm8(2),
        PopReg(Rdi),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rsi,
            src: Rsi,
        },
        PushImm8(1),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: KERNEL_TEXT_VADDR as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_nvme_exec_io)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rax,
        },
        LoadMem {
            width: U64,
            dst: R13,
            mem: BridgeMem::Abs32 {
                disp32: ((R5_NVME_STATE_VADDR + 40) as u32) as i32,
            },
        },
    ])?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        CmpRI8 {
            width: W64,
            lhs: Rbx,
            imm8: -99,
        },
    ])?;
    let je_neg_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.nvme_err,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_neg_fin = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(je_neg_ok)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.dma_neg_pfx,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R12,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_after,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_neg_fin)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;

    Ok((fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg))
}

/// Emit `gpu_draw` handler: configures Bochs VBE 640x480x32bpp LFB via `0x01CE`/`0x01CF`,
/// invokes Lean-proved `os_gpu_compositor_exec` for 4 RGBA32 surfaces into the 16x16 staging tile,
/// and blits upscaled 40x30 cells into the real BAR0 linear framebuffer.
pub(super) fn emit_r5_gpu_draw(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &R5HwStrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    a.inst(CmpMemImm8 {
        is_64: true,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5_ST_GPU_READY),
        },
        imm8: 1,
    })?;
    let je_vga_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.gpu_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_gpu_fin = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(je_vga_ok)?;

    // Configure Bochs VBE dispi registers (0x01CE index, 0x01CF data): 640x480x32bpp LFB
    for (idx, val) in [
        (4u16, 0x0000u16), // VBE_DISPI_INDEX_ENABLE = 0
        (1, 640),          // XRES = 640
        (2, 480),          // YRES = 480
        (3, 32),           // BPP = 32
        (4, 0x0041),       // ENABLE | LFB_ENABLED
    ] {
        a.emit_outw_imm(0x01ce, idx)?;
        a.emit_outw_imm(0x01cf, val)?;
    }

    // Zero R5_GPU_DISP_VADDR (4096 B = 512 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_GPU_DISP_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000200,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U64,
        },
    ])?;

    // Loop over 4 surfaces in R5_CONFIG_VADDR + R5_CFG_SURFACES_OFF
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: (R5_CONFIG_VADDR + R5_CFG_SURFACES_OFF as u64) as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R12,
            src: R12,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R13,
            src: R13,
        },
    ])?;

    let surf_lp = a.pos();
    // Copy 8 qwords (64 B) from [rbx] -> R5_GPU_IO_VADDR
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5_GPU_IO_VADDR as u32,
        },
        PushImm8(8),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rsi,
        },
    ])?;

    // op=1: CREATE_SURFACE
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_GPU_DISP_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5_GPU_IO_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(R5_GPU_COMPOSITOR_VADDR)?;

    // op=2: UPDATE_AND_COMPOSITE (io[0] = surface_id already set; io[8] = io[48] rgba_color; arg = owner_sip = 1)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5_GPU_IO_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(48),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            src: Rax,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5_GPU_DISP_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        PushImm8(1),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(R5_GPU_COMPOSITOR_VADDR)?;
    a.inst(AluRR {
        width: W64,
        op: Add,
        dst: R13,
        src: Rax,
    })?;

    a.insts(&[
        IncReg {
            is_64: false,
            reg: R12,
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: 4,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), surf_lp)?;

    // Blit 16x16 verified staging tile (R5_GPU_DISP_VADDR + 1088) -> 640x480x32bpp LFB (40x30 upscale)
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5_ST_GPU_FB_BAR0),
            },
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R8,
            src: R8,
        },
    ])?;
    let ty_lp = a.pos();
    a.inst(MovImm32Z {
        dst: R9,
        imm32: 0x0000001e,
    })?;
    let ry_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: R8,
        },
        ShiftImm8 {
            is_64: true,
            op: Shl,
            dst: Rsi,
            shamt: 6,
        },
        AluRI32 {
            is_64: true,
            op: Add,
            dst: Rsi,
            imm32: ((R5_GPU_DISP_VADDR + 1088) as u32) as i32,
        },
        MovImm32Z {
            dst: R10,
            imm32: 0x00000010,
        },
    ])?;
    let tx_lp = a.pos();
    a.insts(&[
        StringInst {
            rep: false,
            op: Lods,
            width: U32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000028,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U32,
        },
        DecReg {
            is_64: false,
            reg: R10,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), tx_lp)?;
    a.inst(DecReg {
        is_64: false,
        reg: R9,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), ry_lp)?;
    a.insts(&[
        IncReg {
            is_64: false,
            reg: R8,
        },
        CmpRI8 {
            width: W32,
            lhs: R8,
            imm8: 16,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), ty_lp)?;

    // Format GPU_DRAW_OK res=640x480 pixels=<r13> surfaces=4\nnoble>
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.gpu_draw_ok,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_surf,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_gpu_fin)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Emit `irq_stat` handler: formats `IRQ0_TICKS=<dec>\nnoble> ` into `R5_IO_BUF_VADDR`.
pub(super) fn emit_r5_irq_stat(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &R5HwStrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        MovImm32Z {
            dst: Rdi,
            imm32: (R5_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.irq_stat_pfx,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5_ST_IRQ0_TICKS),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.s_prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        AluRI32 {
            is_64: true,
            op: Sub,
            dst: Rdi,
            imm32: ((R5_IO_BUF_VADDR + 8) as u32) as i32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Abs32 {
                disp32: (R5_IO_BUF_VADDR as u32) as i32,
            },
            src: Rdi,
        },
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Assemble the complete Round 5 Track 3 (`--r5-hw`) pure-Rust x86-64 PVH trampoline.
/// Returns `(trampoline_bytes, idt_stubs_off, irq0_off, irq_spurious_off)`.
pub(super) fn assemble_r5_hw_trampoline(
    strs: &R5HwStrAddrs,
) -> Result<(Vec<u8>, usize, usize, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_000);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit_pvh_pm32_entry(R5_PML4_VADDR as u32, R5_GDTR_VADDR as u32)?;

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_5000..0x0023_0000`) + COM1 Init
    a.insts(&[
        MovImm32Z {
            dst: Rsp,
            imm32: R5_STACK_TOP_VADDR as u32,
        },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z {
            dst: Rax,
            imm32: R5_IDTR_VADDR as u32,
        },
        LidtMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: ((R5_STACK_GUARD_VADDR - R5_OS_WORLD_VADDR) / 8) as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U64,
        },
    ])?;

    // Set `rbp = R5_STATE_VADDR` (preserved across all Lean-proved kernel calls!)
    a.inst(MovImm32Z {
        dst: Rbp,
        imm32: R5_STATE_VADDR as u32,
    })?;

    // COM1 init
    a.inst(MovImm16 {
        dst: Rdx,
        imm16: 0x03f9,
    })?;
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.insts(&[
            MovImm8 { dst: Rdx, imm8: dl },
            MovImm8 {
                dst: Rax,
                imm8: val,
            },
            OutDx {
                width: PortIoWidth::U8,
            },
        ])?;
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder()?;

    // 3. Hardware Bridge & R5-HW Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &R5_HW_LAYOUT)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let (idt_stubs_off, irq0_off, irq_spurious_off) =
        emit_r5_irq_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a, &R5_HW_LAYOUT)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, _) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_pit_pic_init = emit_r5_pit_pic_init(&mut a)?;
    let fn_boot_verify = emit_boot_verify_with_spec(
        &mut a,
        fn_print_cstr,
        fn_poweroff,
        &BootVerifySpec {
            mesh_key_vaddr: (R5_CONFIG_VADDR + R5_CFG_MESH_KEY_OFF as u64) as u32,
            boot_digest_vaddr: (R5_CONFIG_VADDR + R5_CFG_BOOT_DIGEST_OFF as u64) as u32,
            auth_ctx_vaddr: R5_AUTH_CTX_VADDR,
            auth_pkt_vaddr: R5_AUTH_PKT_VADDR,
            blake3_auth_vaddr: R5_BLAKE3_AUTH_VADDR,
            boot_tamper_cstr: strs.boot_tamper,
            boot_ok_cstr: strs.boot_ok,
            policy_init: None,
        },
    )?;
    let fn_pci_init =
        emit_r5_pci_init_nvme_and_vga(&mut a, fn_pci_read32, fn_pci_write32, fn_map_mmio)?;
    let fn_nvme_exec_io = emit_r5_nvme_exec_io(&mut a)?;
    let fn_nvme_scan_ab = emit_r5_nvme_scan_ab(&mut a, fn_nvme_exec_io)?;
    let (fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg) = emit_r5_nvme_commands(
        &mut a,
        fn_nvme_exec_io,
        fn_nvme_scan_ab,
        fn_append_cstr,
        fn_append_u64_dec,
        fn_drain_tx,
        strs,
    )?;
    let fn_gpu_draw = emit_r5_gpu_draw(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_irq_stat = emit_r5_irq_stat(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;

    // 4. `_boot_main`: Boot RX Self-Hash -> PCI NVMe + VGA Init -> PIT/PIC IRQ0 Init -> `os_pure_kernel_step` BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.emit_call_rel32_to(fn_pci_init)?;
    a.emit_call_rel32_to(fn_pit_pic_init)?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5_IO_BUF_VADDR as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Ring-0 Serial Loop (with `sti` enabled during idle/polling for real IRQ0 ticks!)
    let main_loop = a.pos();
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rbx,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5_IO_BUF_VADDR as u32,
        },
        Sti,
    ])?;

    let rx_wait = a.pos();
    a.insts(&[
        MovImm16 {
            dst: Rdx,
            imm16: 0x03fd,
        },
        InDx { is_32: false },
        TestAlImm8(1),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait)?;
    a.insts(&[
        MovImm8 {
            dst: Rdx,
            imm8: 0xf8,
        },
        InDx { is_32: false },
        CmpAlImm8(0x0d),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait)?;
    a.inst(CmpAlImm8(0x0a))?;
    let je_rx_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpR8Imm8 {
        lhs: Rbx,
        imm8: 0xff,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Uge), rx_wait)?;
    a.insts(&[
        StoreMem {
            width: U8,
            mem: BridgeMem::Sib {
                base: Rsi,
                idx: Rbx,
                scale: Scale1,
                disp: Disp8(8),
            },
            src: Rax,
        },
        IncReg {
            is_64: false,
            reg: Rbx,
        },
    ])?;
    a.emit_jmp_rel8_to(rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.insts(&[
        Cli,
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rbx,
        },
    ])?;

    // Helper closure to match exact command string at `[rsi+8..]` (len in ebx)
    let mut emit_cmd_dispatch = |cmd: &[u8], target_fn: usize| -> Result<(), CallError> {
        a.inst(CmpRI8 {
            width: W32,
            lhs: Rbx,
            imm8: (cmd.len()) as i8,
        })?;
        let mut misses = vec![a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?];
        // Check first 4 bytes
        let w0 = u32::from_le_bytes([cmd[0], cmd[1], cmd[2], cmd[3]]);
        a.inst(CmpMemImm32 {
            is_64: false,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: (w0) as i32,
        })?;
        misses.push(a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?);
        // Check remaining bytes (cmd.len() is 7..12)
        if cmd.len() >= 8 {
            let w1 = u32::from_le_bytes([cmd[4], cmd[5], cmd[6], cmd[7]]);
            a.inst(CmpMemImm32 {
                is_64: false,
                mem: BridgeMem::BaseDisp {
                    base: Rsi,
                    disp: Disp8(12),
                },
                imm32: (w1) as i32,
            })?;
            misses.push(a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?);
            for (k, &b) in cmd[8..].iter().enumerate() {
                a.inst(CmpMem8Imm8 {
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8((16 + k) as i8),
                    },
                    imm8: b,
                })?;
                misses.push(a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?);
            }
        } else {
            for (k, &b) in cmd[4..].iter().enumerate() {
                a.inst(CmpMem8Imm8 {
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8((12 + k) as i8),
                    },
                    imm8: b,
                })?;
                misses.push(a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?);
            }
        }
        a.emit_call_rel32_to(target_fn)?;
        a.emit_call_rel32_to(fn_drain_tx)?;
        a.emit_jmp_rel32_to(main_loop)?;
        for m in misses {
            a.patch_rel8_here(m)?;
        }
        Ok(())
    };

    emit_cmd_dispatch(b"nvme_write", fn_nvme_write)?;
    emit_cmd_dispatch(b"nvme_read", fn_nvme_read)?;
    emit_cmd_dispatch(b"nvme_partial", fn_nvme_partial)?;
    emit_cmd_dispatch(b"dma_neg", fn_dma_neg)?;
    emit_cmd_dispatch(b"gpu_draw", fn_gpu_draw)?;
    emit_cmd_dispatch(b"irq_stat", fn_irq_stat)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step` (handles `help`, `set`, `get`, `shutdown`, etc.)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5_IO_BUF_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5_OS_WORLD_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
        MovRR {
            width: U32,
            dst: Rcx,
            src: Rbx,
        },
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.inst(XchgAcc {
        is_64: false,
        reg: Rbx,
    })?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.inst(TestRR {
        width: U32,
        lhs: Rbx,
        rhs: Rbx,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Eq), main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS7_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "R5-HW trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off, irq0_off, irq_spurious_off))
}
