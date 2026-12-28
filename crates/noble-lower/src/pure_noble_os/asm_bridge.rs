#![forbid(unsafe_code)]
//! Pure-Rust x86-64 PVH & NOS-4 hardware-bridge trampolines.

use noble_ssa::nssa_call_ir::CallError;

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, CtrlReg::*, DataSegReg::*, DispKind::*, Gpr::*,
    HighByteReg::*, MemWidth::*, OsBridgeInst, OsBridgeInst::*, PortIoWidth, ShiftOp::*,
    SibScale::*, StringOp::*, WordWidth::*, ZxSrcWidth,
};

use super::layout::*;

// ============================================================================
// 2. Tiny Pure-Rust x86-64 PVH + 4 KiB W^X + COM1 + Poweroff Trampoline
// ============================================================================

/// Pure-Rust Adapted LAP x86-64 OS hardware-bridge assembler with checked label patching.
///
/// **Structural Invariant:** ZERO raw x86-64 byte emitters exist (`emit`/`emit_u*` removed).
/// Every 64-bit / shared x86 instruction is emitted exclusively through [`OsBridgeInst::encode`];
/// the sole non-64-bit transition bytes live in [`Self::emit_pvh_pm32_lgdt_far_jmp`] (14 B
/// 32-bit protected-mode `lgdt [abs32]; jmp far 0x0008:start64`), and non-executable embedded
/// read-only tables/strings use [`Self::emit_rodata`].
pub(crate) struct TrampolineAsm {
    pub(super) code: Vec<u8>,
}

impl TrampolineAsm {
    pub(super) fn new() -> Self {
        Self {
            code: Vec::with_capacity(384),
        }
    }

    pub(super) fn with_capacity(cap: usize) -> Self {
        Self {
            code: Vec::with_capacity(cap),
        }
    }

    pub(super) fn pos(&self) -> usize {
        self.code.len()
    }

    /// Encode one strongly typed bidirectional [`OsBridgeInst`] fail-closed.
    pub(super) fn inst(&mut self, inst: OsBridgeInst) -> Result<(), CallError> {
        inst.encode(&mut self.code).map_err(|e| {
            CallError::new(
                "E_PURE_OS_LAP_ENCODE",
                format!("failed encoding OsBridgeInst {inst:?}: {e}"),
            )
        })
    }

    /// Encode a slice of strongly typed [`OsBridgeInst`] instructions fail-closed.
    pub(super) fn insts(&mut self, list: &[OsBridgeInst]) -> Result<(), CallError> {
        for &inst in list {
            self.inst(inst)?;
        }
        Ok(())
    }

    /// Emit non-executable embedded read-only data bytes (e.g. COM1 init table, ASCII strings).
    pub(super) fn emit_rodata(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    /// Irreducible 14-byte 32-bit protected-mode transition (`lgdt [abs32]; jmp far 0x0008:start64`).
    ///
    /// Invalid in 64-bit long mode (`0F 01 15` is RIP-relative in 64-bit mode and `0xEA` is `#UD`),
    /// so it is isolated strictly to this single PVH boot descriptor-load + CS-reload helper.
    fn emit_pvh_pm32_lgdt_far_jmp(&mut self, gdtr_vaddr: u32, start64_vaddr: u32) {
        self.code.extend_from_slice(&[0x0f, 0x01, 0x15]); // 32-bit lgdt [disp32]
        self.code.extend_from_slice(&gdtr_vaddr.to_le_bytes());
        self.code.push(0xea); // 32-bit jmp far ptr16:32
        self.code.extend_from_slice(&start64_vaddr.to_le_bytes());
        self.code.extend_from_slice(&0x0008u16.to_le_bytes());
    }

    /// Shared 61-byte PVH 32-bit protected-mode -> 64-bit long-mode entry sequence:
    /// 47 B of typed [`OsBridgeInst`] instructions + 14 B [`Self::emit_pvh_pm32_lgdt_far_jmp`].
    pub(super) fn emit_pvh_pm32_entry(
        &mut self,
        pml4_vaddr: u32,
        gdtr_vaddr: u32,
    ) -> Result<(), CallError> {
        self.insts(&[
            Cli,
            Cld,
            MovFromCr { dst: Rax, cr: Cr4 },
            AluRI8 {
                width: W32,
                op: Bor,
                dst: Rax,
                imm8: 0x20,
            },
            MovToCr { cr: Cr4, src: Rax },
            MovImm32Z {
                dst: Rax,
                imm32: pml4_vaddr,
            },
            MovToCr { cr: Cr3, src: Rax },
            MovImm32Z {
                dst: Rcx,
                imm32: 0xc000_0080,
            },
            Rdmsr,
            AluEaxImm32 {
                op: Bor,
                imm32: 0x0000_0900,
            },
            Wrmsr,
            MovFromCr { dst: Rax, cr: Cr0 },
            AluRI8 {
                width: W32,
                op: Band,
                dst: Rax,
                imm8: -5,
            },
            AluEaxImm32 {
                op: Bor,
                imm32: 0x8001_0002u32 as i32,
            },
            MovToCr { cr: Cr0, src: Rax },
        ])?;
        let start64_vaddr = RX_LOAD_VADDR + (self.pos() as u64) + 14;
        self.emit_pvh_pm32_lgdt_far_jmp(gdtr_vaddr, start64_vaddr as u32);
        Ok(())
    }

    /// Emit `mov dx, port; mov al, val; out dx, al`.
    pub(super) fn emit_outb_imm(&mut self, port: u16, val: u8) -> Result<(), CallError> {
        self.insts(&[
            MovImm16 {
                dst: Rdx,
                imm16: port,
            },
            MovImm8 {
                dst: Rax,
                imm8: val,
            },
            OutDx {
                width: PortIoWidth::U8,
            },
        ])
    }

    /// Emit `mov dx, port; mov ax, val; out dx, ax`.
    pub(super) fn emit_outw_imm(&mut self, port: u16, val: u16) -> Result<(), CallError> {
        self.insts(&[
            MovImm16 {
                dst: Rdx,
                imm16: port,
            },
            MovImm16 {
                dst: Rax,
                imm16: val,
            },
            OutDx {
                width: PortIoWidth::U16,
            },
        ])
    }

    /// Emit a relative 8-bit conditional jump placeholder and return the index of the rel8 byte.
    pub(super) fn emit_jcc_rel8_placeholder(&mut self, cc: BridgeCond) -> Result<usize, CallError> {
        self.inst(JccRel8 { cc, rel8: 0 })?;
        Ok(self.pos() - 1)
    }

    /// Emit a relative 8-bit unconditional jump placeholder and return the index of the rel8 byte.
    pub(super) fn emit_jmp_rel8_placeholder(&mut self) -> Result<usize, CallError> {
        self.inst(JmpRel8 { rel8: 0 })?;
        Ok(self.pos() - 1)
    }

    /// Emit a `jrcxz rel8` placeholder and return the index of the rel8 byte.
    pub(super) fn emit_jrcxz_rel8_placeholder(&mut self) -> Result<usize, CallError> {
        self.inst(JrcxzRel8 { rel8: 0 })?;
        Ok(self.pos() - 1)
    }

    fn checked_rel8_to(&self, target_off: usize) -> Result<i8, CallError> {
        let next_ip = self.pos() + 2;
        let delta = (target_off as isize) - (next_ip as isize);
        i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 branch delta {delta} out of i8 range"),
            )
        })
    }

    fn emit_rel8_to(
        &mut self,
        target_off: usize,
        build: impl FnOnce(i8) -> OsBridgeInst,
    ) -> Result<(), CallError> {
        let rel8 = self.checked_rel8_to(target_off)?;
        self.inst(build(rel8))
    }

    /// Emit a relative 8-bit conditional backward jump to `target_off`.
    pub(super) fn emit_jcc_rel8_to(
        &mut self,
        cc: BridgeCond,
        target_off: usize,
    ) -> Result<(), CallError> {
        self.emit_rel8_to(target_off, |rel8| JccRel8 { cc, rel8 })
    }

    /// Emit a relative 8-bit unconditional jump to `target_off`.
    pub(super) fn emit_jmp_rel8_to(&mut self, target_off: usize) -> Result<(), CallError> {
        self.emit_rel8_to(target_off, |rel8| JmpRel8 { rel8 })
    }

    /// Emit `loop rel8` to `target_off`.
    pub(super) fn emit_loop_rel8_to(&mut self, target_off: usize) -> Result<(), CallError> {
        self.emit_rel8_to(target_off, |rel8| LoopRel8 { rel8 })
    }

    /// Patch a previously emitted rel8 placeholder to jump to the current position.
    pub(super) fn patch_rel8_here(&mut self, patch_idx: usize) -> Result<(), CallError> {
        let next_ip = patch_idx + 1;
        let delta = (self.pos() as isize) - (next_ip as isize);
        let rel = i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 forward patch delta {delta} out of i8 range"),
            )
        })?;
        self.code[patch_idx] = rel as u8;
        Ok(())
    }

    /// Patch multiple rel8 placeholders to jump to the current position.
    pub(super) fn patch_all_rel8_here(&mut self, patches: &[usize]) -> Result<(), CallError> {
        patches.iter().try_for_each(|&p| self.patch_rel8_here(p))
    }

    fn emit_rel32_placeholder(&mut self, inst: OsBridgeInst) -> Result<usize, CallError> {
        self.inst(inst)?;
        Ok(self.pos() - 4)
    }

    fn checked_rel32_to(
        &self,
        inst_len: usize,
        target_off: usize,
        op_name: &str,
    ) -> Result<i32, CallError> {
        let next_ip = self.pos() + inst_len;
        let delta = (target_off as isize) - (next_ip as isize);
        i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("{op_name} rel32 delta {delta} out of i32 range"),
            )
        })
    }

    /// Emit `jmp rel32` placeholder and return displacement index.
    pub(super) fn emit_jmp_rel32_placeholder(&mut self) -> Result<usize, CallError> {
        self.emit_rel32_placeholder(JmpRel32 { rel32: 0 })
    }

    /// Emit `jmp rel32` to known `target_off`.
    pub(super) fn emit_jmp_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let rel32 = self.checked_rel32_to(5, target_off, "jmp")?;
        self.inst(JmpRel32 { rel32 })
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) placeholder and return displacement index.
    pub(super) fn emit_jcc_rel32_placeholder(
        &mut self,
        cc: BridgeCond,
    ) -> Result<usize, CallError> {
        self.emit_rel32_placeholder(JccRel32 { cc, rel32: 0 })
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) to known `target_off`.
    pub(super) fn emit_jcc_rel32_to(
        &mut self,
        cc: BridgeCond,
        target_off: usize,
    ) -> Result<(), CallError> {
        let rel32 = self.checked_rel32_to(6, target_off, "jcc")?;
        self.inst(JccRel32 { cc, rel32 })
    }

    /// Emit `call rel32` to known `target_off` inside the trampoline.
    pub(super) fn emit_call_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let rel32 = self.checked_rel32_to(5, target_off, "call")?;
        self.inst(CallRel32 { rel32 })
    }

    /// Emit `call rel32` targeting an absolute virtual address (relative to `RX_LOAD_VADDR`).
    pub(super) fn emit_call_abs_vaddr(&mut self, target_vaddr: u64) -> Result<(), CallError> {
        let next_vaddr = RX_LOAD_VADDR
            .checked_add((self.pos() + 5) as u64)
            .ok_or_else(|| CallError::new("E_PURE_OS_ASM_RANGE", "call next_vaddr overflow"))?;
        let delta = (target_vaddr as i128) - (next_vaddr as i128);
        let rel32 = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("call rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.inst(CallRel32 { rel32 })
    }

    /// Emit `call rel32` placeholder and return the offset of the 4-byte displacement.
    pub(super) fn emit_call_rel32_placeholder(&mut self) -> Result<usize, CallError> {
        self.emit_rel32_placeholder(CallRel32 { rel32: 0 })
    }

    /// Patch a previously emitted `rel32` placeholder (`call`/`jmp`/`jcc`) to target `target_off`.
    pub(super) fn patch_call_rel32_to(
        &mut self,
        disp_idx: usize,
        target_off: usize,
    ) -> Result<(), CallError> {
        let next_ip = disp_idx + 4;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel32 patch delta {delta} out of i32 range"),
            )
        })?;
        self.code[disp_idx..disp_idx + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }

    /// Patch a previously emitted `rel32` placeholder (`call`/`jmp`/`jcc`) to target the current position.
    pub(super) fn patch_call_rel32_here(&mut self, disp_idx: usize) -> Result<(), CallError> {
        let here = self.pos();
        self.patch_call_rel32_to(disp_idx, here)
    }

    /// Patch multiple `rel32` placeholders (`call`/`jmp`/`jcc`) to target the current position.
    pub(super) fn patch_all_call_rel32_here(&mut self, patches: &[usize]) -> Result<(), CallError> {
        patches
            .iter()
            .try_for_each(|&p| self.patch_call_rel32_here(p))
    }

    fn emit_port_out8(&mut self, dl: u8, val: u8) -> Result<(), CallError> {
        self.insts(&[
            MovImm8 { dst: Rdx, imm8: dl },
            MovImm8 {
                dst: Rax,
                imm8: val,
            },
            OutDx {
                width: PortIoWidth::U8,
            },
        ])
    }

    /// Emit COM1 (`0x3f8..0x3fc`) UART register initialization (8N1, FIFO enabled, DTR/RTS set).
    pub(super) fn emit_com1_uart_init(&mut self) -> Result<(), CallError> {
        self.inst(MovImm16 {
            dst: Rdx,
            imm16: 0x03f9,
        })?;
        [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)]
            .into_iter()
            .try_for_each(|(dl, val)| self.emit_port_out8(dl, val))
    }
}

/// Assemble the complete pure-Rust x86-64 PVH boot + 4 KiB W^X + COM1 serial + poweroff
/// trampoline placed at `0x0020_0000`.
pub fn assemble_pvh_trampoline() -> Result<Vec<u8>, CallError> {
    let mut a = TrampolineAsm::new();

    // ------------------------------------------------------------------------
    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    //    Entered with CR0.PE=1, CR0.PG=0, flat 32-bit descriptors.
    // ------------------------------------------------------------------------
    a.emit_pvh_pm32_entry(PML4_VADDR as u32, GDTR_VADDR as u32)?;

    // ------------------------------------------------------------------------
    // 2. 64-bit Long Mode Entry (`_start64`)
    // ------------------------------------------------------------------------
    // Load 64-bit data segment selector 0x10 into ds/es/ss/fs/gs
    a.insts(&[
        MovImm32Z {
            dst: Rax,
            imm32: 0x00000010,
        },
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovSegFromReg { seg: Fs, src: Rax },
        MovSegFromReg { seg: Gs, src: Rax },
    ])?;

    // Set 16-byte-aligned Ring-0 stack pointer `rsp = 0x0022_0000`
    // (guarded below by unmapped P=0 page at `0x0021_B000`)
    a.inst(MovImm32Z {
        dst: Rsp,
        imm32: STACK_TOP_VADDR as u32,
    })?;

    // Zero `os_world` (16 KiB) + `io_buf` (4 KiB) = 20,480 B = 2,560 qwords
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000a00,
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

    // Initialize COM1 UART (0x3F8, 115200 8N1, FIFO enabled)
    a.emit_outb_imm(0x03f9, 0x00)?; // IER = 0 (polling mode)
    a.emit_outb_imm(0x03fb, 0x80)?; // LCR = 0x80 (DLAB = 1)
    a.emit_outb_imm(0x03f8, 0x01)?; // DLL = 1 (115200 baud)
    a.emit_outb_imm(0x03f9, 0x00)?; // DLM = 0
    a.emit_outb_imm(0x03fb, 0x03)?; // LCR = 0x03 (8N1, DLAB = 0)
    a.emit_outb_imm(0x03fa, 0xc7)?; // FCR = 0xC7 (FIFO enable + clear)
    a.emit_outb_imm(0x03fc, 0x03)?; // MCR = 0x03 (DTR | RTS)

    // Boot Init Call: os_pure_kernel_step(os_world, io_buf, BOOT_INIT=0, 0)
    // `rsp` is 16-byte aligned before `call`, so callee sees `rsp % 16 == 8` (System V ABI + Lean halign).
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: IO_BUF_VADDR as u32,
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
    let call_drain_boot = a.emit_call_rel32_placeholder()?;

    // ------------------------------------------------------------------------
    // 3. Main Interactive Serial Loop
    // ------------------------------------------------------------------------
    let main_loop_off = a.pos();
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rbx,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: IO_BUF_VADDR as u32,
        },
    ])?;

    let rx_wait_off = a.pos();
    a.insts(&[
        MovImm16 {
            dst: Rdx,
            imm16: 0x03fd,
        },
        InDx { is_32: false },
        TestAlImm8(1),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait_off)?; // jz rx_wait

    a.insts(&[
        MovImm16 {
            dst: Rdx,
            imm16: 0x03f8,
        },
        InDx { is_32: false },
        CmpAlImm8(0x0d),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), rx_wait_off)?; // je rx_wait
    a.inst(CmpAlImm8(0x0a))?;
    let je_rx_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?; // je rx_done

    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: 0xff,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Uge), rx_wait_off)?; // jae rx_wait (drop overflow until '\n')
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
    a.emit_jmp_rel8_to(rx_wait_off)?; // jmp rx_wait

    // rx_done:
    a.patch_rel8_here(je_rx_done)?;
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: OS_WORLD_VADDR as u32,
        },
    ])?;
    // rsi is already IO_BUF_VADDR
    a.insts(&[
        MovImm32Z { dst: Rdx, imm32: 1 },
        MovRR {
            width: U64,
            dst: Rcx,
            src: Rbx,
        },
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.inst(MovRR {
        width: U64,
        dst: Rbx,
        src: Rax,
    })?;
    let call_drain_step = a.emit_call_rel32_placeholder()?;
    a.inst(TestRR {
        width: U64,
        lhs: Rbx,
        rhs: Rbx,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), main_loop_off)?; // jz main_loop

    // ------------------------------------------------------------------------
    // 4. Clean VM Poweroff (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM)
    // ------------------------------------------------------------------------
    // Wait until COM1 transmitter is completely empty (LSR & 0x60 == 0x60)
    a.inst(MovImm16 {
        dst: Rdx,
        imm16: 0x03fd,
    })?;
    let flush_wait_off = a.pos();
    a.insts(&[
        InDx { is_32: false },
        AluAlImm8 {
            op: Band,
            imm8: 0x60,
        },
        CmpAlImm8(0x60),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), flush_wait_off)?; // jne flush_wait

    // ACPI S5 / hypervisor poweroff sequence:
    a.emit_outw_imm(0x0604, 0x2000)?; // QEMU PIIX4 / Q35 ACPI S5
    a.emit_outb_imm(0x03c0, 0x34)?; // Cloud Hypervisor 54.0 ACPI GED S5
    a.emit_outb_imm(0x0600, 0x34)?; // Cloud Hypervisor alternate PM S5
    a.emit_outw_imm(0xb004, 0x2000)?; // Bochs / legacy QEMU S5
    a.emit_outb_imm(0x0cf9, 0x06)?; // PCI reset (clean exit on QEMU -no-reboot)
    a.emit_outb_imm(0x0064, 0xfe)?; // i8042 reset

    let halt_off = a.pos();
    a.insts(&[Cli, Hlt])?;
    a.emit_jmp_rel8_to(halt_off)?; // jmp halt

    // ------------------------------------------------------------------------
    // 5. `drain_tx` Helper (preserves callee-saved `rbx`)
    //    Reads `tx_len = min([io_buf + 0], 512)` and streams `[io_buf + 8..]` to COM1.
    // ------------------------------------------------------------------------
    a.patch_call_rel32_here(call_drain_boot)?;
    a.patch_call_rel32_here(call_drain_step)?;

    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        CmpRI32 {
            is_64: true,
            lhs: Rcx,
            imm32: 0x200,
        },
    ])?;
    let jbe_tx_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?; // jbe tx_ok
    a.inst(MovImm32Z {
        dst: Rcx,
        imm32: 0x00000200,
    })?;

    a.patch_rel8_here(jbe_tx_ok)?;
    a.insts(&[
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rsi,
            imm8: 8,
        },
        TestRR {
            width: U64,
            lhs: Rcx,
            rhs: Rcx,
        },
    ])?;
    let jz_tx_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?; // jz tx_done

    let tx_loop_off = a.pos();
    a.inst(MovImm16 {
        dst: Rdx,
        imm16: 0x03fd,
    })?;
    let tx_wait_off = a.pos();
    a.insts(&[InDx { is_32: false }, TestAlImm8(0x20)])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), tx_wait_off)?; // jz tx_wait

    a.insts(&[
        LoadMem {
            width: U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        IncReg {
            is_64: true,
            reg: Rsi,
        },
        MovImm16 {
            dst: Rdx,
            imm16: 0x03f8,
        },
        OutDx {
            width: PortIoWidth::U8,
        },
        DecReg {
            is_64: true,
            reg: Rcx,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), tx_loop_off)?; // jnz tx_loop

    a.patch_rel8_here(jz_tx_done)?;
    a.inst(Ret)?;

    if a.code.len() > MAX_TRAMPOLINE_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok(a.code)
}

// ============================================================================
// 2B. NOS-4 Pure-Rust x86-64 Hardware Bridge (IDT + VirtIO-blk + VirtIO-net)
// ============================================================================

/// Helper: emit `com1_putc(al = byte)` (clobbers `dx`; preserves `rax, rbx, rcx, rsi, rdi, rbp`).
pub(super) fn emit_nos4_com1_putc(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rax),
        MovImm16 {
            dst: Rdx,
            imm16: 0x03fd,
        },
    ])?;
    let wait = a.pos();
    a.insts(&[InDx { is_32: false }, TestAlImm8(0x20)])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait)?;
    a.insts(&[
        PopReg(Rax),
        MovImm8 {
            dst: Rdx,
            imm8: 0xf8,
        },
        OutDx {
            width: PortIoWidth::U8,
        },
        Ret,
    ])?;
    Ok(fn_off)
}

/// Helper: emit `drain_tx` reading `tx_len = min([io_buf_vaddr], 512)` to COM1.
pub(crate) fn emit_drain_tx_vaddr(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    io_buf_vaddr: u32,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: io_buf_vaddr,
        },
        StringInst {
            rep: false,
            op: Lods,
            width: U64,
        },
        MovRR {
            width: U32,
            dst: Rcx,
            src: Rax,
        },
        CmpR16Imm16 {
            lhs: Rcx,
            imm16: 0x0200,
        },
    ])?;
    let jbe_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?;
    a.inst(MovImm16 {
        dst: Rcx,
        imm16: 0x0200,
    })?;
    a.patch_rel8_here(jbe_ok)?;
    let jrcxz_done = a.emit_jrcxz_rel8_placeholder()?;
    let loop_off = a.pos();
    a.inst(StringInst {
        rep: false,
        op: Lods,
        width: U8,
    })?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_loop_rel8_to(loop_off)?;
    a.patch_rel8_here(jrcxz_done)?;
    a.inst(Ret)?;
    Ok(fn_off)
}

/// Helper: emit `drain_tx` reading `tx_len = min([io_buf], 512)` to COM1.
pub(super) fn emit_nos4_drain_tx(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    emit_drain_tx_vaddr(a, fn_com1_putc, layout.io_buf as u32)
}

/// Helper: emit shared `vring_kick(rsi=avail_vaddr, dx=desc_id, rdi=notify_addr, ax=q_idx) -> ax=new_avail_idx`.
/// Publishes `desc_id` into `avail.ring[idx & 15]`, increments `avail.idx` with `sfence`/`mfence`,
/// and rings the VirtIO MMIO queue doorbell. Clobbers `rax, rcx, r8`.
pub(super) fn emit_nos4_vring_kick(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(2),
            },
        },
        MovRR {
            width: U32,
            dst: R8,
            src: Rcx,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: R8,
            imm8: 15,
        },
        StoreMem {
            width: U16,
            mem: BridgeMem::Sib {
                base: Rsi,
                idx: R8,
                scale: Scale2,
                disp: Disp8(4),
            },
            src: Rdx,
        },
        Sfence,
        IncReg {
            is_64: false,
            reg: Rcx,
        },
        StoreMem {
            width: U16,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(2),
            },
            src: Rcx,
        },
        Mfence,
        StoreMem {
            width: U16,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: Rcx,
        },
        Ret,
    ])?;
    Ok(fn_off)
}

/// Helper: emit clean VM poweroff sequence (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM).
pub(super) fn emit_nos4_poweroff(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.inst(MovImm16 {
        dst: Rdx,
        imm16: 0x03fd,
    })?;
    let flush_wait = a.pos();
    a.insts(&[
        InDx { is_32: false },
        AluAlImm8 {
            op: Band,
            imm8: 0x60,
        },
        CmpAlImm8(0x60),
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), flush_wait)?;
    a.insts(&[
        MovImm8 {
            dst: Rdx,
            imm8: 0xc0,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x34,
        },
        OutDx {
            width: PortIoWidth::U8,
        },
    ])?;
    a.emit_outw_imm(0x0604, 0x2000)?; // QEMU PIIX4/Q35 ACPI S5 (dx=0x0604)
    a.insts(&[
        MovImm8 { dst: Rdx, imm8: 0 },
        MovImm8 {
            dst: Rax,
            imm8: 0x34,
        },
        OutDx {
            width: PortIoWidth::U8,
        },
    ])?;
    a.emit_outb_imm(0x0cf9, 0x06)?; // PCI reset (clean exit on QEMU -no-reboot)
    let halt_off = a.pos();
    a.insts(&[Cli, Hlt])?;
    a.emit_jmp_rel8_to(halt_off)?;
    Ok(fn_off)
}

/// Byte offset within the NOS-4 IDT stub table for exception vector `vec` (`0..31`).
/// `#UD` (6), `#GP` (13), and `#PF` (14) get dedicated stubs; all other
/// vectors `0..31` route to the shared fault stub (`'?'`) and perform clean poweroff.
pub(super) const fn nos4_idt_stub_delta(vec: usize) -> usize {
    match vec {
        6 => 0,
        13 => 4,
        14 => 8,
        _ => 12,
    }
}

/// Helper: emit compact 64-bit IDT exception stubs (`#UD='6'`, `#GP='G'`, `#PF='P'`, `other='?'`)
/// + `fault_common` (logs `!<tag>\n` to COM1 and triggers clean ACPI S5 poweroff).
pub(super) fn emit_nos4_idt_stubs(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    fn_poweroff: usize,
) -> Result<usize, CallError> {
    let stubs_off = a.pos();
    a.insts(&[
        PushImm8(54),
        JmpRel8 { rel8: 10 },
        PushImm8(71),
        JmpRel8 { rel8: 6 },
        PushImm8(80),
        JmpRel8 { rel8: 2 },
        PushImm8(63),
        PopReg(Rbx),
        MovImm8 {
            dst: Rax,
            imm8: 0x21,
        },
    ])?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.inst(MovRR {
        width: U8,
        dst: Rax,
        src: Rbx,
    })?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.inst(MovImm8 {
        dst: Rax,
        imm8: 0x0a,
    })?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;
    Ok(stubs_off)
}

/// Configuration for emitting a 2 MiB UC RW+NX MMIO page-table mapper.
#[derive(Clone, Copy)]
pub(crate) struct MapMmio2mSpec {
    pub(crate) pml4_vaddr: u32,
    pub(crate) pt_next_disp: i8,
    pub(crate) pool_end_vaddr: Option<u32>,
}

/// Helper: emit compact `map_mmio_2m(rdi = phys_addr)` dynamic 2 MiB UC RW+NX page-table mapper.
/// Single unified loop over PML4 (shift 39) -> PDPT (shift 30) -> PD (shift 21).
/// Optionally enforces an explicit `pool_end_vaddr` bounds check (`cli; hlt` on OOM).
/// Requires `rbp = state_vaddr`. Clobbers `rax, rcx, rdx, r8, r9`.
pub(crate) fn emit_map_mmio_2m_with_spec(
    a: &mut TrampolineAsm,
    spec: &MapMmio2mSpec,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rax,
            src: Rdi,
        },
        AluRaxImm32 {
            op: Band,
            imm32: 0xffe00000u32 as i32,
        },
        MovImm32Z {
            dst: R8,
            imm32: spec.pml4_vaddr,
        },
        MovImm8 {
            dst: R9,
            imm8: 0x27,
        },
    ])?;

    let lvl_loop = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rdx,
            src: Rax,
        },
        MovRR {
            width: U8,
            dst: Rcx,
            src: R9,
        },
        Shift64Cl { op: Shr, dst: Rdx },
        AluRI32 {
            is_64: false,
            op: Band,
            dst: Rdx,
            imm32: 0x1ff,
        },
        CmpR8Imm8 {
            lhs: R9,
            imm8: 0x15,
        },
    ])?;
    let je_pde = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
        },
        TestR8Imm8 { lhs: Rcx, imm8: 1 },
    ])?;
    let jnz_pres = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(LoadMem {
        width: U64,
        dst: Rcx,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(spec.pt_next_disp),
        },
    })?;
    let jae_oom = match spec.pool_end_vaddr {
        Some(pool_end) => {
            a.inst(CmpRI32 {
                is_64: true,
                lhs: Rcx,
                imm32: pool_end as i32,
            })?;
            Some(a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Uge))?)
        }
        None => None,
    };
    a.insts(&[
        AluMem32Imm32 {
            op: Add,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(spec.pt_next_disp),
            },
            imm32: 0x1000,
        },
        AluRI8 {
            width: W64,
            op: Bor,
            dst: Rcx,
            imm8: 3,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
            src: Rcx,
        },
    ])?;
    a.patch_rel8_here(jnz_pres)?;
    a.insts(&[
        AluR16Imm16 {
            op: Band,
            dst: Rcx,
            imm16: 0xf000,
        },
        MovRR {
            width: U64,
            dst: R8,
            src: Rcx,
        },
        AluR8Imm8 {
            op: Sub,
            dst: R9,
            imm8: 9,
        },
    ])?;
    a.emit_jmp_rel8_to(lvl_loop)?;

    a.patch_rel8_here(je_pde)?;
    a.insts(&[
        AluAlImm8 {
            op: Bor,
            imm8: (PTE_PRESENT | PTE_WRITABLE | PTE_PWT_PCD | PTE_PS_2M) as u8,
        },
        Bts64Imm8 {
            dst: Rax,
            bit: 0x3f,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
            src: Rax,
        },
        MovFromCr { dst: Rax, cr: Cr3 },
        MovToCr { cr: Cr3, src: Rax },
        Ret,
    ])?;

    if let Some(jae_oom) = jae_oom {
        a.patch_rel8_here(jae_oom)?;
        let local_hlt = a.pos();
        a.insts(&[Cli, Hlt])?;
        a.emit_jmp_rel8_to(local_hlt)?;
    }
    Ok(fn_off)
}

/// Helper: emit compact `map_mmio_2m(rdi = phys_addr)` dynamic 2 MiB UC RW+NX page-table mapper
/// for NOS-4 / NOS-7 / R5-HW layouts.
pub(super) fn emit_nos4_map_mmio_2m(
    a: &mut TrampolineAsm,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    emit_map_mmio_2m_with_spec(
        a,
        &MapMmio2mSpec {
            pml4_vaddr: layout.pml4 as u32,
            pt_next_disp: ST_MMIO_PT_NEXT,
            pool_end_vaddr: None,
        },
    )
}

/// Helper: emit compact PCI config helpers using implicit `r12d = 0x8000_0000 | (slot << 11)`:
/// - `pci_read32_r12(al = reg) -> eax` (clobbers `eax, edx`)
/// - `pci_write32_r12(al = reg, edx = val)` (clobbers `eax, edx, r8d`)
pub(super) fn emit_nos4_pci_helpers(a: &mut TrampolineAsm) -> Result<(usize, usize), CallError> {
    let fn_addr = a.pos();
    a.insts(&[
        Movzx32FromReg {
            src_width: ZxSrcWidth::U8,
            dst: Rax,
            src: Rax,
        },
        AluAlImm8 {
            op: Band,
            imm8: 0xfc,
        },
        AluRR {
            width: W32,
            op: Bor,
            dst: Rax,
            src: R12,
        },
        MovImm16 {
            dst: Rdx,
            imm16: 0x0cf8,
        },
        OutDx {
            width: PortIoWidth::U32,
        },
        MovImm8 {
            dst: Rdx,
            imm8: 0xfc,
        },
        Ret,
    ])?;

    let fn_read32 = a.pos();
    a.emit_call_rel32_to(fn_addr)?;
    a.insts(&[InDx { is_32: true }, Ret])?;

    let fn_write32 = a.pos();
    a.inst(MovRR {
        width: U32,
        dst: R8,
        src: Rdx,
    })?;
    a.emit_call_rel32_to(fn_addr)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: R8,
        },
        OutDx {
            width: PortIoWidth::U32,
        },
        Ret,
    ])?;

    Ok((fn_read32, fn_write32))
}

/// Helper: emit compact `virtio_setup_queue(r14=common, esi=q_idx, edx=desc_pa) -> rax=notify_addr`.
/// Also sets `avail.flags = 1` (`NO_INT`). Uses consecutive 4 KiB layout (`desc/+0x1000/+0x2000`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned.
pub(super) fn emit_nos4_virtio_setup_queue(
    a: &mut TrampolineAsm,
    fn_map_mmio: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        MovRR {
            width: U64,
            dst: Rbx,
            src: R14,
        },
        StoreMem {
            width: U16,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(22),
            },
            src: Rsi,
        },
        StoreMemImm16 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(24),
            },
            imm16: NOS4_VIRTIO_QSZ,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp32(0x1000),
            },
            imm8: 1,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(32),
            },
        },
        PushImm8(3),
        PopReg(Rcx),
    ])?;
    let q_lp = a.pos();
    a.insts(&[
        XchgAcc {
            is_64: false,
            reg: Rdx,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        XchgAcc {
            is_64: false,
            reg: Rdx,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        AluRI32 {
            is_64: false,
            op: Add,
            dst: Rdx,
            imm32: 0x1000,
        },
    ])?;
    a.emit_loop_rel8_to(q_lp)?;
    a.insts(&[
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(30),
            },
        },
        Imul64RegMem {
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_PCI_NOTIFY_MUL),
            },
        },
        Alu64RegMem {
            op: Add,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_PCI_NOTIFY),
            },
        },
        XchgAcc {
            is_64: true,
            reg: Rdi,
        },
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rdi,
        },
    ])?;
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.insts(&[
        StoreMemImm16 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(28),
            },
            imm16: 1,
        },
        Mfence,
        MovRR {
            width: U64,
            dst: Rax,
            src: Rsi,
        },
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Helper: emit compact `virtio_init_all()` — scans PCI bus 0 slots `0..31` (func 0) for VirtIO-blk
/// (`1AF4:1042/1001`) and VirtIO-net (`1AF4:1041/1000`), maps 64-bit MMIO BARs, and initializes queues.
/// `r12d = 0x8000_0000 | (slot << 11)`, `r13b = kind` (`0 = net`, `1 = blk`), `r13d >> 8 = 64` cap-walk limit.
/// Pushes 5 regs (`rbx, r12, r13, r14, r15`) -> 16-byte stack aligned.
pub(super) fn emit_nos4_virtio_init_all(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
    fn_map_mmio: usize,
    fn_setup_q: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        PushReg(R14),
        PushReg(R15),
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_MMIO_PT_NEXT),
            },
            imm32: (layout.mmio_pt_pool as u32) as i32,
        },
    ])?;

    a.inst(MovImm32Z {
        dst: R12,
        imm32: 0x80000000,
    })?;
    let dev_loop = a.pos();

    // Vendor 0x1AF4 + Device 0x1000/1041 (kind=0 net) or 0x1001/1042 (kind=1 blk)
    a.inst(MovImm8 { dst: Rax, imm8: 0 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.inst(CmpAxImm16(0x1af4))?;
    let jne_n0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 0x10,
        },
        AluAxImm16 {
            op: Sub,
            imm16: 0x1000,
        },
        CmpRI8 {
            width: W16,
            lhs: Rax,
            imm8: 1,
        },
    ])?;
    let jbe_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?;
    a.insts(&[
        AluRI8 {
            width: W16,
            op: Sub,
            dst: Rax,
            imm8: 65,
        },
        CmpRI8 {
            width: W16,
            lhs: Rax,
            imm8: 1,
        },
    ])?;
    let ja_n1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ugt))?;

    a.patch_rel8_here(jbe_ok)?;
    a.insts(&[
        MovHigh8Imm {
            dst: Ah,
            imm8: 0x40,
        },
        MovRR {
            width: U32,
            dst: R13,
            src: Rax,
        },
    ])?;

    // Enable PCI I/O + Mem + BusMaster + IntDisable (0x0407) & clear ST_PCI_COMMON
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: 0x00000407,
        },
        MovImm8 { dst: Rax, imm8: 4 },
    ])?;
    a.emit_call_rel32_to(fn_pci_write32)?;
    a.insts(&[
        AluMemImm8 {
            is_64: true,
            op: Band,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_PCI_COMMON),
            },
            imm8: 0,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x34,
        },
    ])?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluAlImm8 {
            op: Band,
            imm8: 0xfc,
        },
        Movzx32FromReg {
            src_width: ZxSrcWidth::U8,
            dst: Rsi,
            src: Rax,
        },
    ])?;

    let cap_loop = a.pos();
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rsi,
        imm8: 64,
    })?;
    let jb_cap_done = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ult))?;

    a.inst(MovRR {
        width: U32,
        dst: Rax,
        src: Rsi,
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: R15,
            src: Rax,
        },
        CmpAlImm8(9),
    ])?;
    let jne_cn0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 0x18,
        },
        CmpAlImm8(4),
    ])?;
    let ja_cn1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    a.insts(&[PushImm8(22), PopReg(Rcx), Bt32RR { dst: Rcx, bit: Rax }])?;
    let jnc_cn2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Uge))?;

    a.inst(Lea {
        is_64: false,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(4),
        },
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        Shift8Imm8 {
            op: Shl,
            dst: Rax,
            shamt: 2,
        },
        AluAlImm8 {
            op: Add,
            imm8: 0x10,
        },
        MovRR {
            width: U32,
            dst: Rbx,
            src: Rax,
        },
    ])?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.inst(TestAlImm8(1))?;
    let jnz_cn4 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rcx,
            src: Rax,
        },
        AluAlImm8 {
            op: Band,
            imm8: 0xf0,
        },
        PushReg(Rax),
        TestR8Imm8 { lhs: Rcx, imm8: 4 },
    ])?;
    let jz_b32 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(Lea {
        is_64: false,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(4),
        },
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        ShiftImm8 {
            is_64: true,
            op: Shl,
            dst: Rax,
            shamt: 0x20,
        },
        Alu64MemReg {
            op: Bor,
            mem: BridgeMem::BaseDisp {
                base: Rsp,
                disp: Zero,
            },
            src: Rax,
        },
    ])?;
    a.patch_rel8_here(jz_b32)?;
    a.insts(&[
        PopReg(Rbx),
        TestRR {
            width: U64,
            lhs: Rbx,
            rhs: Rbx,
        },
    ])?;
    let jz_cn5 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    a.inst(Lea {
        is_64: false,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluRR {
            width: W64,
            op: Add,
            dst: Rbx,
            src: Rax,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
        },
    ])?;
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: R15,
        },
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 0x18,
        },
        Bsf32RR { dst: Rcx, src: Rax },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: Rbp,
                idx: Rcx,
                scale: Scale8,
                disp: Disp8(ST_PCI_COMMON),
            },
            src: Rbx,
        },
        CmpAlImm8(2),
    ])?;
    let jne_cn6 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(Lea {
        is_64: false,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(16),
        },
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.inst(StoreMem {
        width: U64,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_PCI_NOTIFY_MUL),
        },
        src: Rax,
    })?;

    for p in [jne_cn0, ja_cn1, jnc_cn2, jnz_cn4, jz_cn5, jne_cn6] {
        a.patch_rel8_here(p)?;
    }
    a.insts(&[
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: R15,
            shamt: 8,
        },
        Movzx32FromReg {
            src_width: ZxSrcWidth::U8,
            dst: Rsi,
            src: R15,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rsi,
            imm8: -4,
        },
        AluRI32 {
            is_64: false,
            op: Sub,
            dst: R13,
            imm32: 0x100,
        },
    ])?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Uge), cap_loop)?;

    a.patch_call_rel32_here(jb_cap_done)?;

    // VirtIO 1.0 Modern Handshake on r14 = common_cfg
    a.insts(&[
        LoadMem {
            width: U64,
            dst: R14,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_PCI_COMMON),
            },
        },
        TestRR {
            width: U64,
            lhs: R14,
            rhs: R14,
        },
    ])?;
    let jz_n2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StoreMem {
            width: U8,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            src: Rax,
        },
        Mfence,
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            imm8: 1,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            imm8: 3,
        },
        PushImm8(1),
        PopReg(Rdx),
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Zero,
            },
            src: Rax,
        },
        LoadMem {
            width: U32,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(4),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Zero,
            },
            src: Rdx,
        },
        LoadMem {
            width: U32,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(4),
            },
        },
        TestR8Imm8 { lhs: Rcx, imm8: 1 },
    ])?;
    let jz_n3 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;

    a.inst(TestRR {
        width: U8,
        lhs: R13,
        rhs: R13,
    })?;
    let jz_nf = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: Rbx,
        src: Rbx,
    })?;
    a.patch_rel8_here(jz_nf)?;
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rbx,
            imm8: 32,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(12),
            },
            src: Rbx,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(8),
            },
            src: Rdx,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(12),
            },
            src: Rdx,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            imm8: 0x0b,
        },
        TestMem8Imm8 {
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            imm8: 8,
        },
    ])?;
    let jz_n4 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;

    a.inst(TestRR {
        width: U8,
        lhs: R13,
        rhs: R13,
    })?;
    let jz_net = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // ---- VirtIO-Blk Queue 0 ----
    a.insts(&[
        MovImm32Z {
            dst: Rax,
            imm32: layout.blk_vq_state as u32,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
            imm8: NOS4_VIRTIO_QSZ as u8,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rsi,
            src: Rsi,
        },
        MovImm32Z {
            dst: Rdx,
            imm32: layout.blk_desc as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_setup_q)?;
    a.inst(StoreMem {
        width: U64,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_BLK_NOTIFY),
        },
        src: Rax,
    })?;
    let jmp_drv_ok = a.emit_jmp_rel8_placeholder()?;

    // ---- VirtIO-Net Queues 0 & 1 ----
    a.patch_rel8_here(jz_net)?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_PCI_DEVICE),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_MAC),
            },
        },
        PushImm8(6),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_MAC + 5),
            },
        },
        AluEaxImm32 {
            op: Bor,
            imm32: 0xa2a0000,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_OUR_IP),
            },
            src: Rax,
        },
        AluAlImm8 { op: Bxor, imm8: 3 },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_PEER_IP),
            },
            src: Rax,
        },
    ])?;

    // Populate 16 RX descriptors & avail ring (BSS zeroed -> byte [rdi+9]=8 sets len=2048!)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: layout.net_rx_desc as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: layout.net_rx_bufs as u32,
        },
        MovImm32Z {
            dst: Rdx,
            imm32: layout.net_rx_avail as u32,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(2),
            },
            imm8: NOS4_VIRTIO_QSZ as u8,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    let rx_pop = a.pos();
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rsi,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(9),
            },
            imm8: 8,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(12),
            },
            imm8: 2,
        },
        StoreMem {
            width: U16,
            mem: BridgeMem::Sib {
                base: Rdx,
                idx: Rcx,
                scale: Scale2,
                disp: Disp8(4),
            },
            src: Rcx,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 16,
        },
        AluRI32 {
            is_64: false,
            op: Add,
            dst: Rsi,
            imm32: 0x800,
        },
        IncReg {
            is_64: false,
            reg: Rcx,
        },
        CmpR8Imm8 {
            lhs: Rcx,
            imm8: NOS4_VIRTIO_QSZ as u8,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), rx_pop)?;

    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rsi,
            src: Rsi,
        },
        MovImm32Z {
            dst: Rdx,
            imm32: layout.net_rx_desc as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_setup_q)?;
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_RX_NOTIFY),
            },
            src: Rax,
        },
        PushImm8(1),
        PopReg(Rsi),
        MovImm32Z {
            dst: Rdx,
            imm32: layout.net_tx_desc as u32,
        },
    ])?;
    a.emit_call_rel32_to(fn_setup_q)?;
    a.inst(StoreMem {
        width: U64,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_TX_NOTIFY),
        },
        src: Rax,
    })?;

    // Shared DRIVER_OK (+ ring RX doorbell if net!)
    a.patch_rel8_here(jmp_drv_ok)?;
    a.insts(&[
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(20),
            },
            imm8: 0x0f,
        },
        Mfence,
        TestRR {
            width: U8,
            lhs: R13,
            rhs: R13,
        },
    ])?;
    let jnz_no_rxdb = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_RX_NOTIFY),
            },
        },
        StoreMemImm16 {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
            imm16: 0,
        },
    ])?;
    a.patch_rel8_here(jnz_no_rxdb)?;

    for p in [jne_n0, ja_n1, jz_n2, jz_n3, jz_n4] {
        a.patch_call_rel32_here(p)?;
    }
    a.inst(AluR16Imm16 {
        op: Add,
        dst: R12,
        imm16: 0x0800,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Uge), dev_loop)?;

    a.insts(&[
        PopReg(R15),
        PopReg(R14),
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Helper: emit compact `blk_xfer_4k(rdi = is_write: 0=READ / 1=WRITE) -> rax (0 OK, -1 err/absent)`.
/// Uses zero-copy WRITE from `NOS4_CAFS_VADDR` and safe READ via `NOS4_BLK_BOUNCE_VADDR` + magic check.
/// Calls Lean-proved `os_virtio_blk_ring_exec` (`BUILD_3DESC_CHAIN` + `VALIDATE_USED`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned before every `call`.
pub(super) fn emit_nos4_blk_xfer_4k(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        MovRR {
            width: U32,
            dst: Rbx,
            src: Rdi,
        },
        CmpMemImm8 {
            is_64: true,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_BLK_NOTIFY),
            },
            imm8: 0,
        },
    ])?;
    let jnz_pres = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    let ret_m1 = a.pos();
    a.insts(&[PushImm8(-1), PopReg(Rax), PopReg(Rbx), Ret])?;

    a.patch_rel8_here(jnz_pres)?;
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp32(ST_BLK_REQ_HDR_OFF),
            },
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rbx,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(4),
            },
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(16),
            },
            imm8: 0xff,
        },
    ])?;

    a.insts(&[
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(32),
            },
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: Rdx,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rax,
            imm32: layout.blk_bounce as u32,
        },
        TestRR {
            width: U32,
            lhs: Rbx,
            rhs: Rbx,
        },
    ])?;
    let jz_rd_buf = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32Z {
        dst: Rax,
        imm32: layout.cafs as u32,
    })?;
    a.patch_rel8_here(jz_rd_buf)?;
    a.insts(&[
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        MovHigh8Imm {
            dst: Ah,
            imm8: 0x10,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        Lea {
            is_64: true,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(16),
            },
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: Rbx,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
    ])?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: layout.blk_vq_state as u32,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(32),
            },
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
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Sign, ret_m1)?;

    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (layout.blk_vq_state + 64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: layout.blk_desc as u32,
        },
        PushImm8(6),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: layout.blk_avail as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        LoadMem {
            width: U64,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_BLK_NOTIFY),
            },
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
    ])?;
    a.emit_call_rel32_to(fn_vring_kick)?;

    a.insts(&[
        MovImm32Z {
            dst: Rax,
            imm32: (layout.blk_vq_state + 16) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: layout.blk_used as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        DecReg {
            is_64: false,
            reg: Rcx,
        },
    ])?;
    let poll_used = a.pos();
    a.insts(&[
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(2),
            },
        },
        CmpRR {
            width: W16,
            lhs: Rax,
            rhs: Rsi,
        },
    ])?;
    let jne_used = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(Pause)?;
    a.emit_loop_rel8_to(poll_used)?;
    let jmp_f2 = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jne_used)?;
    a.insts(&[
        Lfence,
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rsi,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rdx,
            imm8: 15,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: Rdi,
                idx: Rdx,
                scale: Scale8,
                disp: Disp8(4),
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (layout.blk_vq_state + 1280) as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: Rdi,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
            src: Rcx,
        },
        AluRR {
            width: W32,
            op: Sub,
            dst: Rax,
            src: Rsi,
        },
        Movzx32FromReg {
            src_width: ZxSrcWidth::U16,
            dst: Rax,
            src: Rax,
        },
        AluRR {
            width: W64,
            op: Add,
            dst: Rax,
            src: Rsi,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp32(ST_BLK_IO_OFF),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rax,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(-16),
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
    ])?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: layout.blk_vq_state as u32,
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
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.inst(TestRR {
        width: U32,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_f3 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;

    a.inst(TestRR {
        width: U32,
        lhs: Rbx,
        rhs: Rbx,
    })?;
    let jnz_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: layout.blk_bounce as u32,
        },
        MovImm64 {
            dst: Rax,
            imm64: NOS4_CAFS_MAGIC,
        },
        CmpMemReg {
            width: W64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            rhs: Rax,
        },
    ])?;
    let jne_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: layout.cafs as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        MovHigh8Imm { dst: Ch, imm8: 2 },
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    a.patch_rel8_here(jnz_ok)?;
    a.patch_rel8_here(jne_ok)?;
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        PopReg(Rbx),
        Ret,
    ])?;

    a.patch_rel8_here(jmp_f2)?;
    a.patch_rel8_here(jnz_f3)?;
    a.insts(&[PushImm8(-1), PopReg(Rax), PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

pub(crate) enum NetTxNmshAuthMode {
    Plain,
    SignedAuth {
        auth_pkt_vaddr: u64,
        auth_ctx_vaddr: u64,
        blake3_auth_vaddr: u64,
    },
}

pub(crate) struct NetTxNmshSpec {
    pub(crate) net_io_vaddr: u64,
    pub(crate) net_pkt_buf_vaddr: u64,
    pub(crate) net_tx_desc_vaddr: u64,
    pub(crate) net_tx_buf_vaddr: u64,
    pub(crate) net_tx_avail_vaddr: u64,
    pub(crate) auth_mode: NetTxNmshAuthMode,
}

/// Shared zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`
/// emitter parameterized for both NOS-4 (unsigned) and NOS-7 (optional `os_blake3_auth_exec` signing).
pub(crate) fn emit_net_tx_nmsh_with_spec(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    spec: &NetTxNmshSpec,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        CmpMemImm8 {
            is_64: true,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_TX_NOTIFY),
            },
            imm8: 0,
        },
    ])?;
    let jnz_tx = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;

    a.patch_rel8_here(jnz_tx)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: R13,
            src: Rdi,
        },
        MovRR {
            width: U64,
            dst: R12,
            src: Rdx,
        },
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rsi,
        },
        TestRR {
            width: U32,
            lhs: Rcx,
            rhs: Rcx,
        },
    ])?;
    let jnz_ip = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(LoadMem {
        width: U64,
        dst: Rcx,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_PEER_IP),
        },
    })?;
    a.patch_rel8_here(jnz_ip)?;

    // Fill NET_IO[0..32] via stosq (src_ip, dst_ip, 4242, 4242)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: spec.net_io_vaddr as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_OUR_IP),
            },
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: Rcx,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rax,
            imm32: u32::from(NOS4_MESH_UDP_PORT),
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
    ])?;

    // Plain mode writes NET_IO[32..48] now (leaving eax=0 for virtio_net_hdr zeroing);
    // SignedAuth defers NET_IO[32..48] until after optional signing adds 32 B to r12.
    match spec.auth_mode {
        NetTxNmshAuthMode::Plain => {
            a.insts(&[
                Lea {
                    is_64: true,
                    dst: Rax,
                    mem: BridgeMem::BaseDisp {
                        base: R12,
                        disp: Disp8(24),
                    },
                },
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U64,
                },
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rax,
                    src: Rax,
                },
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U64,
                },
                MovImm32Z {
                    dst: Rdi,
                    imm32: spec.net_pkt_buf_vaddr as u32,
                },
            ])?;
        }
        NetTxNmshAuthMode::SignedAuth { .. } => {
            a.insts(&[
                MovImm32Z {
                    dst: Rdi,
                    imm32: spec.net_pkt_buf_vaddr as u32,
                },
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rax,
                    src: Rax,
                },
            ])?;
        }
    }

    // Zero 12 B virtio_net_hdr_v1 + write dst/src MACs at rdi = NET_PKT_BUF
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(-12),
            },
            src: Rax,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(-4),
            },
            src: Rax,
        },
        TestRR {
            width: U64,
            lhs: R8,
            rhs: R8,
        },
    ])?;
    let jnz_uc = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        PushImm8(-1),
        PopReg(Rax),
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U16,
        },
    ])?;
    let jmp_sm = a.emit_jmp_rel8_placeholder()?;
    a.patch_rel8_here(jnz_uc)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: R8,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U32,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U16,
        },
    ])?;
    a.patch_rel8_here(jmp_sm)?;
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_MAC),
            },
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U32,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U16,
        },
    ])?;

    // Jump rdi to NMSH payload at PKT+42 (rdi += 30) and fill 24 B NMSH v1 header via stos*
    a.insts(&[
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 30,
        },
        MovImm32Z {
            dst: Rax,
            imm32: NOS4_NMSH_MAGIC,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        MovImm8 { dst: Rax, imm8: 1 },
        StringInst {
            rep: false,
            op: Stos,
            width: U8,
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: R13,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U8,
        },
        PushImm8(31),
        PopReg(Rax),
    ])?;

    match spec.auth_mode {
        NetTxNmshAuthMode::Plain => {
            a.insts(&[
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U16,
                },
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rax,
                    src: Rax,
                },
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U32,
                },
                TestRR {
                    width: U64,
                    lhs: R9,
                    rhs: R9,
                },
            ])?;
            let jnz_sq = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.insts(&[
                IncMem64 {
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_NET_SEQ),
                    },
                },
                LoadMem {
                    width: U64,
                    dst: R9,
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_NET_SEQ),
                    },
                },
            ])?;
            a.patch_rel8_here(jnz_sq)?;
        }
        NetTxNmshAuthMode::SignedAuth { .. } => {
            a.inst(CmpMem8Imm8 {
                mem: BridgeMem::BaseDisp {
                    base: Rbp,
                    disp: Disp8(ST_TX_AUTH_MODE),
                },
                imm8: 0,
            })?;
            let jz_defcap = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.inst(LoadMemZx32 {
                width: ZxSrcWidth::U8,
                dst: Rax,
                mem: BridgeMem::BaseDisp {
                    base: Rbp,
                    disp: Disp8(ST_TX_CAP_MASK),
                },
            })?;
            a.patch_rel8_here(jz_defcap)?;
            a.insts(&[
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U16,
                },
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rax,
                    src: Rax,
                },
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U16,
                },
                LoadMemZx32 {
                    width: ZxSrcWidth::U8,
                    dst: Rax,
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_TX_SCHEME_ID),
                    },
                },
                StringInst {
                    rep: false,
                    op: Stos,
                    width: U16,
                },
            ])?;

            // Sequence number: check r9, then u32 ST_TX_SEQ_OVERRIDE, else auto-inc ST_NET_SEQ
            a.inst(TestRR {
                width: U64,
                lhs: R9,
                rhs: R9,
            })?;
            let jnz_sq = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.insts(&[
                LoadMem {
                    width: U32,
                    dst: R9,
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_TX_SEQ_OVERRIDE),
                    },
                },
                AluMemImm8 {
                    is_64: false,
                    op: Band,
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_TX_SEQ_OVERRIDE),
                    },
                    imm8: 0,
                },
                TestRR {
                    width: U64,
                    lhs: R9,
                    rhs: R9,
                },
            ])?;
            let jnz_sq2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.insts(&[
                IncMem64 {
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_NET_SEQ),
                    },
                },
                LoadMem {
                    width: U64,
                    dst: R9,
                    mem: BridgeMem::BaseDisp {
                        base: Rbp,
                        disp: Disp8(ST_NET_SEQ),
                    },
                },
            ])?;
            a.patch_rel8_here(jnz_sq)?;
            a.patch_rel8_here(jnz_sq2)?;
        }
    }

    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: R9,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: R12,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_MAC + 5),
            },
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovRR {
            width: U64,
            dst: Rcx,
            src: R12,
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;

    if let NetTxNmshAuthMode::SignedAuth {
        auth_pkt_vaddr,
        auth_ctx_vaddr,
        blake3_auth_vaddr,
    } = spec.auth_mode
    {
        // Optional Lean-proved `os_blake3_auth_exec` (`op=1 SIGN_NMSH_CAP`)
        a.insts(&[
            LoadMemZx32 {
                width: ZxSrcWidth::U8,
                dst: Rbx,
                mem: BridgeMem::BaseDisp {
                    base: Rbp,
                    disp: Disp8(ST_TX_AUTH_MODE),
                },
            },
            StoreMemImm8 {
                mem: BridgeMem::BaseDisp {
                    base: Rbp,
                    disp: Disp8(ST_TX_AUTH_MODE),
                },
                imm8: 0,
            },
            TestRR {
                width: U32,
                lhs: Rbx,
                rhs: Rbx,
            },
        ])?;
        let jz_nosign = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

        // Copy `24 + r12` bytes from NET_PKT_BUF + 42 -> auth_pkt_vaddr
        a.insts(&[
            MovImm32Z {
                dst: Rsi,
                imm32: (spec.net_pkt_buf_vaddr + 42) as u32,
            },
            MovImm32Z {
                dst: Rdi,
                imm32: auth_pkt_vaddr as u32,
            },
            Lea {
                is_64: true,
                dst: Rcx,
                mem: BridgeMem::BaseDisp {
                    base: R12,
                    disp: Disp8(24),
                },
            },
            StringInst {
                rep: true,
                op: Movs,
                width: U8,
            },
        ])?;

        // Call `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=1, arg=r12)`
        a.insts(&[
            MovImm32Z {
                dst: Rdi,
                imm32: auth_ctx_vaddr as u32,
            },
            MovImm32Z {
                dst: Rsi,
                imm32: auth_pkt_vaddr as u32,
            },
            PushImm8(1),
            PopReg(Rdx),
            MovRR {
                width: U64,
                dst: Rcx,
                src: R12,
            },
        ])?;
        a.emit_call_abs_vaddr(blake3_auth_vaddr)?;

        // If auth_mode == 2 (`auth-forged`), flip 1 bit in MAC byte 0 at AUTH_PKT[24 + r12]
        a.insts(&[
            MovImm32Z {
                dst: Rsi,
                imm32: (auth_pkt_vaddr + 24) as u32,
            },
            AluRR {
                width: W64,
                op: Add,
                dst: Rsi,
                src: R12,
            },
            CmpRI8 {
                width: W32,
                lhs: Rbx,
                imm8: 2,
            },
        ])?;
        let jne_noforge = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
        a.inst(AluMem8Imm8 {
            op: Bxor,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm8: 1,
        })?;
        a.patch_rel8_here(jne_noforge)?;

        // Copy 32 B MAC from AUTH_PKT + 24 + r12 -> NET_PKT_BUF + 66 + r12; add r12, 32
        a.insts(&[
            MovImm32Z {
                dst: Rdi,
                imm32: (spec.net_pkt_buf_vaddr + 66) as u32,
            },
            AluRR {
                width: W64,
                op: Add,
                dst: Rdi,
                src: R12,
            },
            PushImm8(4),
            PopReg(Rcx),
            StringInst {
                rep: true,
                op: Movs,
                width: U64,
            },
            AluRI8 {
                width: W64,
                op: Add,
                dst: R12,
                imm8: 32,
            },
        ])?;

        a.patch_rel8_here(jz_nosign)?;

        // Finish NET_IO[32..48]: udp_payload_len = r12 + 24, zero = 0
        a.insts(&[
            MovImm32Z {
                dst: Rdi,
                imm32: (spec.net_io_vaddr + 32) as u32,
            },
            Lea {
                is_64: true,
                dst: Rax,
                mem: BridgeMem::BaseDisp {
                    base: R12,
                    disp: Disp8(24),
                },
            },
            StringInst {
                rep: false,
                op: Stos,
                width: U64,
            },
            AluRR {
                width: W32,
                op: Bxor,
                dst: Rax,
                src: Rax,
            },
            StringInst {
                rep: false,
                op: Stos,
                width: U64,
            },
        ])?;
    }

    // Call Lean-proved os_net_frame_exec(BUILD_UDP_ETH_IP_HDR, cksum=0)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: spec.net_pkt_buf_vaddr as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: spec.net_io_vaddr as u32,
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
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Exact RFC 1071 IPv4 header checksum over pkt[14..34] -> patch [rsi-10] (pkt[24..26])
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (spec.net_pkt_buf_vaddr + 14) as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        PushImm8(10),
        PopReg(Rcx),
    ])?;
    let ck_lp = a.pos();
    a.insts(&[
        StringInst {
            rep: false,
            op: Lods,
            width: U16,
        },
        XchgHighLow8(Ah),
        AluRR {
            width: W32,
            op: Add,
            dst: Rdx,
            src: Rax,
        },
    ])?;
    a.emit_loop_rel8_to(ck_lp)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: Rdx,
        },
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 0x10,
        },
        AluRR {
            width: W16,
            op: Add,
            dst: Rdx,
            src: Rax,
        },
        Adc16RI8 { dst: Rdx, imm8: 0 },
        Not16(Rdx),
        XchgHighLow8(Dh),
        StoreMem {
            width: U16,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(-10),
            },
            src: Rdx,
        },
    ])?;

    // Submit synchronous VirtIO-net TX desc 0 via shared vring_kick (zero-copy from NET_TX_BUF)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: spec.net_tx_desc_vaddr as u32,
        },
        MovImm32Z {
            dst: Rax,
            imm32: spec.net_tx_buf_vaddr as u32,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        Lea {
            is_64: false,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: R12,
                disp: Disp8(78),
            },
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: spec.net_tx_avail_vaddr as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        LoadMem {
            width: U64,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_TX_NOTIFY),
            },
        },
        MovImm8 { dst: Rax, imm8: 1 },
    ])?;
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.insts(&[
        AluRI32 {
            is_64: false,
            op: Add,
            dst: Rsi,
            imm32: 0x1000,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        DecReg {
            is_64: false,
            reg: Rcx,
        },
    ])?;
    let tx_w = a.pos();
    a.inst(CmpMemReg {
        width: W16,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(2),
        },
        rhs: Rax,
    })?;
    let je_tx = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(Pause)?;
    a.emit_loop_rel8_to(tx_w)?;
    a.patch_rel8_here(je_tx)?;

    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Helper: emit zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`.
/// Builds Eth+IPv4+UDP 4242 header directly at `NOS4_NET_PKT_BUF_VADDR` (`NET_TX_BUF + 12`) via
/// Lean-proved `os_net_frame_exec` (`BUILD_UDP_ETH_IP_HDR`), patches RFC 1071 IPv4 checksum, and
/// transmits synchronously on VirtIO-net TX queue 1. Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
pub(super) fn emit_nos4_net_tx_nmsh(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
) -> Result<usize, CallError> {
    emit_net_tx_nmsh_with_spec(
        a,
        fn_vring_kick,
        &NetTxNmshSpec {
            net_io_vaddr: NOS4_NET_IO_VADDR,
            net_pkt_buf_vaddr: NOS4_NET_PKT_BUF_VADDR,
            net_tx_desc_vaddr: NOS4_NET_TX_DESC_VADDR,
            net_tx_buf_vaddr: NOS4_NET_TX_BUF_VADDR,
            net_tx_avail_vaddr: NOS4_NET_TX_AVAIL_VADDR,
            auth_mode: NetTxNmshAuthMode::Plain,
        },
    )
}

/// Helper: emit zero-copy `net_poll_rx()` — consumes 1 VirtIO-net RX frame directly from
/// `RX_BUFS[desc] + 12`, classifies via Lean-proved `os_net_frame_exec` (`CLASSIFY_RX`),
/// dispatches UDP 4242 `NMSH v1` requests into `os_pure_kernel_step` (PING/KV_GET/KV_SET/MIGRATE)
/// and replies (or latches replies `opcode & 0x80`), then recycles descriptor via `vring_kick`.
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
pub(super) fn emit_nos4_net_poll_rx(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    fn_net_tx_nmsh: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    a.inst(CmpMemImm8 {
        is_64: true,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_RX_NOTIFY),
        },
        imm8: 0,
    })?;
    let jz_r0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_NET_RX_USED_VADDR as u32,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(2),
            },
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_RX_LAST_USED),
            },
        },
        CmpRR {
            width: W16,
            lhs: Rax,
            rhs: Rdx,
        },
    ])?;
    let je_r1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    a.insts(&[
        Lfence,
        IncMem64 {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_RX_LAST_USED),
            },
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rdx,
            imm8: 15,
        },
        LoadMem {
            width: U32,
            dst: R12,
            mem: BridgeMem::Sib {
                base: Rsi,
                idx: Rdx,
                scale: Scale8,
                disp: Disp8(4),
            },
        },
        LoadMem {
            width: U32,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: Rsi,
                idx: Rdx,
                scale: Scale8,
                disp: Disp8(8),
            },
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: (NOS4_VIRTIO_QSZ) as i8,
        },
    ])?;
    let jb_valid_desc = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;

    a.patch_rel8_here(jz_r0)?;
    a.patch_rel8_here(je_r1)?;
    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;

    // Zero-copy RX pointer: rbx = RX_BUFS + (r12d << 11) + 12; rcx = used_len - 12
    a.patch_rel8_here(jb_valid_desc)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rbx,
            src: R12,
        },
        ShiftImm8 {
            is_64: false,
            op: Shl,
            dst: Rbx,
            shamt: 0x0b,
        },
        AluRI32 {
            is_64: false,
            op: Add,
            dst: Rbx,
            imm32: ((NOS4_NET_RX_BUFS_VADDR + 12) as u32) as i32,
        },
        AluRI8 {
            width: W32,
            op: Sub,
            dst: Rcx,
            imm8: 12,
        },
    ])?;
    let jb_rec0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rcx,
        imm32: 0x5f0,
    })?;
    let ja_rec1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;

    // Lean-proved os_net_frame_exec(CLASSIFY_RX, pkt=rbx, io=NET_IO, len=rcx)
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_NET_IO_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Validate UDP (al==4), dst_port==4242, udp_len>=24, NMSH v1, 24+plen<=udp_len, plen<=255
    a.inst(CmpAlImm8(4))?;
    let jne_rec2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_NET_IO_VADDR as u32,
        },
        CmpMem16Imm16 {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
            imm16: NOS4_MESH_UDP_PORT,
        },
    ])?;
    let jne_rec3 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMemImm8 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(48),
        },
        imm8: 24,
    })?;
    let jb_rec4 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(42),
        },
        imm32: (NOS4_NMSH_MAGIC) as i32,
    })?;
    let jne_rec5 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(46),
        },
        imm8: 1,
    })?;
    let jne_rec6 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;

    a.insts(&[
        LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: R13,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(47),
            },
        },
        LoadMem {
            width: U32,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(58),
            },
        },
        Lea {
            is_64: false,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rcx,
                disp: Disp8(24),
            },
        },
        CmpRegMem {
            is_64: false,
            lhs: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(48),
            },
        },
    ])?;
    let ja_rec7 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rcx,
        imm32: 0xff,
    })?;
    let ja_rec8 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    let jmp_valid = a.emit_jmp_rel8_placeholder()?;

    // Mid-function recycle + return pad (keeps ALL rel8 jumps within +-127 B!)
    let recycle_pad = a.pos();
    a.patch_all_rel8_here(&[
        jb_rec0, ja_rec1, jne_rec2, jne_rec3, jb_rec4, jne_rec5, jne_rec6, ja_rec7, ja_rec8,
    ])?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_NET_RX_AVAIL_VADDR as u32,
        },
        MovRR {
            width: U32,
            dst: Rdx,
            src: R12,
        },
        LoadMem {
            width: U64,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_RX_NOTIFY),
            },
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
    ])?;
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.insts(&[PopReg(R13), PopReg(R12), PopReg(Rbx), Ret])?;

    // ---- Valid NMSH v1 packet: reply vs request ----
    a.patch_rel8_here(jmp_valid)?;
    a.inst(TestR8Imm8 {
        lhs: R13,
        imm8: 0x80,
    })?;
    let jz_req = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // REPLY: latch into ST_NET_REPLY_* and jump back to recycle_pad
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_OP),
            },
            src: R13,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_LEN),
            },
            src: Rcx,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(66),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp32(ST_NET_REPLY_BUF_OFF),
            },
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
        IncMem8 {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_READY),
            },
        },
    ])?;
    a.emit_jmp_rel8_to(recycle_pad)?;

    // REQUEST: PING(1), KV_GET(2), KV_SET(3), MIGRATE(7)
    a.patch_rel8_here(jz_req)?;
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: NOS4_NET_KERNEL_IO_VADDR as u32,
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: R13,
        },
        CmpAlImm8(1),
    ])?;
    let jne_kv = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(8),
            },
            imm32: 0x474e4f50,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(8),
            },
        },
        PushImm8(4),
        PopReg(Rdx),
    ])?;
    let jmp_tx_rep = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jne_kv)?;
    a.insts(&[AluAlImm8 { op: Sub, imm8: 2 }, CmpAlImm8(1)])?;
    let jbe_kv = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ule))?;
    a.inst(CmpAlImm8(5))?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), recycle_pad)?;
    a.insts(&[
        MovImm64 {
            dst: Rax,
            imm64: 0x0000006e77617073,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            imm32: 5,
        },
    ])?;
    let jmp_kern = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jbe_kv)?;
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rcx,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(66),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Disp8(8),
            },
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;

    a.patch_rel8_here(jmp_kern)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rdx,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS4_OS_WORLD_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_NET_KERNEL_IO_VADDR as u32,
        },
        StringInst {
            rep: false,
            op: Lods,
            width: U64,
        },
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rax,
        },
        AluRI8 {
            width: W32,
            op: Sub,
            dst: Rdx,
            imm8: 7,
        },
    ])?;
    let jae_ns = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Uge))?;
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: Rdx,
        src: Rdx,
    })?;
    a.patch_rel8_here(jae_ns)?;

    // Reply directly using rx_src_ip=[NET_IO+8], rx_src_mac=rbx+6, rx_seq=[rbx+54]!
    a.patch_rel8_here(jmp_tx_rep)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: R13,
        },
        AluAlImm8 {
            op: Bor,
            imm8: 0x80,
        },
        MovRR {
            width: U32,
            dst: Rdi,
            src: Rax,
        },
        MovImm32Z {
            dst: Rax,
            imm32: NOS4_NET_IO_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp8(8),
            },
        },
        Lea {
            is_64: true,
            dst: R8,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(6),
            },
        },
        LoadMem {
            width: U32,
            dst: R9,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(54),
            },
        },
    ])?;
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;
    a.emit_jmp_rel32_to(recycle_pad)?;
    Ok(fn_off)
}

/// Helper: emit compact `net_rpc_and_format(rdi=op, rsi=pay, rdx=len, rcx=prefix_mesh_ok)`.
/// Uses inline 36-byte ASCII template (`MESH_OK MESH_NET_RX op=0x80 \nnoble> `).
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
pub(super) fn emit_nos4_net_rpc_and_format(
    a: &mut TrampolineAsm,
    fn_net_tx_nmsh: usize,
    fn_net_poll_rx: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        MovRR {
            width: U32,
            dst: Rbx,
            src: Rcx,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        StoreMem {
            width: U8,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_READY),
            },
            src: Rcx,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R8,
            src: R8,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: R9,
            src: R9,
        },
    ])?;
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;

    a.inst(MovImm32Z {
        dst: R12,
        imm32: 0x01312d00,
    })?;
    let wait_rep = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_REPLY_READY),
        },
        imm8: 0,
    })?;
    let jnz_got = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        Pause,
        DecReg {
            is_64: false,
            reg: R12,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), wait_rep)?;

    a.patch_rel8_here(jnz_got)?;
    // Inline 36-byte template via `call after_str; .ascii "..."; pop rsi`
    let call_str = a.pos();
    a.inst(CallRel32 { rel32: 0x24 })?;
    a.emit_rodata(b"MESH_OK MESH_NET_RX op=0x80 \nnoble> ");
    debug_assert_eq!(a.pos() - call_str, 5 + 36);
    a.insts(&[
        PopReg(Rsi),
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS4_IO_BUF_VADDR + 8) as u32,
        },
        PushImm8(28),
        PopReg(Rcx),
        TestRR {
            width: U32,
            lhs: Rbx,
            rhs: Rbx,
        },
    ])?;
    let jnz_pref = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rsi,
            imm8: 8,
        },
        AluR8Imm8 {
            op: Sub,
            dst: Rcx,
            imm8: 8,
        },
    ])?;
    a.patch_rel8_here(jnz_pref)?;
    a.insts(&[
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
        MovRR {
            width: U64,
            dst: R12,
            src: Rsi,
        },
    ])?;

    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_REPLY_READY),
        },
        imm8: 0,
    })?;
    let jnz_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(-12),
            },
            imm32: 0x5252455f,
        },
        AluRI8 {
            width: W64,
            op: Sub,
            dst: Rdi,
            imm8: 8,
        },
    ])?;
    let jmp_tail = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jnz_ok)?;
    a.insts(&[
        LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_OP),
            },
        },
        AluAlImm8 {
            op: Band,
            imm8: 0x0f,
        },
        AluAlImm8 {
            op: Add,
            imm8: 0x30,
        },
        StoreMem {
            width: U8,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(-2),
            },
            src: Rax,
        },
        LoadMem {
            width: U32,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_REPLY_LEN),
            },
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp32(ST_NET_REPLY_BUF_OFF),
            },
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;

    a.patch_rel8_here(jmp_tail)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: R12,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS4_IO_BUF_VADDR as u32,
        },
        Lea {
            is_64: true,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
        },
        AluRR {
            width: W64,
            op: Sub,
            dst: Rdi,
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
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

/// Configuration for assembling a shared NOS-4 / NOS-7 / NOS-10 pure-Rust PVH trampoline.
#[derive(Clone, Copy)]
pub(crate) struct NosTrampolineSpec {
    pub(crate) label: &'static str,
    pub(crate) capacity: usize,
    pub(crate) max_bytes: usize,
    pub(crate) pml4_vaddr: u32,
    pub(crate) gdtr_vaddr: u32,
    pub(crate) stack_top_vaddr: u32,
    pub(crate) idtr_vaddr: u32,
    pub(crate) os_world_vaddr: u32,
    pub(crate) bss_zero_qwords: u32,
    pub(crate) st_vaddr: Option<u32>,
    pub(crate) io_buf_vaddr: u32,
    pub(crate) emit_vring_kick: bool,
    pub(crate) reload_io_buf_before_shell: bool,
}

/// Core hardware-bridge subroutine offsets emitted by [`assemble_nos_trampoline_with_spec`].
#[derive(Clone, Copy)]
pub(crate) struct NosCoreSubroutines {
    pub(crate) fn_com1_putc: usize,
    pub(crate) fn_drain_tx: usize,
    pub(crate) fn_vring_kick: Option<usize>,
    pub(crate) fn_poweroff: usize,
}

/// Variant-specific hooks returned by the subroutine emitter for `_boot_main` and the shell loop.
#[derive(Clone, Copy)]
pub(crate) struct NosTrampolineHooks<T> {
    pub(crate) fn_boot_verify: Option<usize>,
    pub(crate) fn_virtio_init: Option<usize>,
    pub(crate) fn_blk_xfer_4k: Option<usize>,
    pub(crate) fn_net_poll_rx: Option<usize>,
    pub(crate) extra: T,
}

/// Shared pure-Rust PVH trampoline assembler for NOS-4, NOS-7, and NOS-10:
/// 1. 32-bit PVH entry -> 64-bit long mode + IDT load + BSS zero + COM1 init
/// 2. Core hardware-bridge subroutines + variant-specific subroutines
/// 3. `_boot_main` (optional boot verify / VirtIO init -> `os_pure_kernel_step` BOOT_INIT -> CAFS restore -> TX drain)
/// 4. Interactive COM1 RX loop + variant command dispatch + `os_pure_kernel_step` shell dispatch + optional CAFS persist
pub(crate) fn assemble_nos_trampoline_with_spec<T, FSubs, FDispatch>(
    spec: &NosTrampolineSpec,
    emit_extra_subroutines: FSubs,
    emit_command_dispatch: FDispatch,
) -> Result<(Vec<u8>, usize), CallError>
where
    FSubs:
        FnOnce(&mut TrampolineAsm, &NosCoreSubroutines) -> Result<NosTrampolineHooks<T>, CallError>,
    FDispatch: FnOnce(&mut TrampolineAsm, &NosCoreSubroutines, &T, usize) -> Result<(), CallError>,
{
    let mut a = TrampolineAsm::with_capacity(spec.capacity);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit_pvh_pm32_entry(spec.pml4_vaddr, spec.gdtr_vaddr)?;

    // 2. 64-bit Long Mode Entry (set RSP FIRST before any push!) + 64-bit IDT Load + BSS Zero + COM1 Init
    a.insts(&[
        MovImm32Z {
            dst: Rsp,
            imm32: spec.stack_top_vaddr,
        },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z {
            dst: Rax,
            imm32: spec.idtr_vaddr,
        },
        LidtMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: spec.os_world_vaddr,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: spec.bss_zero_qwords,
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
    if let Some(st_vaddr) = spec.st_vaddr {
        a.inst(MovImm32Z {
            dst: Rbp,
            imm32: st_vaddr,
        })?;
    }

    a.emit_com1_uart_init()?;

    let jmp_boot_main = a.emit_jmp_rel32_placeholder()?;

    // 3. Core + Variant Hardware Bridge Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_drain_tx_vaddr(&mut a, fn_com1_putc, spec.io_buf_vaddr)?;
    let fn_vring_kick = if spec.emit_vring_kick {
        Some(emit_nos4_vring_kick(&mut a)?)
    } else {
        None
    };
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let core = NosCoreSubroutines {
        fn_com1_putc,
        fn_drain_tx,
        fn_vring_kick,
        fn_poweroff,
    };
    let hooks = emit_extra_subroutines(&mut a, &core)?;

    // 4. `_boot_main`: Optional Boot Verify / VirtIO Discovery -> BOOT_INIT -> Optional CAFS Restore -> Drain TX
    a.patch_call_rel32_here(jmp_boot_main)?;
    if let Some(fn_boot_verify) = hooks.fn_boot_verify {
        a.emit_call_rel32_to(fn_boot_verify)?;
    }
    if let Some(fn_virtio_init) = hooks.fn_virtio_init {
        a.emit_call_rel32_to(fn_virtio_init)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: spec.os_world_vaddr,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: spec.io_buf_vaddr,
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
    if let Some(fn_blk_xfer_4k) = hooks.fn_blk_xfer_4k {
        a.inst(AluRR {
            width: W32,
            op: Bxor,
            dst: Rdi,
            src: Rdi,
        })?;
        a.emit_call_rel32_to(fn_blk_xfer_4k)?;
    }
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Serial Loop (+ optional VirtIO-Net RX Poll)
    let main_loop = a.pos();
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: Rbx,
        src: Rbx,
    })?;
    if hooks.fn_net_poll_rx.is_none() {
        a.inst(MovImm32Z {
            dst: Rsi,
            imm32: spec.io_buf_vaddr,
        })?;
    }

    let rx_wait = a.pos();
    if let Some(fn_net_poll_rx) = hooks.fn_net_poll_rx {
        a.emit_call_rel32_to(fn_net_poll_rx)?;
        a.inst(MovImm32Z {
            dst: Rsi,
            imm32: spec.io_buf_vaddr,
        })?;
    }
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
    a.inst(StoreMem {
        width: U64,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        src: Rbx,
    })?;

    // 6. Variant Command Dispatchers
    emit_command_dispatch(&mut a, &core, &hooks.extra, main_loop)?;

    // 7. Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    if spec.reload_io_buf_before_shell {
        a.inst(MovImm32Z {
            dst: Rsi,
            imm32: spec.io_buf_vaddr,
        })?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: spec.os_world_vaddr,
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

    // Persist CAFS 4 KiB snapshot to VirtIO-blk on "WRITE_OK" ("WR") or "MKFS_OK" ("MK")
    if let Some(fn_blk_xfer_4k) = hooks.fn_blk_xfer_4k {
        a.insts(&[
            MovImm32Z {
                dst: Rsi,
                imm32: spec.io_buf_vaddr,
            },
            LoadMem {
                width: U16,
                dst: Rax,
                mem: BridgeMem::BaseDisp {
                    base: Rsi,
                    disp: Disp8(8),
                },
            },
            CmpAxImm16(0x5257),
        ])?;
        let je_fl = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
        a.inst(CmpAxImm16(0x4b4d))?;
        let jne_no_fl = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
        a.patch_rel8_here(je_fl)?;
        a.insts(&[PushImm8(1), PopReg(Rdi)])?;
        a.emit_call_rel32_to(fn_blk_xfer_4k)?;
        a.patch_rel8_here(jne_no_fl)?;
    }

    a.emit_call_rel32_to(fn_drain_tx)?;
    a.inst(TestRR {
        width: U32,
        lhs: Rbx,
        rhs: Rbx,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Eq), main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > spec.max_bytes || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "{} trampoline size {} exceeds budget {}",
                spec.label,
                a.code.len(),
                spec.max_bytes
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

/// Assemble the complete NOS-4 zero-C11, zero-Clang, zero-`ld.lld` pure-Rust x86-64 hardware
/// bridge trampoline (`< 2,500 B`):
/// - 32-bit PVH entry -> 64-bit Long Mode + 4 KiB W^X + 64-bit IDT (32 vectors `0..31`)
/// - VirtIO 1.0 PCI MMIO discovery (`0x1AF4`: blk `0x1042/1001`, net `0x1041/1000`) + dynamic 2 MiB MMIO mapper
/// - VirtIO-blk persistent CAFS (`os_world[4096..8192)`) via Lean-proved `os_virtio_blk_ring_exec`
/// - VirtIO-net UDP `4242` `NMSH v1` 2-node live mesh via Lean-proved `os_net_frame_exec` + `os_pure_kernel_step`
/// - COM1 serial loop + clean ACPI S5 poweroff
///
/// Returns `(trampoline_bytes, idt_stubs_offset_in_rx)`.
pub fn assemble_nos4_trampoline() -> Result<(Vec<u8>, usize), CallError> {
    const SPEC: NosTrampolineSpec = NosTrampolineSpec {
        label: "NOS-4",
        capacity: 2_450,
        max_bytes: MAX_NOS4_TRAMPOLINE_BYTES,
        pml4_vaddr: NOS4_PML4_VADDR as u32,
        gdtr_vaddr: NOS4_GDTR_VADDR as u32,
        stack_top_vaddr: NOS4_STACK_TOP_VADDR as u32,
        idtr_vaddr: NOS4_IDTR_VADDR as u32,
        os_world_vaddr: NOS4_OS_WORLD_VADDR as u32,
        bss_zero_qwords: ((NOS4_STACK_GUARD_VADDR - NOS4_OS_WORLD_VADDR) / 8) as u32,
        st_vaddr: Some(NOS4_ST_VADDR as u32),
        io_buf_vaddr: NOS4_IO_BUF_VADDR as u32,
        emit_vring_kick: true,
        reload_io_buf_before_shell: false,
    };

    assemble_nos_trampoline_with_spec(
        &SPEC,
        |a, core| {
            let fn_vring_kick = core.fn_vring_kick.ok_or_else(|| {
                CallError::new("E_PURE_OS_LAYOUT", "NOS-4 requires vring_kick subroutine")
            })?;
            let fn_map_mmio = emit_nos4_map_mmio_2m(a, &NOS4_HW_LAYOUT)?;
            let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(a)?;
            let fn_setup_q = emit_nos4_virtio_setup_queue(a, fn_map_mmio)?;
            let fn_virtio_init = emit_nos4_virtio_init_all(
                a,
                fn_pci_read32,
                fn_pci_write32,
                fn_map_mmio,
                fn_setup_q,
                &NOS4_HW_LAYOUT,
            )?;
            let fn_blk_xfer_4k = emit_nos4_blk_xfer_4k(a, fn_vring_kick, &NOS4_HW_LAYOUT)?;
            let fn_net_tx_nmsh = emit_nos4_net_tx_nmsh(a, fn_vring_kick)?;
            let fn_net_poll_rx = emit_nos4_net_poll_rx(a, fn_vring_kick, fn_net_tx_nmsh)?;
            let fn_net_rpc = emit_nos4_net_rpc_and_format(a, fn_net_tx_nmsh, fn_net_poll_rx)?;
            Ok(NosTrampolineHooks {
                fn_boot_verify: None,
                fn_virtio_init: Some(fn_virtio_init),
                fn_blk_xfer_4k: Some(fn_blk_xfer_4k),
                fn_net_poll_rx: Some(fn_net_poll_rx),
                extra: fn_net_rpc,
            })
        },
        |a, core, &fn_net_rpc, main_loop| {
            // Unified live network mesh dispatcher (`mesh <op>` / `mesh-tx <op>` when VirtIO-net is active)
            a.inst(CmpMemImm8 {
                is_64: true,
                mem: BridgeMem::BaseDisp {
                    base: Rbp,
                    disp: Disp8(ST_NET_TX_NOTIFY),
                },
                imm8: 0,
            })?;
            let jz_sh0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.inst(CmpRI8 {
                width: W32,
                lhs: Rbx,
                imm8: 9,
            })?;
            let jb_sh1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;
            a.inst(CmpMemImm32 {
                is_64: false,
                mem: BridgeMem::BaseDisp {
                    base: Rsi,
                    disp: Disp8(8),
                },
                imm32: 0x6873656d,
            })?;
            let jne_sh2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.insts(&[
                PushImm8(5),
                PopReg(Rdx),
                CmpMem8Imm8 {
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8(12),
                    },
                    imm8: 0x20,
                },
            ])?;
            let je_pfx = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.inst(CmpMem8Imm8 {
                mem: BridgeMem::BaseDisp {
                    base: Rsi,
                    disp: Disp8(12),
                },
                imm8: 0x2d,
            })?;
            let jne_sh4 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.inst(MovImm8 { dst: Rdx, imm8: 8 })?;

            a.patch_rel8_here(je_pfx)?;
            a.insts(&[
                LoadMem {
                    width: U16,
                    dst: Rax,
                    mem: BridgeMem::Sib {
                        base: Rsi,
                        idx: Rdx,
                        scale: Scale1,
                        disp: Disp8(8),
                    },
                },
                PushImm8(1),
                PopReg(Rdi),
                CmpAxImm16(0x6970),
            ])?;
            let je_rpc0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.insts(&[
                IncReg {
                    is_64: false,
                    reg: Rdi,
                },
                CmpAxImm16(0x6567),
            ])?;
            let je_rpc1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.insts(&[
                IncReg {
                    is_64: false,
                    reg: Rdi,
                },
                CmpAxImm16(0x6573),
            ])?;
            let je_rpc2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
            a.inst(CmpAxImm16(0x696d))?;
            let je_mig = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

            for p in [jz_sh0, jb_sh1, jne_sh2, jne_sh4] {
                a.patch_rel8_here(p)?;
            }
            let jmp_shell = a.emit_jmp_rel8_placeholder()?;

            // Live 2-node SIP migration: normalize to "mesh migrate", execute locally, then UDP 4242 MIGRATE (op=7)
            a.patch_rel8_here(je_mig)?;
            a.insts(&[
                LoadMem {
                    width: U64,
                    dst: Rax,
                    mem: BridgeMem::Sib {
                        base: Rsi,
                        idx: Rdx,
                        scale: Scale1,
                        disp: Disp8(8),
                    },
                },
                StoreMemImm8 {
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8(12),
                    },
                    imm8: 0x20,
                },
                StoreMem {
                    width: U64,
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8(13),
                    },
                    src: Rax,
                },
                MovImm32Z {
                    dst: Rdi,
                    imm32: NOS4_OS_WORLD_VADDR as u32,
                },
                PushImm8(1),
                PopReg(Rdx),
                PushImm8(12),
                PopReg(Rcx),
                StoreMem {
                    width: U64,
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Zero,
                    },
                    src: Rcx,
                },
            ])?;
            a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
            a.insts(&[
                MovImm32Z {
                    dst: Rsi,
                    imm32: NOS4_IO_BUF_VADDR as u32,
                },
                CmpMem8Imm8 {
                    mem: BridgeMem::BaseDisp {
                        base: Rsi,
                        disp: Disp8(8),
                    },
                    imm8: 0x4d,
                },
            ])?;
            let jne_mig_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
            a.insts(&[
                PushImm8(7),
                PopReg(Rdi),
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rdx,
                    src: Rdx,
                },
                PushImm8(1),
                PopReg(Rcx),
            ])?;
            let jmp_rpc_go = a.emit_jmp_rel8_placeholder()?;

            a.patch_rel8_here(je_rpc0)?;
            a.patch_rel8_here(je_rpc1)?;
            a.patch_rel8_here(je_rpc2)?;
            a.insts(&[
                Lea {
                    is_64: true,
                    dst: Rsi,
                    mem: BridgeMem::Sib {
                        base: Rsi,
                        idx: Rdx,
                        scale: Scale1,
                        disp: Disp8(8),
                    },
                },
                AluRR {
                    width: W32,
                    op: Sub,
                    dst: Rbx,
                    src: Rdx,
                },
                MovRR {
                    width: U32,
                    dst: Rdx,
                    src: Rbx,
                },
                AluRR {
                    width: W32,
                    op: Bxor,
                    dst: Rcx,
                    src: Rcx,
                },
            ])?;
            a.patch_rel8_here(jmp_rpc_go)?;
            a.emit_call_rel32_to(fn_net_rpc)?;
            a.patch_rel8_here(jne_mig_done)?;
            a.emit_call_rel32_to(core.fn_drain_tx)?;
            a.emit_jmp_rel32_to(main_loop)?;

            a.patch_rel8_here(jmp_shell)?;
            Ok(())
        },
    )
}
