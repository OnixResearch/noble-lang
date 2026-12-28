#![forbid(unsafe_code)]
//! NOS-7 and NOS-10 config page & x86-64 hardware-bridge trampolines.

use noble_ssa::nssa_call_ir::CallError;

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, DataSegReg::*, DispKind::*, Gpr::*, MemWidth::*,
    OsBridgeInst::*, PortIoWidth, ShiftOp::*, SibScale::*, StringOp::*, WordWidth::*, ZxSrcWidth,
};

use super::asm_bridge::*;
use super::elf_layout::write_u64_le;
use super::layout::*;

// ============================================================================
// 2C. NOS-7 Pure-Rust Config Page & x86-64 Hardware Bridge
//     (Boot RX Self-Hash + Crypto Mesh Auth + Noble Core Firewall + CoW W^X + 4-Core SMP)
// ============================================================================

/// Exact virtual addresses of NUL-terminated static strings inside `NOS7_CONFIG_VADDR` (Page 23).
#[derive(Clone, Copy)]
pub(super) struct Nos7StrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    auth_pong: u32,
    err_mac: u32,
    err_replay: u32,
    err_auth: u32,
    err_cap: u32,
    err_rate: u32,
    err_capsule: u32,
    deploy_ok: u32,
    smp_prefix: u32,
    smp_preempts: u32,
    smp_msgs: u32,
    smp_mig: u32,
    smp_neg: u32,
    smp_err: u32,
    prompt: u32,
    mesh_ok_pfx: u32,
    mesh_rx_pfx: u32,
    mesh_err: u32,
}

/// Build the 4 KiB static `RW+NX` NOS-7 config page (`NOS7_CONFIG_VADDR`) and return its exact
/// string virtual addresses so the trampoline assembler never hardcodes string offsets.
pub(super) fn build_nos7_config_page(
    verified_kernel: &[u8],
) -> Result<([u8; PAGE_SIZE], Nos7StrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash slice",
        ));
    }
    let mut page = [0u8; PAGE_SIZE];

    // 1. Baked 256-bit expected ARX digest of `os_pure_kernel_step[0..960)` at +0x000
    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }

    // 2. Shared 256-bit mesh secret key at +0x020
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 3. Deployable unseen PCC Code Capsule template (80 B) at +0x040 (TX-only data in PT_LOAD[1] NX!)
    //    [0..32) expected digest | [32..40) selector=1 | [40..48) input_arg=6 | [48..56) code_len=16
    //    [56..64) reserved=0 | [64..80) 16 B machine code (`imul rax,rdi,7; add rax,13; ret; int3*7`)
    let cap_digest = compute_arx_capsule_digest(&NOS7_UNSEEN_CAPSULE_CODE);
    for (i, w) in cap_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + i * 8, *w);
    }
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 32, 1);
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 40, 6);
    write_u64_le(
        &mut page,
        NOS7_CFG_CAPSULE_OFF + 48,
        NOS7_UNSEEN_CAPSULE_CODE.len() as u64,
    );
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 56, 0);
    page[NOS7_CFG_CAPSULE_OFF + 64..NOS7_CFG_CAPSULE_OFF + 80]
        .copy_from_slice(&NOS7_UNSEEN_CAPSULE_CODE);

    // 4. Default Noble Core `os_cap_policy_exec` rules (3 * 40 B = 120 B) at +0x090:
    //    [slot_idx, scheme_id, max_caps, max_hops, quota_limit]
    let policy_rules: [[u64; 5]; 3] = [
        [0, 1, 0x07, 4, 10], // scheme 1 (auth-ping / auth-set): caps <= 0x07, quota 10 (denies 0x1F -> -30)
        [1, 2, 0x07, 4, 2],  // scheme 2 (auth-quota): quota 2 (3rd call -> -36 RATE_LIMIT)
        [2, 8, 0x0f, 2, 4],  // scheme 8 (DEPLOY_CAPSULE): caps <= 0x0F, hops <= 2, quota 4
    ];
    for (r_idx, rule) in policy_rules.iter().enumerate() {
        let base = NOS7_CFG_POLICY_RULES_OFF + r_idx * 40;
        for (w_idx, w) in rule.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 5. Table-driven SMP verification script (8 * 72 B = 576 B) at +0x110:
    //    Each entry: [io0, io1, io2, io3, io4, io5, op, arg, expected_rc]
    let smp_ops: [[u64; 9]; 8] = [
        // 0: Reject capability escalation (actor 0 has caps=0x07, requests 0x0F -> -30 ERR_CAP_DENIED)
        [0, 1, 0x42, 111, 222, 0x0f, 3, 0, (-30i64) as u64],
        // 1: Cross-core linear send: actor 0 (core 0) -> actor 1 (core 1), caps=0x03 -> 0
        [0, 1, 0x10, 0xcafe, 0xbeef, 0x03, 3, 0, 0],
        // 2: Cross-core linear send: actor 2 (core 2) -> actor 3 (core 3), caps=0x01 -> 0
        [2, 3, 0x20, 42, 99, 0x01, 3, 0, 0],
        // 3: Cross-core linear recv on running actor 1 -> 0
        [0, 0, 0, 0, 0, 0, 4, 1, 0],
        // 4: Verify linear single-delivery (second recv on actor 1 -> -53 ERR_SMP_NO_MSG)
        [0, 0, 0, 0, 0, 0, 4, 1, (-53i64) as u64],
        // 5: Cross-core linear recv on running actor 3 -> 0
        [0, 0, 0, 0, 0, 0, 4, 3, 0],
        // 6: Reject migrating RUNNING actor 0 -> -54 ERR_SMP_ACTOR_RUNNING
        [0, 3, 0, 0, 0, 0, 5, 0, (-54i64) as u64],
        // 7: Migrate READY actor 4 from core 0 -> core 1 -> 0
        [4, 1, 0, 0, 0, 0, 5, 0, 0],
    ];
    for (idx, op) in smp_ops.iter().enumerate() {
        let base = NOS7_CFG_SMP_OPS_OFF + idx * 72;
        for (w_idx, w) in op.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 6. NUL-terminated static ASCII strings starting at +0x360
    let mut cursor = NOS7_CFG_STRINGS_OFF;
    let mut push_str = |s: &[u8]| -> Result<u32, CallError> {
        let off = cursor;
        let end = off + s.len() + 1;
        if end > PAGE_SIZE {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "NOS-7 config string table overflow",
            ));
        }
        page[off..off + s.len()].copy_from_slice(s);
        page[off + s.len()] = 0;
        cursor = end;
        Ok((NOS7_CONFIG_VADDR + off as u64) as u32)
    };

    let addrs = Nos7StrAddrs {
        boot_ok: push_str(b"BOOT_RX_OK\n")?,
        boot_tamper: push_str(b"BOOT_RX_TAMPER\n")?,
        auth_pong: push_str(b"AUTH_PONG")?,
        err_mac: push_str(b"ERR_MESH_BAD_MAC -33")?,
        err_replay: push_str(b"ERR_MESH_REPLAY -34")?,
        err_auth: push_str(b"ERR_MESH_AUTH")?,
        err_cap: push_str(b"ERR_CAP_DENIED -30")?,
        err_rate: push_str(b"ERR_RATE_LIMIT -36")?,
        err_capsule: push_str(b"ERR_CAPSULE_TAMPER -35")?,
        deploy_ok: push_str(b"DEPLOY_EXEC_OK val=")?,
        smp_prefix: push_str(b"SMP_OK cores=")?,
        smp_preempts: push_str(b" preempts=")?,
        smp_msgs: push_str(b" msgs=")?,
        smp_mig: push_str(b" mig=")?,
        smp_neg: push_str(b" neg_run=-54 neg_cap=-30")?,
        smp_err: push_str(b"SMP_ERR")?,
        prompt: push_str(b"\nnoble> ")?,
        mesh_ok_pfx: push_str(b"MESH_OK ")?,
        mesh_rx_pfx: push_str(b"MESH_NET_RX op=0x")?,
        mesh_err: push_str(b"MESH_NET_ERR")?,
    };

    Ok((page, addrs))
}

/// Emit NOS-7 compact string/number formatting helpers:
/// `(fn_print_cstr, fn_append_cstr, fn_append_u64_dec, fn_append_hex_byte)`.
pub(super) fn emit_nos7_str_helpers(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
) -> Result<(usize, usize, usize, usize), CallError> {
    // 1. print_cstr(rsi = NUL-terminated ptr)
    let fn_print_cstr = a.pos();
    a.insts(&[
        StringInst {
            rep: false,
            op: Lods,
            width: U8,
        },
        TestRR {
            width: U8,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    let jz_p = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel8_to(fn_print_cstr)?;
    a.patch_rel8_here(jz_p)?;
    a.inst(Ret)?;

    // 2. append_cstr(rsi = NUL-terminated ptr, rdi = dst) -> rdi = new_dst
    let fn_append_cstr = a.pos();
    a.insts(&[
        StringInst {
            rep: false,
            op: Lods,
            width: U8,
        },
        TestRR {
            width: U8,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    let jz_a = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(StringInst {
        rep: false,
        op: Stos,
        width: U8,
    })?;
    a.emit_jmp_rel8_to(fn_append_cstr)?;
    a.patch_rel8_here(jz_a)?;
    a.inst(Ret)?;

    // 3. append_u64_dec(rax = val, rdi = dst) -> rdi = new_dst (clobbers rax, rcx, rdx, r8)
    let fn_append_u64_dec = a.pos();
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        MovImm32Z {
            dst: R8,
            imm32: 0x0000000a,
        },
    ])?;
    let div_lp = a.pos();
    a.insts(&[
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        Div64(R8),
        AluR8Imm8 {
            op: Add,
            dst: Rdx,
            imm8: 0x30,
        },
        PushReg(Rdx),
        IncReg {
            is_64: false,
            reg: Rcx,
        },
        TestRR {
            width: U64,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), div_lp)?;
    let pop_lp = a.pos();
    a.insts(&[
        PopReg(Rax),
        StringInst {
            rep: false,
            op: Stos,
            width: U8,
        },
    ])?;
    a.emit_loop_rel8_to(pop_lp)?;
    a.inst(Ret)?;

    // 4. append_hex_byte(al = byte, rdi = dst) -> rdi = new_dst (clobbers rax, rdx)
    let fn_append_hex_byte = a.pos();
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rax,
        },
        Shift8Imm8 {
            op: Shr,
            dst: Rax,
            shamt: 4,
        },
    ])?;
    let call_nib = a.emit_call_rel32_placeholder()?;
    a.inst(MovRR {
        width: U32,
        dst: Rax,
        src: Rdx,
    })?;
    a.patch_call_rel32_here(call_nib)?;
    a.insts(&[
        AluAlImm8 {
            op: Band,
            imm8: 0x0f,
        },
        AluAlImm8 {
            op: Add,
            imm8: 0x30,
        },
        CmpAlImm8(0x39),
        JccRel8 {
            cc: BridgeCond::Cond(Ule),
            rel8: 2,
        },
        AluAlImm8 {
            op: Add,
            imm8: 0x27,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U8,
        },
        Ret,
    ])?;

    Ok((
        fn_print_cstr,
        fn_append_cstr,
        fn_append_u64_dec,
        fn_append_hex_byte,
    ))
}

/// Emit NOS-7 boot self-verification (`os_blake3_auth_exec` `op=3` over 960 B of `os_pure_kernel_step`)
/// plus fail-closed `BOOT_RX_TAMPER` poweroff and default `Noble Core` `os_cap_policy_exec` rule seeding.
///
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned before every `call`.
pub(super) fn emit_nos7_boot_verify_and_policy_init(
    a: &mut TrampolineAsm,
    fn_print_cstr: usize,
    fn_poweroff: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.inst(PushReg(Rbx))?;

    // Copy 32 B mesh key (NOS7_CONFIG + 0x20) -> NOS7_AUTH_CTX + 0x00
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_CTX_VADDR as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Copy 32 B expected boot RX digest (NOS7_CONFIG + 0x00) -> NOS7_AUTH_CTX + 0x60
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_BOOT_DIGEST_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_AUTH_CTX_VADDR + 96) as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Copy 960 B (120 qwords) of `os_pure_kernel_step` (0x0020_1000) -> NOS7_AUTH_PKT + 64
    // (NOS7_AUTH_PKT[0..64) is zero from BSS clear, so selector=0 => compares against ctx[96..128)!)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: KERNEL_TEXT_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_AUTH_PKT_VADDR + 64) as u32,
        },
        PushImm8((NOS7_BOOT_RX_HASH_LEN / 8) as i8),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3, arg=960)`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_AUTH_PKT_VADDR as u32,
        },
        PushImm8(3),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: NOS7_BOOT_RX_HASH_LEN as u32,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // Fail-closed tamper halt!
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.boot_tamper,
    })?;
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    // Print BOOT_RX_OK\n and seed 3 Noble Core `os_cap_policy_exec` rules via OP_ADD_RULE=1
    a.patch_rel8_here(jz_ok)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.boot_ok,
    })?;
    a.emit_call_rel32_to(fn_print_cstr)?;

    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_POLICY_RULES_OFF as u64) as u32,
    })?;
    let rule_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_POLICY_IO_VADDR as u32,
        },
        PushImm8(5),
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
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_POLICY_TABLE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_POLICY_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: ((NOS7_CONFIG_VADDR + (NOS7_CFG_POLICY_RULES_OFF + 120) as u64) as u32) as i32,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), rule_lp)?;

    a.insts(&[PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Emit NOS-7 `run_smp_command()` exercising Lean-proved `os_smp_sched_exec` across all 4 cores:
/// spawns 8 actors (2/core), runs 20 preemptive APIC ticks (8 preemptions across 4 cores),
/// verifies cap-escalation denial (-30), cross-core linear message send/recv + no double delivery (-53),
/// running-actor migration refusal (-54), and ready-actor migration (0).
/// Writes `"SMP_OK cores=4 preempts=8 msgs=2 mig=1 neg_run=-54 neg_cap=-30\nnoble> "` into `NOS7_IO_BUF_VADDR`.
/// Pushes 3 regs (`rbx, r12, r13`) -> 16-byte stack aligned before every `call`.
pub(super) fn emit_nos7_run_smp_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Zero 4096 B `NOS7_SMP_SCHED_STATE_VADDR` (512 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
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

    // sched[0] = 4 (num_cores = 4); core[0..4].current_actor_id = 0xFFFF (IDLE)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 4,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 64,
        },
        MovImm32Z {
            dst: Rax,
            imm32: 0x0000ffff,
        },
        PushImm8(4),
        PopReg(Rcx),
    ])?;
    let init_c = a.pos();
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 64,
        },
    ])?;
    a.emit_loop_rel8_to(init_c)?;

    // Spawn 8 actors (`r12 = 0..8`) across cores `0..3` (`home_core = r12 & 3`)
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: R12,
        src: R12,
    })?;
    let sp_lp = a.pos();
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_IO_VADDR as u32,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: R12,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 3,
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
        IncReg {
            is_64: false,
            reg: Rax,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        IncReg {
            is_64: false,
            reg: Rax,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x64,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm8 { dst: Rax, imm8: 7 },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_SMP_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_err0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        IncReg {
            is_64: false,
            reg: R12,
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: 8,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), sp_lp)?;

    // Run 5 rounds x 4 cores = 20 `APIC_TICK_PREEMPT` (`op=2`) ticks across cores 0..3
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: R12,
        src: R12,
    })?;
    let tk_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rcx,
            src: R12,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rcx,
            imm8: 3,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_SMP_IO_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_err1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        IncReg {
            is_64: false,
            reg: R12,
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: 20,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), tk_lp)?;

    // Execute 8-entry table-driven SMP checks from `NOS7_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF`
    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF as u64) as u32,
    })?;
    let op_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_IO_VADDR as u32,
        },
        PushImm8(6),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
        },
        LoadMem {
            width: U64,
            dst: R13,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(16),
            },
        },
        Lea {
            is_64: true,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_SMP_IO_VADDR as u32,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(CmpRR {
        width: W64,
        lhs: Rax,
        rhs: R13,
    })?;
    let jne_err2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: ((NOS7_CONFIG_VADDR + (NOS7_CFG_SMP_OPS_OFF + 8 * 72) as u64) as u32) as i32,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), op_lp)?;

    // Format `SMP_OK cores=<num_cores> preempts=<preempts> msgs=<msgs> mig=<mig> neg_run=-54 neg_cap=-30\nnoble> `
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: NOS7_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_IO_BUF_VADDR + 8) as u32,
        },
    ])?;

    for (str_vaddr, sched_off) in [
        (strs.smp_prefix, 0u8),
        (strs.smp_preempts, 16u8),
        (strs.smp_msgs, 24u8),
        (strs.smp_mig, 32u8),
    ] {
        a.inst(MovImm32Z {
            dst: Rsi,
            imm32: str_vaddr,
        })?;
        a.emit_call_rel32_to(fn_append_cstr)?;
        a.inst(LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8((sched_off) as i8),
            },
        })?;
        a.emit_call_rel32_to(fn_append_u64_dec)?;
    }
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.smp_neg,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jmp_rel8_placeholder()?;

    // Error path: `SMP_ERR\nnoble> `
    for p in [jnz_err0, jnz_err1, jne_err2] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.smp_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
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

/// Emit NOS-7 zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`.
/// Supports both unsigned replies/legacy frames (`ST_TX_AUTH_MODE == 0`) and Lean-proved
/// `os_blake3_auth_exec` (`op=1 SIGN_NMSH_CAP`) signed frames (`ST_TX_AUTH_MODE == 1`, or `== 2`
/// for 1-bit MAC forgery negative control). Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
pub(super) fn emit_nos7_net_tx_nmsh(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
) -> Result<usize, CallError> {
    emit_net_tx_nmsh_with_spec(
        a,
        fn_vring_kick,
        &NetTxNmshSpec {
            net_io_vaddr: NOS7_NET_IO_VADDR,
            net_pkt_buf_vaddr: NOS7_NET_PKT_BUF_VADDR,
            net_tx_desc_vaddr: NOS7_NET_TX_DESC_VADDR,
            net_tx_buf_vaddr: NOS7_NET_TX_BUF_VADDR,
            net_tx_avail_vaddr: NOS7_NET_TX_AVAIL_VADDR,
            auth_mode: NetTxNmshAuthMode::SignedAuth {
                auth_pkt_vaddr: NOS7_AUTH_PKT_VADDR,
                auth_ctx_vaddr: NOS7_AUTH_CTX_VADDR,
                blake3_auth_vaddr: NOS7_BLAKE3_AUTH_VADDR,
            },
        },
    )
}

/// Emit NOS-7 zero-copy `net_poll_rx()`:
/// - Classifies VirtIO-net RX frame via Lean-proved `os_net_frame_exec(CLASSIFY_RX)`
/// - Latches replies (`op & 0x80`) into `ST_NET_REPLY_*`
/// - Authenticates signed requests (`0x11 AUTH_PING`, `0x13 AUTH_KV_SET`, `0x08 DEPLOY_CAPSULE`)
///   via Lean-proved `os_blake3_auth_exec(op=2 VERIFY_NMSH_CAP)` (-33 forged MAC, -34 replay)
///   AND Lean-proved `Noble Core` `os_cap_policy_exec(op=2 EVAL_REQUEST)` (-30 cap denied, -36 rate limit)
/// - For `0x08 DEPLOY_CAPSULE`: verifies 256-bit capsule digest via `os_blake3_auth_exec(op=3)`
///   (-35 tamper fail-closed without ever marking page executable!), copies verified code into
///   `NOS7_CODE_STAGE_VADDR` (`RW+NX`), flips `PT[62]` strictly to `R+X` (`P=1, RW=0, NX=0`) + `invlpg`,
///   invokes deployed machine code (`call rax`), and replies `"DEPLOY_EXEC_OK val=<n>"`!
///
/// Pushes 5 regs (`rbx, r12, r13, r14, r15`) -> 16B aligned.
pub(super) fn emit_nos7_net_poll_rx(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    fn_net_tx_nmsh: usize,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        PushReg(R13),
        PushReg(R14),
        PushReg(R15),
    ])?;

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
            imm32: NOS7_NET_RX_USED_VADDR as u32,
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
    a.insts(&[
        PopReg(R15),
        PopReg(R14),
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;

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
            imm32: ((NOS7_NET_RX_BUFS_VADDR + 12) as u32) as i32,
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
            imm32: NOS7_NET_IO_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Validate UDP (al==4), dst_port==4242, udp_len>=24, NMSH v1, 24+plen<=udp_len, plen<=512
    a.inst(CmpAlImm8(4))?;
    let jne_rec2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_NET_IO_VADDR as u32,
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
    a.insts(&[
        LoadMem {
            width: U64,
            dst: R15,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(48),
            },
        },
        CmpRI8 {
            width: W64,
            lhs: R15,
            imm8: 24,
        },
    ])?;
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
            dst: R14,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(58),
            },
        },
        Lea {
            is_64: true,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(24),
            },
        },
        CmpRR {
            width: W64,
            lhs: Rax,
            rhs: R15,
        },
    ])?;
    let ja_rec7 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: R14,
        imm32: 0x200,
    })?;
    let ja_rec8 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    let jmp_valid = a.emit_jmp_rel8_placeholder()?;

    // Mid-function recycle + return pad
    let recycle_pad = a.pos();
    for p in [
        jb_rec0, ja_rec1, jne_rec2, jne_rec3, jb_rec4, jne_rec5, jne_rec6, ja_rec7, ja_rec8,
    ] {
        a.patch_rel8_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_NET_RX_AVAIL_VADDR as u32,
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
    a.insts(&[
        PopReg(R15),
        PopReg(R14),
        PopReg(R13),
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;

    // ---- Valid NMSH v1 packet: reply vs request ----
    a.patch_rel8_here(jmp_valid)?;
    a.inst(TestR8Imm8 {
        lhs: R13,
        imm8: 0x80,
    })?;
    let jz_req = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // REPLY: latch into ST_NET_REPLY_* and recycle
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
            src: R14,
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
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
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
    a.emit_jmp_rel32_to(recycle_pad)?;

    // ---- REQUEST: signed NOS-7 opcodes (0x08, 0x11, 0x13) vs legacy unsigned (0x01, 0x02, 0x03) ----
    a.patch_rel8_here(jz_req)?;
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rax,
            src: R13,
        },
        CmpAlImm8(8),
    ])?;
    let je_signed0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpAlImm8(0x11))?;
    let je_signed1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpAlImm8(0x13))?;
    let je_signed2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // Fail closed: legacy unsigned PING/KV_GET/KV_SET dispatch is forbidden. Every stateful
    // NMSH operation must pass the signed AUTH path and Noble Core policy check.
    a.emit_jmp_rel32_to(recycle_pad)?;

    // Shared KV execution block (authenticated AUTH_KV_SET only)
    let run_kv_kernel = a.pos();
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: NOS7_NET_KERNEL_IO_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: R14,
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
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rdx,
        },
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_OS_WORLD_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_NET_KERNEL_IO_VADDR as u32,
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
    let jmp_tx_rep1 = a.emit_jmp_rel32_placeholder()?;

    // ---- SIGNED NOS-7 PATH (0x08 / 0x11 / 0x13) ----
    a.patch_rel8_here(je_signed0)?;
    a.patch_rel8_here(je_signed1)?;
    a.patch_rel8_here(je_signed2)?;

    // Require 56 + plen <= udp_len (24 B hdr + plen + 32 B MAC)
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: R14,
                disp: Disp8(56),
            },
        },
        CmpRR {
            width: W64,
            lhs: Rcx,
            rhs: R15,
        },
    ])?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Ugt), recycle_pad)?; // ja recycle_pad

    // Copy `56 + r14` bytes from rx_pkt + 42 -> NOS7_AUTH_PKT
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(42),
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_PKT_VADDR as u32,
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;

    // 1. Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=2 VERIFY_NMSH_CAP, arg=r14)`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_AUTH_PKT_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_auth_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: strs.err_mac,
        },
        CmpRI8 {
            width: W64,
            lhs: Rax,
            imm8: -33,
        },
    ])?;
    let je_rep_mac = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: strs.err_replay,
        },
        CmpRI8 {
            width: W64,
            lhs: Rax,
            imm8: -34,
        },
    ])?;
    let je_rep_rep = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.err_auth,
    })?;
    let jmp_rep_auth = a.emit_jmp_rel32_placeholder()?;

    // 2. Lean-proved Noble Core `os_cap_policy_exec(POLICY_TABLE, POLICY_IO, op=2 EVAL_REQUEST, 0)`
    a.patch_rel8_here(jz_auth_ok)?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_POLICY_IO_VADDR as u32,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(52),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            src: Rax,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(48),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(16),
            },
            src: Rax,
        },
        LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(50),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_POLICY_TABLE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_POLICY_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_pol_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: strs.err_rate,
        },
        CmpRI8 {
            width: W64,
            lhs: Rax,
            imm8: -36,
        },
    ])?;
    let je_rep_rate = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.err_cap,
    })?;
    let jmp_rep_cap = a.emit_jmp_rel32_placeholder()?;

    // 3. Verified & policy-approved dispatch: 0x11 AUTH_PING, 0x13 AUTH_KV_SET, 0x08 DEPLOY_CAPSULE
    a.patch_rel8_here(jz_pol_ok)?;
    a.inst(CmpR8Imm8 {
        lhs: R13,
        imm8: 0x13,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Eq), run_kv_kernel)?; // je run_kv_kernel
    a.inst(CmpR8Imm8 {
        lhs: R13,
        imm8: 0x11,
    })?;
    let jne_deploy = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.auth_pong,
    })?;
    let jmp_rep_pong = a.emit_jmp_rel32_placeholder()?;

    // ---- 0x08 DEPLOY_CAPSULE: True Code-Over-Wire Strict W^X Execution ----
    a.patch_rel8_here(jne_deploy)?;
    a.inst(CmpRI8 {
        width: W32,
        lhs: R14,
        imm8: 65,
    })?;
    let jb_badcap0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ult))?;
    // Copy capsule payload (r14 B) from rx_pkt + 66 -> NOS7_AUTH_PKT
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(66),
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_PKT_VADDR as u32,
        },
        MovRR {
            width: U64,
            dst: Rcx,
            src: R14,
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;
    // Validate code_len = [AUTH_PKT + 48]: 1 <= code_len <= 960 and 64 + code_len <= r14
    a.insts(&[
        MovImm32Z {
            dst: Rax,
            imm32: (NOS7_AUTH_PKT_VADDR + 48) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        TestRR {
            width: U64,
            lhs: Rcx,
            rhs: Rcx,
        },
    ])?;
    let jz_badcap1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI32 {
        is_64: true,
        lhs: Rcx,
        imm32: (NOS7_BOOT_RX_HASH_LEN as u32) as i32,
    })?;
    let ja_badcap2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;
    a.insts(&[
        Lea {
            is_64: true,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rcx,
                disp: Disp8(64),
            },
        },
        CmpRR {
            width: W64,
            lhs: Rax,
            rhs: R14,
        },
    ])?;
    let ja_badcap3 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ugt))?;

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3 HASH_AND_CHECK_CAPSULE, arg=code_len)`
    // Pin the trusted expected capsule digest from the RX-config page into AUTH_CTX + 96
    // (never derive the expected digest from the untrusted capsule payload).
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_CAPSULE_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_AUTH_CTX_VADDR + 96) as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;
    // Also pin the capsule input argument to the trusted RX-config template (offset +40).
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: (NOS7_CONFIG_VADDR + (NOS7_CFG_CAPSULE_OFF + 40) as u64) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rax,
            imm32: (NOS7_AUTH_PKT_VADDR + 40) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        CmpRR {
            width: W64,
            lhs: Rcx,
            rhs: Rdx,
        },
    ])?;
    let jne_badcap_arg = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_AUTH_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_AUTH_PKT_VADDR as u32,
        },
        PushImm8(3),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_cap_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // Fail-closed capsule tamper rejection (-35) — staging page NEVER marked executable!
    for p in [
        jb_badcap0,
        jz_badcap1,
        ja_badcap2,
        ja_badcap3,
        jne_badcap_arg,
    ] {
        a.patch_rel8_here(p)?;
    }
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.err_capsule,
    })?;
    let jmp_rep_tamper = a.emit_jmp_rel8_placeholder()?;

    // Capsule digest verified! Stage bytes into RW+NX page -> flip PT[62] strictly to R+X + invlpg -> call!
    a.patch_rel8_here(jz_cap_ok)?;
    // Ensure PT[62] is RW+NX before writing (`P=1, RW=1, NX=1`) + invlpg
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: (NOS7_PT_VADDR + (NOS7_CODE_STAGE_PAGE_IDX * 8) as u64) as u32,
        },
        MovImm64 {
            dst: Rax,
            imm64: NOS7_CODE_STAGE_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rax,
        },
        MovImm32Z {
            dst: Rax,
            imm32: NOS7_CODE_STAGE_VADDR as u32,
        },
        InvlpgMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
    ])?;

    // Trap-fill 128 B with 0xcc, then copy verified `code_len` bytes from AUTH_PKT + 64 -> CODE_STAGE
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rax,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000080,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0xcc,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U8,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_AUTH_PKT_VADDR + 64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_CODE_STAGE_VADDR as u32,
        },
        LoadMem {
            width: U32,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(-16),
            },
        },
        StringInst {
            rep: true,
            op: Movs,
            width: U8,
        },
    ])?;

    // Strict W^X Flip: PT[62] = CODE_STAGE | PTE_PRESENT (P=1, RW=0, NX=0 => R+X, NEVER W+X!) + mfence + invlpg
    a.insts(&[
        MovImm32Z {
            dst: Rdx,
            imm32: (NOS7_PT_VADDR + (NOS7_CODE_STAGE_PAGE_IDX * 8) as u64) as u32,
        },
        MovImm32Z {
            dst: Rax,
            imm32: (NOS7_CODE_STAGE_VADDR | PTE_PRESENT) as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rax,
        },
        Mfence,
        MovImm32Z {
            dst: Rax,
            imm32: NOS7_CODE_STAGE_VADDR as u32,
        },
        InvlpgMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
    ])?;

    // Execute newly deployed machine code: `rax = NOS7_CODE_STAGE_VADDR([AUTH_PKT + 40])`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_AUTH_PKT_VADDR + 40) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
        },
        CallReg64(Rax),
        MovRR {
            width: U64,
            dst: R14,
            src: Rax,
        },
    ])?;

    // Format `"DEPLOY_EXEC_OK val=<r14>"` into NET_KERNEL_IO + 8
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_NET_KERNEL_IO_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.deploy_ok,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R14,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_NET_KERNEL_IO_VADDR + 8) as u32,
        },
        MovRR {
            width: U64,
            dst: Rdx,
            src: Rdi,
        },
        AluRR {
            width: W64,
            op: Sub,
            dst: Rdx,
            src: Rsi,
        },
    ])?;
    let jmp_tx_rep2 = a.emit_jmp_rel8_placeholder()?;

    // Shared NUL-terminated string reply builder (`rsi = cstr_vaddr`)
    for p in [
        je_rep_mac,
        je_rep_rep,
        jmp_rep_auth,
        je_rep_rate,
        jmp_rep_cap,
        jmp_rep_pong,
    ] {
        a.patch_call_rel32_here(p)?;
    }
    a.patch_rel8_here(jmp_rep_tamper)?;
    a.inst(MovImm32Z {
        dst: Rdi,
        imm32: (NOS7_NET_KERNEL_IO_VADDR + 8) as u32,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_NET_KERNEL_IO_VADDR + 8) as u32,
        },
        MovRR {
            width: U64,
            dst: Rdx,
            src: Rdi,
        },
        AluRR {
            width: W64,
            op: Sub,
            dst: Rdx,
            src: Rsi,
        },
    ])?;

    // Transmit reply `(op | 0x80, rsi=buf, rdx=len)` back to rx_src_ip / rx_src_mac / rx_seq
    a.patch_call_rel32_here(jmp_tx_rep1)?;
    a.patch_rel8_here(jmp_tx_rep2)?;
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
            imm32: NOS7_NET_IO_VADDR as u32,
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

/// Emit NOS-7 `net_rpc_and_format(rdi=op, rsi=pay, rdx=len, rcx=prefix_mesh_ok)` with full
/// two-hex-digit opcode formatting (`MESH_NET_RX op=0xXX <reply>\nnoble> `).
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
pub(super) fn emit_nos7_net_rpc_and_format(
    a: &mut TrampolineAsm,
    fn_net_tx_nmsh: usize,
    fn_net_poll_rx: usize,
    fn_append_cstr: usize,
    fn_append_hex_byte: usize,
    strs: &Nos7StrAddrs,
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
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS7_IO_BUF_VADDR + 8) as u32,
        },
        TestRR {
            width: U32,
            lhs: Rbx,
            rhs: Rbx,
        },
    ])?;
    let jz_nopfx = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.mesh_ok_pfx,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.patch_rel8_here(jz_nopfx)?;

    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_REPLY_READY),
        },
        imm8: 0,
    })?;
    let jnz_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.mesh_err,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_tail = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jnz_ok)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.mesh_rx_pfx,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMemZx32 {
        width: ZxSrcWidth::U8,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_REPLY_OP),
        },
    })?;
    a.emit_call_rel32_to(fn_append_hex_byte)?;
    a.insts(&[
        MovImm8 {
            dst: Rax,
            imm8: 0x20,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U8,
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
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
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

/// Assemble the complete NOS-7 zero-C11, zero-Clang, zero-`ld.lld` pure-Rust x86-64 hardware
/// bridge trampoline (`<= 3,840 B`, maintaining `> 94%` verified executable code over `62,988 B`).
///
/// Returns `(trampoline_bytes, idt_stubs_offset_in_rx)`.
pub(super) fn assemble_nos7_trampoline(strs: &Nos7StrAddrs) -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_600);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit_pvh_pm32_entry(NOS7_PML4_VADDR as u32, NOS7_GDTR_VADDR as u32)?;

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_8000..0x0023_F000`) + COM1 Init
    a.insts(&[
        MovImm32Z {
            dst: Rsp,
            imm32: NOS7_STACK_TOP_VADDR as u32,
        },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z {
            dst: Rax,
            imm32: NOS7_IDTR_VADDR as u32,
        },
        LidtMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: ((NOS7_STACK_GUARD_VADDR - NOS7_OS_WORLD_VADDR) / 8) as u32,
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
        MovImm32Z {
            dst: Rbp,
            imm32: NOS7_ST_VADDR as u32,
        },
    ])?;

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

    // 3. Hardware Bridge & NOS-7 Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &NOS7_HW_LAYOUT)?;
    let fn_vring_kick = emit_nos4_vring_kick(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, fn_append_hex_byte) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a, &NOS7_HW_LAYOUT)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_setup_q = emit_nos4_virtio_setup_queue(&mut a, fn_map_mmio)?;
    let fn_virtio_init = emit_nos4_virtio_init_all(
        &mut a,
        fn_pci_read32,
        fn_pci_write32,
        fn_map_mmio,
        fn_setup_q,
        &NOS7_HW_LAYOUT,
    )?;
    let fn_blk_xfer_4k = emit_nos4_blk_xfer_4k(&mut a, fn_vring_kick, &NOS7_HW_LAYOUT)?;
    let fn_boot_verify =
        emit_nos7_boot_verify_and_policy_init(&mut a, fn_print_cstr, fn_poweroff, strs)?;
    let fn_run_smp = emit_nos7_run_smp_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_net_tx_nmsh = emit_nos7_net_tx_nmsh(&mut a, fn_vring_kick)?;
    let fn_net_poll_rx = emit_nos7_net_poll_rx(
        &mut a,
        fn_vring_kick,
        fn_net_tx_nmsh,
        fn_append_cstr,
        fn_append_u64_dec,
        strs,
    )?;
    let fn_net_rpc = emit_nos7_net_rpc_and_format(
        &mut a,
        fn_net_tx_nmsh,
        fn_net_poll_rx,
        fn_append_cstr,
        fn_append_hex_byte,
        strs,
    )?;

    // 4. `_boot_main`: Boot RX Self-Hash (BEFORE VirtIO/Shell!) -> Policy Init -> VirtIO -> BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.emit_call_rel32_to(fn_virtio_init)?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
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
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: Rdi,
        src: Rdi,
    })?;
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Serial + VirtIO-Net Live Crypto/CoW/SMP Loop
    let main_loop = a.pos();
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: Rbx,
        src: Rbx,
    })?;

    let rx_wait = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
        },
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

    // Command 1: `smp` (exact 3 bytes "smp") -> run Lean-proved 4-core `os_smp_sched_exec`
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 3,
    })?;
    let jne_smp0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem16Imm16 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm16: 0x6d73,
    })?;
    let jne_smp1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(10),
        },
        imm8: 0x70,
    })?;
    let jne_smp2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.emit_call_rel32_to(fn_run_smp)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    for p in [jne_smp0, jne_smp1, jne_smp2] {
        a.patch_rel8_here(p)?;
    }

    // Command 2: Live VirtIO-net `mesh-tx ...` / `mesh ...` dispatcher
    a.inst(CmpMemImm8 {
        is_64: true,
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_NET_TX_NOTIFY),
        },
        imm8: 0,
    })?;
    let jz_sh0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 9,
    })?;
    let jb_sh1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ult))?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm32: 0x6873656d,
    })?;
    let jne_sh2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(12),
        },
        imm8: 0x2d,
    })?;
    let jne_dash = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Check `mesh-tx auth-*` (`byte[16..21] == "auth-"`)
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(16),
        },
        imm32: 0x68747561,
    })?;
    let jne_auth = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Common defaults for `mesh-tx auth-*`: auth_mode=1, cap_mask=0x03, scheme=1, op=0x11, len=0
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_TX_AUTH_MODE),
            },
            imm32: 0x00010301,
        },
        PushImm8(17),
        PopReg(Rdi),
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

    // Dispatch on 1st char after `"auth-"` at `[rsi + 21]`: 'p','s','f','r','d','q'
    a.insts(&[
        LoadMem {
            width: U8,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(21),
            },
        },
        CmpAlImm8(0x70),
    ])?;
    let je_go_rpc0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpAlImm8(0x73))?;
    let jne_aset = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        PushImm8(19),
        PopReg(Rdi),
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rsi,
            imm8: 21,
        },
        Lea {
            is_64: false,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(-13),
            },
        },
    ])?;
    let jmp_go_rpc1 = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jne_aset)?;
    a.inst(CmpAlImm8(0x66))?;
    let jne_aforge = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        StoreMemImm8 {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_TX_AUTH_MODE),
            },
            imm8: 2,
        },
        LoadMem {
            width: U32,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_SEQ),
            },
        },
        IncReg {
            is_64: false,
            reg: Rax,
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_TX_SEQ_OVERRIDE),
            },
            src: Rax,
        },
    ])?;
    let jmp_go_rpc2 = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jne_aforge)?;
    a.inst(CmpAlImm8(0x72))?;
    let jne_arep = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        LoadMem {
            width: U32,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_NET_SEQ),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_TX_SEQ_OVERRIDE),
            },
            src: Rax,
        },
    ])?;
    let jmp_go_rpc3 = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jne_arep)?;
    a.inst(CmpAlImm8(0x64))?;
    let jne_adeny = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(StoreMemImm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_TX_CAP_MASK),
        },
        imm8: 0x1f,
    })?;
    let jmp_go_rpc4 = a.emit_jmp_rel32_placeholder()?;

    a.patch_rel8_here(jne_adeny)?;
    a.inst(CmpAlImm8(0x71))?;
    let jne_aquota = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(StoreMemImm8 {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(ST_TX_SCHEME_ID),
        },
        imm8: 2,
    })?;
    let jmp_go_rpc5 = a.emit_jmp_rel32_placeholder()?;

    // Check `mesh-tx deploy` / `mesh-tx deploy-tamper` (`[rsi + 16] == "depl"`)
    a.patch_call_rel32_here(jne_auth)?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(16),
        },
        imm32: 0x6c706564,
    })?;
    let jne_deploy_cmd = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    // Copy 80 B capsule template from NOS7_CONFIG + 0x40 -> NOS7_TX_PAYLOAD_SCRATCH
    // `"mesh-tx deploy"` has len 14; `"mesh-tx deploy-tamper"` has len 21 (>= 15).
    a.insts(&[
        CmpRI8 {
            width: W32,
            lhs: Rbx,
            imm8: 15,
        },
        SetccReg8 { cc: Uge, dst: Rbx },
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS7_CONFIG_VADDR + NOS7_CFG_CAPSULE_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_TX_PAYLOAD_SCRATCH_VADDR as u32,
        },
        PushImm8(10),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_TX_PAYLOAD_SCRATCH_VADDR as u32,
        },
        TestRR {
            width: U8,
            lhs: Rbx,
            rhs: Rbx,
        },
    ])?;
    let jz_notamper = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(AluMem8Imm8 {
        op: Bxor,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(64),
        },
        imm8: 1,
    })?;
    a.patch_rel8_here(jz_notamper)?;
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(ST_TX_AUTH_MODE),
            },
            imm32: 0x00080401,
        },
        PushImm8(8),
        PopReg(Rdi),
        PushImm8(80),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;

    // Shared RPC call + drain + loop
    for p in [
        je_go_rpc0,
        jmp_go_rpc1,
        jmp_go_rpc2,
        jmp_go_rpc3,
        jmp_go_rpc4,
        jmp_go_rpc5,
    ] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit_call_rel32_to(fn_net_rpc)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    for p in [
        jz_sh0,
        jb_sh1,
        jne_sh2,
        jne_dash,
        jne_aquota,
        jne_deploy_cmd,
    ] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS7_OS_WORLD_VADDR as u32,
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
    a.insts(&[
        XchgAcc {
            is_64: false,
            reg: Rbx,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS7_IO_BUF_VADDR as u32,
        },
    ])?;

    // Persist CAFS 4 KiB snapshot to VirtIO-blk on "WRITE_OK" ("WR") or "MKFS_OK" ("MK")
    a.insts(&[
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
                "NOS-7 trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

// ============================================================================
// 2D. NOS-10 Pure-Rust Config Page & x86-64 Hardware Bridge
//     (16 Lean-Proved Kernels = 75,205 B: Boot RX + SMP + Live AEAD + Merkle CoW + Gossip)
// ============================================================================

/// Exact virtual addresses of NUL-terminated static strings inside `NOS10_CONFIG_VADDR`.
#[derive(Clone, Copy)]
pub(super) struct Nos10StrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    smp_prefix: u32,
    smp_preempts: u32,
    smp_msgs: u32,
    smp_mig: u32,
    smp_neg: u32,
    smp_err: u32,
    aead_prefix: u32,
    aead_dec: u32,
    aead_tail: u32,
    aead_err: u32,
    merkle_prefix: u32,
    merkle_splits: u32,
    merkle_tail: u32,
    merkle_err: u32,
    gossip_prefix: u32,
    gossip_rv64: u32,
    gossip_wasm: u32,
    gossip_err: u32,
    prompt: u32,
}

/// Build the 4 KiB static `RW+NX` NOS-10 config page (`NOS10_CONFIG_VADDR`).
pub(super) fn build_nos10_config_page(
    verified_kernel: &[u8],
) -> Result<([u8; PAGE_SIZE], Nos10StrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash slice",
        ));
    }
    let mut page = [0u8; PAGE_SIZE];

    // 1. Baked 256-bit expected ARX digest of `os_pure_kernel_step[0..960)` at +0x000
    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }

    // 2. Shared 256-bit key at +0x020 (reused for Boot RX + AEAD)
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 3. Default Noble Core `os_cap_policy_exec` rules (3 * 40 B = 120 B) at +0x090
    let policy_rules: [[u64; 5]; 3] = [[0, 1, 0x07, 4, 10], [1, 2, 0x07, 4, 2], [2, 8, 0x0f, 2, 4]];
    for (r_idx, rule) in policy_rules.iter().enumerate() {
        let base = NOS7_CFG_POLICY_RULES_OFF + r_idx * 40;
        for (w_idx, w) in rule.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 4. Table-driven SMP verification script (8 * 72 B = 576 B) at +0x110
    let smp_ops: [[u64; 9]; 8] = [
        [0, 1, 0x42, 111, 222, 0x0f, 3, 0, (-30i64) as u64],
        [0, 1, 0x10, 0xcafe, 0xbeef, 0x03, 3, 0, 0],
        [2, 3, 0x20, 42, 99, 0x01, 3, 0, 0],
        [0, 0, 0, 0, 0, 0, 4, 1, 0],
        [0, 0, 0, 0, 0, 0, 4, 1, (-53i64) as u64],
        [0, 0, 0, 0, 0, 0, 4, 3, 0],
        [0, 3, 0, 0, 0, 0, 5, 0, (-54i64) as u64],
        [4, 1, 0, 0, 0, 0, 5, 0, 0],
    ];
    for (idx, op) in smp_ops.iter().enumerate() {
        let base = NOS7_CFG_SMP_OPS_OFF + idx * 72;
        for (w_idx, w) in op.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 5. 3 heterogeneous gossip peers (3 * 48 B = 144 B) at +0x350:
    //    [node_id, ipv4_be, udp_port, isa_kind (1=x86_64, 2=wasm32, 3=riscv64), cap_mask, free_sip_slots]
    let gossip_peers: [[u64; 6]; 3] = [
        [101, 0x0a00_0001, 4242, 1, 0x1f, 8],
        [202, 0x0a00_0002, 4242, 2, 0x1f, 12],
        [303, 0x0a00_0003, 4242, 3, 0x1f, 14],
    ];
    for (p_idx, peer) in gossip_peers.iter().enumerate() {
        let base = NOS10_CFG_GOSSIP_PEERS_OFF + p_idx * 48;
        for (w_idx, w) in peer.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 6. 32 B AEAD test plaintext at +0x3E0
    let aead_pt: &[u8; 32] = b"NOBLE_AEAD_RING0_LIVE_PLAINTEXT!";
    page[NOS10_CFG_AEAD_PT_OFF..NOS10_CFG_AEAD_PT_OFF + 32].copy_from_slice(aead_pt);

    // 7. NUL-terminated static ASCII strings starting at +0x400
    let mut cursor = NOS10_CFG_STRINGS_OFF;
    let mut push_str = |s: &[u8]| -> Result<u32, CallError> {
        let off = cursor;
        let end = off + s.len() + 1;
        if end > PAGE_SIZE {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "NOS-10 config string table overflow",
            ));
        }
        page[off..off + s.len()].copy_from_slice(s);
        page[off + s.len()] = 0;
        cursor = end;
        Ok((NOS10_CONFIG_VADDR + off as u64) as u32)
    };

    let addrs = Nos10StrAddrs {
        boot_ok: push_str(b"BOOT_RX_OK\n")?,
        boot_tamper: push_str(b"BOOT_RX_TAMPER\n")?,
        smp_prefix: push_str(b"SMP_OK cores=")?,
        smp_preempts: push_str(b" preempts=")?,
        smp_msgs: push_str(b" msgs=")?,
        smp_mig: push_str(b" mig=")?,
        smp_neg: push_str(b" neg_run=-54 neg_cap=-30")?,
        smp_err: push_str(b"SMP_ERR")?,
        aead_prefix: push_str(b"AEAD_OK enc=")?,
        aead_dec: push_str(b" dec=")?,
        aead_tail: push_str(b" tamper=-38 wiped=1 replay=-34")?,
        aead_err: push_str(b"AEAD_ERR")?,
        merkle_prefix: push_str(b"MERKLE_OK clones=")?,
        merkle_splits: push_str(b" splits=")?,
        merkle_tail: push_str(b" proof=0 tamper=-45")?,
        merkle_err: push_str(b"MERKLE_ERR")?,
        gossip_prefix: push_str(b"GOSSIP_OK peers=")?,
        gossip_rv64: push_str(b" pick_rv64=")?,
        gossip_wasm: push_str(b" pick_wasm=")?,
        gossip_err: push_str(b"GOSSIP_ERR")?,
        prompt: push_str(b"\nnoble> ")?,
    };

    Ok((page, addrs))
}

/// Emit NOS-10 boot RX self-verification (`os_blake3_auth_exec` `op=3`) + `os_cap_policy_exec` seeding.
pub(super) fn emit_nos10_boot_verify_and_policy_init(
    a: &mut TrampolineAsm,
    fn_print_cstr: usize,
    fn_poweroff: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.inst(PushReg(Rbx))?;

    // Copy 32 B mesh key -> NOS10_AUTH_CTX + 0x00
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AUTH_CTX_VADDR as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Copy 32 B expected boot RX digest -> NOS10_AUTH_CTX + 0x60
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_CONFIG_VADDR + NOS7_CFG_BOOT_DIGEST_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_AUTH_CTX_VADDR + 96) as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Copy 960 B of `os_pure_kernel_step` -> NOS10_AUTH_PKT + 64
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: KERNEL_TEXT_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_AUTH_PKT_VADDR + 64) as u32,
        },
        PushImm8((NOS7_BOOT_RX_HASH_LEN / 8) as i8),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3, arg=960)`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AUTH_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AUTH_PKT_VADDR as u32,
        },
        PushImm8(3),
        PopReg(Rdx),
        MovImm32Z {
            dst: Rcx,
            imm32: NOS7_BOOT_RX_HASH_LEN as u32,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_ok = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;

    // Fail-closed tamper halt!
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.boot_tamper,
    })?;
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    // Print BOOT_RX_OK\n and seed 3 Noble Core `os_cap_policy_exec` rules
    a.patch_rel8_here(jz_ok)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.boot_ok,
    })?;
    a.emit_call_rel32_to(fn_print_cstr)?;

    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: (NOS10_CONFIG_VADDR + NOS7_CFG_POLICY_RULES_OFF as u64) as u32,
    })?;
    let rule_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_POLICY_IO_VADDR as u32,
        },
        PushImm8(5),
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
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_POLICY_TABLE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_POLICY_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: ((NOS10_CONFIG_VADDR + (NOS7_CFG_POLICY_RULES_OFF + 120) as u64) as u32) as i32,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), rule_lp)?;

    a.insts(&[PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Emit NOS-10 `run_smp_command()` exercising Lean-proved `os_smp_sched_exec` across 4 cores.
pub(super) fn emit_nos10_run_smp_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Zero 4096 B `NOS10_SMP_SCHED_STATE_VADDR` (512 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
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

    // sched[0] = 4; core[0..4].current_actor_id = 0xFFFF
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 4,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 64,
        },
        MovImm32Z {
            dst: Rax,
            imm32: 0x0000ffff,
        },
        PushImm8(4),
        PopReg(Rcx),
    ])?;
    let init_c = a.pos();
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 64,
        },
    ])?;
    a.emit_loop_rel8_to(init_c)?;

    // Spawn 8 actors (`r12 = 0..8`) across cores `0..3`
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: R12,
        src: R12,
    })?;
    let sp_lp = a.pos();
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_IO_VADDR as u32,
        },
        MovRR {
            width: U64,
            dst: Rax,
            src: R12,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 3,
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
        IncReg {
            is_64: false,
            reg: Rax,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        IncReg {
            is_64: false,
            reg: Rax,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x64,
        },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm8 { dst: Rax, imm8: 7 },
        StringInst {
            rep: false,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_SMP_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_err0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        IncReg {
            is_64: false,
            reg: R12,
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: 8,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), sp_lp)?;

    // Run 20 `APIC_TICK_PREEMPT` (`op=2`) ticks across cores 0..3
    a.inst(AluRR {
        width: W32,
        op: Bxor,
        dst: R12,
        src: R12,
    })?;
    let tk_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U32,
            dst: Rcx,
            src: R12,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rcx,
            imm8: 3,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_SMP_IO_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
    ])?;
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_err1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        IncReg {
            is_64: false,
            reg: R12,
        },
        CmpRI8 {
            width: W32,
            lhs: R12,
            imm8: 20,
        },
    ])?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), tk_lp)?;

    // Execute 8-entry table-driven SMP checks
    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: (NOS10_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF as u64) as u32,
    })?;
    let op_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_IO_VADDR as u32,
        },
        PushImm8(6),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
        },
        LoadMem {
            width: U64,
            dst: R13,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(16),
            },
        },
        Lea {
            is_64: true,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_SMP_IO_VADDR as u32,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.inst(CmpRR {
        width: W64,
        lhs: Rax,
        rhs: R13,
    })?;
    let jne_err2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: ((NOS10_CONFIG_VADDR + (NOS7_CFG_SMP_OPS_OFF + 8 * 72) as u64) as u32) as i32,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), op_lp)?;

    // Format `SMP_OK cores=...`
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: NOS10_SMP_SCHED_STATE_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
    ])?;
    for (str_vaddr, sched_off) in [
        (strs.smp_prefix, 0u8),
        (strs.smp_preempts, 16u8),
        (strs.smp_msgs, 24u8),
        (strs.smp_mig, 32u8),
    ] {
        a.inst(MovImm32Z {
            dst: Rsi,
            imm32: str_vaddr,
        })?;
        a.emit_call_rel32_to(fn_append_cstr)?;
        a.inst(LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8((sched_off) as i8),
            },
        })?;
        a.emit_call_rel32_to(fn_append_u64_dec)?;
    }
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.smp_neg,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jmp_rel8_placeholder()?;

    for p in [jnz_err0, jnz_err1, jne_err2] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.smp_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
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

/// Emit NOS-10 `run_aead_command()` exercising Lean-proved `os_aead_chacha_exec`:
/// 1. `AEAD_ENCRYPT` (op=1, 32 B plaintext) -> 0
/// 2. 1-bit ciphertext tamper + `AEAD_DECRYPT` (op=2) -> -38 + verified 32 B zero-wiped buffer
/// 3. Valid `AEAD_DECRYPT` (op=2) -> 0 + verified exact plaintext match
/// 4. Replay `AEAD_DECRYPT` (op=2, same nonce_ctr=1) -> -34
///
/// Prints `AEAD_OK enc=1 dec=1 tamper=-38 wiped=1 replay=-34\nnoble> `.
pub(super) fn emit_nos10_run_aead_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Zero contiguous AEAD_CTX (2048 B) + AEAD_PKT (1024 B) = 384 qwords
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000180,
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

    // Copy 32 B key -> AEAD_CTX[0..32) and set 96-bit base nonce at [32..44)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x11223344,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            imm32: 0x55667788,
        },
    ])?;

    // Seed AAD words at pkt[8..24) and copy 32 B plaintext -> pkt[64..96)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(16),
            },
            imm32: 2,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_CONFIG_VADDR + NOS10_CFG_AEAD_PT_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_AEAD_PKT_VADDR + 64) as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // 1. AEAD_ENCRYPT (op=1, arg=32)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        PushImm8(1),
        PopReg(Rdx),
        PushImm8(32),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Save encrypted pkt[0..96) -> NOS10_AEAD_SAVED_CT_VADDR (12 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_SAVED_CT_VADDR as u32,
        },
        PushImm8(12),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;

    // 2. Flip 1 bit in ciphertext pkt[64] -> AEAD_DECRYPT (op=2, arg=32) -> expect -38 + wiped=1
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        AluMem8Imm8 {
            op: Bxor,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(64),
            },
            imm8: 1,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        PushImm8(32),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -38,
    })?;
    let err1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    // Verify pkt[64..96) is all zeros
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_AEAD_PKT_VADDR + 64) as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
        },
        Alu64RegMem {
            op: Bor,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
        },
        Alu64RegMem {
            op: Bor,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(16),
            },
        },
        Alu64RegMem {
            op: Bor,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
        },
        TestRR {
            width: U64,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    let err2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 3. Restore saved ciphertext -> valid AEAD_DECRYPT (op=2, arg=32) -> expect 0 + exact plaintext
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_SAVED_CT_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        PushImm8(12),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        PushImm8(32),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err3 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: (NOS10_CONFIG_VADDR + NOS10_CFG_AEAD_PT_OFF as u64) as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_AEAD_PKT_VADDR + 64) as u32,
        },
        PushImm8(4),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Cmps,
            width: U64,
        },
    ])?;
    let err4 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 4. Restore saved ciphertext (same nonce_ctr=1) -> replay AEAD_DECRYPT -> expect -34
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_SAVED_CT_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        PushImm8(12),
        PopReg(Rcx),
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_AEAD_PKT_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        PushImm8(32),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -34,
    })?;
    let err5 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Format `AEAD_OK enc=<ctx[64]> dec=<ctx[72]> tamper=-38 wiped=1 replay=-34\nnoble> `
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: NOS10_AEAD_CTX_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.aead_prefix,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(64),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.aead_dec,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(72),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.aead_tail,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jmp_rel8_placeholder()?;

    for p in [err0, err1, err2, err3, err4, err5] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.aead_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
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

/// Emit NOS-10 `run_merkle_command()` exercising Lean-proved `os_merkle_cafs_exec`:
/// 1. Write leaf 0 (`op=1`) -> 0
/// 2. O(1) CoW snapshot 0 (`op=2`) -> 0 (`clones=1`)
/// 3. Overwrite leaf 0 (`op=1`) triggering CoW split -> 0 (`splits=1`)
/// 4. Verify Merkle proof (`op=3`) -> 0
/// 5. 1-bit tamper Merkle proof (`op=3`) -> -45
///
/// Prints `MERKLE_OK clones=1 splits=1 proof=0 tamper=-45\nnoble> `.
pub(super) fn emit_nos10_run_merkle_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Zero 4096 B `NOS10_MERKLE_FS_VADDR` (512 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_MERKLE_FS_VADDR as u32,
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

    // Init header: total_frames=64, free_frames=64, all 8 leaf frame_ids=64 (unallocated)
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: NOS10_MERKLE_FS_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Zero,
            },
            imm32: 0x40,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(8),
            },
            imm32: 0x40,
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp32(0x240),
            },
        },
        PushImm8(8),
        PopReg(Rcx),
        PushImm8(64),
        PopReg(Rax),
    ])?;
    let lf_lp = a.pos();
    a.insts(&[
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            src: Rax,
        },
        AluRI8 {
            width: W64,
            op: Add,
            dst: Rdi,
            imm8: 16,
        },
    ])?;
    a.emit_loop_rel8_to(lf_lp)?;

    // Helper sequence: io[0]=0, io[8]=digest, call os_merkle_cafs_exec(fs, io, op, 0)
    // 1. ALLOC_LEAF_WRITE (op=1, leaf=0, digest=0x11223344) -> 0
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_MERKLE_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 0x11223344,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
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
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 2. COW_SNAPSHOT (op=2, snap=0) -> 0
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_MERKLE_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 0,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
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
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 3. Overwrite leaf 0 (op=1, leaf=0, digest=0x55667788) triggering CoW split -> 0
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_MERKLE_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 0x55667788,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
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
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 4. VERIFY_MERKLE_PROOF (op=3, leaf=0, valid digest=0x55667788) -> 0
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_MERKLE_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 0x55667788,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
        },
        PushImm8(3),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err3 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // 5. 1-bit tamper VERIFY_MERKLE_PROOF (op=3, leaf=0, tampered digest=0x55667789) -> -45
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_MERKLE_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 0x55667789,
        },
        MovRR {
            width: U64,
            dst: Rdi,
            src: Rbx,
        },
        PushImm8(3),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -45,
    })?;
    let err4 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Format `MERKLE_OK clones=<fs[32]> splits=<fs[40]> proof=0 tamper=-45\nnoble> `
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.merkle_prefix,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(32),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.merkle_splits,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(40),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.merkle_tail,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jmp_rel8_placeholder()?;

    for p in [err0, err1, err2, err3, err4] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.merkle_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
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

/// Emit NOS-10 `run_gossip_command()` exercising Lean-proved `os_gossip_peer_exec`:
/// 1. Register 3 heterogeneous peers (`x86_64`=101, `wasm32`=202, `riscv64`=303) via `UPSERT_HEARTBEAT` (op=1)
/// 2. `PICK_MIGRATION_TARGET` (op=3) for `riscv64` -> `pick_rv64=303`
/// 3. `PICK_MIGRATION_TARGET` (op=3) for `wasm32` -> `pick_wasm=202`
/// 4. `EVICT_STALE` (op=2, ttl=10) -> 0 evicted, `peers=3`
///
/// Prints `GOSSIP_OK peers=3 pick_rv64=303 pick_wasm=202\nnoble> `.
pub(super) fn emit_nos10_run_gossip_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[PushReg(Rbx), PushReg(R12), PushReg(R13)])?;

    // Zero 2048 B `NOS10_GOSSIP_TBL_VADDR` (256 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000100,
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

    // Init local_node_id=1, local_isa=1 (x86_64)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(8),
            },
            imm32: 1,
        },
    ])?;

    // 1. Register 3 peers from NOS10_CONFIG + NOS10_CFG_GOSSIP_PEERS_OFF (3 * 48 B)
    a.inst(MovImm32Z {
        dst: Rbx,
        imm32: (NOS10_CONFIG_VADDR + NOS10_CFG_GOSSIP_PEERS_OFF as u64) as u32,
    })?;
    let peer_lp = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rsi,
            src: Rbx,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_IO_VADDR as u32,
        },
        PushImm8(6),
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
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_GOSSIP_IO_VADDR as u32,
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
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err0 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpRI32 {
        is_64: false,
        lhs: Rbx,
        imm32: ((NOS10_CONFIG_VADDR + (NOS10_CFG_GOSSIP_PEERS_OFF + 3 * 48) as u64) as u32) as i32,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ult), peer_lp)?;

    // 2. PICK_MIGRATION_TARGET (op=3) for riscv64 (preferred_isa=3)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_GOSSIP_IO_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 7,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 3,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(16),
            },
            imm32: 1,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        PushImm8(3),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err1 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_GOSSIP_IO_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: R12,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
        },
    ])?;

    // 3. PICK_MIGRATION_TARGET (op=3) for wasm32 (preferred_isa=2)
    a.insts(&[
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            imm32: 7,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            imm32: 2,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(16),
            },
            imm32: 1,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        PushImm8(3),
        PopReg(Rdx),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err2 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_GOSSIP_IO_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: R13,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
        },
    ])?;

    // 4. EVICT_STALE (op=2, ttl=10) -> expect 0 evicted
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        PushImm8(2),
        PopReg(Rdx),
        PushImm8(10),
        PopReg(Rcx),
    ])?;
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let err3 = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Format `GOSSIP_OK peers=<tbl[24]> pick_rv64=<r12> pick_wasm=<r13>\nnoble> `
    a.insts(&[
        MovImm32Z {
            dst: Rbx,
            imm32: NOS10_GOSSIP_TBL_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.gossip_prefix,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(LoadMem {
        width: U64,
        dst: Rax,
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(24),
        },
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.gossip_rv64,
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
        imm32: strs.gossip_wasm,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.inst(MovRR {
        width: U64,
        dst: Rax,
        src: R13,
    })?;
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    let jmp_prompt = a.emit_jmp_rel8_placeholder()?;

    for p in [err0, err1, err2, err3] {
        a.patch_call_rel32_here(p)?;
    }
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (NOS10_IO_BUF_VADDR + 8) as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: strs.gossip_err,
        },
    ])?;
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: strs.prompt,
    })?;
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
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

/// Assemble the pure-Rust NOS-10 trampoline (`<= 3,840 B`, >96% verified code ratio over `75,205 B`).
pub(super) fn assemble_nos10_trampoline(
    strs: &Nos10StrAddrs,
) -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_000);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit_pvh_pm32_entry(NOS10_PML4_VADDR as u32, NOS10_GDTR_VADDR as u32)?;

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_B000..0x0022_5000`) + COM1 Init
    a.insts(&[
        MovImm32Z {
            dst: Rsp,
            imm32: NOS10_STACK_TOP_VADDR as u32,
        },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z {
            dst: Rax,
            imm32: NOS10_IDTR_VADDR as u32,
        },
        LidtMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: ((NOS10_STACK_GUARD_VADDR - NOS10_OS_WORLD_VADDR) / 8) as u32,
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

    // 3. Hardware Bridge & NOS-10 Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &NOS10_HW_LAYOUT)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, _) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_boot_verify =
        emit_nos10_boot_verify_and_policy_init(&mut a, fn_print_cstr, fn_poweroff, strs)?;
    let fn_run_smp = emit_nos10_run_smp_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_aead = emit_nos10_run_aead_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_merkle =
        emit_nos10_run_merkle_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_gossip =
        emit_nos10_run_gossip_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;

    // 4. `_boot_main`: Boot RX Self-Hash -> Policy Init -> `os_pure_kernel_step` BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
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

    // 5. Main Interactive Ring-0 Serial Loop (`smp`, `aead`, `merkle`, `gossip`, + shell)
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
            imm32: NOS10_IO_BUF_VADDR as u32,
        },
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
    a.inst(StoreMem {
        width: U64,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        src: Rbx,
    })?;

    // Command 1: `smp` (len=3, "sm" + 'p')
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 3,
    })?;
    let jne_smp0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem16Imm16 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm16: 0x6d73,
    })?;
    let jne_smp1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(10),
        },
        imm8: 0x70,
    })?;
    let jne_smp2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.emit_call_rel32_to(fn_run_smp)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_smp0, jne_smp1, jne_smp2] {
        a.patch_rel8_here(p)?;
    }

    // Command 2: `aead` (len=4, "aead" = 0x6461_6561)
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 4,
    })?;
    let jne_aead0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm32: 0x64616561,
    })?;
    let jne_aead1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.emit_call_rel32_to(fn_run_aead)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_aead0, jne_aead1] {
        a.patch_rel8_here(p)?;
    }

    // Command 3: `merkle` (len=6, "merk" = 0x6b72_656d + "le" = 0x656c)
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 6,
    })?;
    let jne_mk0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm32: 0x6b72656d,
    })?;
    let jne_mk1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem16Imm16 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(12),
        },
        imm16: 0x656c,
    })?;
    let jne_mk2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.emit_call_rel32_to(fn_run_merkle)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_mk0, jne_mk1, jne_mk2] {
        a.patch_rel8_here(p)?;
    }

    // Command 4: `gossip` (len=6, "goss" = 0x7373_6f67 + "ip" = 0x7069)
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rbx,
        imm8: 6,
    })?;
    let jne_gs0 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMemImm32 {
        is_64: false,
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(8),
        },
        imm32: 0x73736f67,
    })?;
    let jne_gs1 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(CmpMem16Imm16 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Disp8(12),
        },
        imm16: 0x7069,
    })?;
    let jne_gs2 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.emit_call_rel32_to(fn_run_gossip)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_gs0, jne_gs1, jne_gs2] {
        a.patch_rel8_here(p)?;
    }

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: NOS10_IO_BUF_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: NOS10_OS_WORLD_VADDR as u32,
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
                "NOS-10 trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}
