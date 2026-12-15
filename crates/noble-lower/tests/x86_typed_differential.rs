#![forbid(unsafe_code)]
//! Comprehensive Lean 4.35 ↔ Rust Differential Encoding Corpus & Refusal Suite for `x86_typed`.
//!
//! Verifies:
//! 1. Every single constructor of `RegAllocInst` (all 47 variants — zero `Raw` constructor).
//! 2. All REX extension combinations (`REX.W`, `REX.R`, `REX.X`, `REX.B`, `r8..r15`),
//!    `rsp`/`r12` SIB `0x24` special cases, `rbp`/`r13` `disp8=0` special cases, and `u8`
//!    byte-store forced REX (`spl`/`bpl`/`sil`/`dil`).
//! 3. Immediate & displacement boundaries (`0`, `1`, `127`, `-128`, `128`, `-129`, `i32::MIN`,
//!    `i32::MAX`, `u32::MAX`, `i64`/`u64` imm64) and spill boundaries (`1`, `8`, `120`, `127`,
//!    `128` (`0x80`), `136`, `32768`).
//! 4. Compact shift-by-1 (`D1` / `ShiftOne`) vs explicit shift-imm8 (`C1` / `ShiftImm8`) and
//!    short (`rel8`) vs near (`rel32`) branch forms + fixed-point branch relaxation.
//! 5. Live Lean 4.35 differential check invoking `verification/gpu-lower/proofs/X86_64EncodingDiff.lean`
//!    against the canonical verified Lean encoders (`encodeInst`, `encodeLinkedInst`,
//!    `encodeSuperoptInst`) and independent prefix decoders (`decodePrefix`, `decodeLinkedPrefix`,
//!    `decodeSuperoptPrefix`), writing zero `.olean` files inside the repository.
//! 6. Fail-closed refusal of every invalid operand and assembly error class.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use noble_lower::bp_o1_dispatch::lower_bp_fn_to_x86_64;
use noble_lower::emit_kernels::{
    emit_bytes_eq_avx512_text, emit_fnv1a_text, emit_rfc1071_cksum_text, Fnv1aParams,
    FNV1A_STD_OFFSET_BASIS, FNV1A_STD_PRIME,
};
use noble_ssa::block_params::{parse_block_param_fn, validate_block_param_fn};
use noble_lower::unikernel::{
    emit_virtio_rx_consume_text, emit_virtio_rx_recycle_text, emit_virtio_tx_reclaim_text,
    emit_virtio_tx_submit_text,
};
use noble_lower::x86_typed::{
    assemble_linked_text, decode_one_avx2, decode_one_lap, decode_one_regalloc,
    decode_one_store_world, decode_one_superopt, decode_stream_avx2, decode_stream_lap,
    decode_stream_regalloc, decode_stream_store_world, decode_stream_superopt, encode_stream,
    encode_typed_stream, pad_int3_to, AluOp, AsmProgram, Avx2TypedInst, BranchRelaxPolicy,
    CallSiteId, CondCode, DispKind, Gpr, LabelId, LapDecodeError, LapInst, MemWidth, Opmask,
    RegAllocInst, RexWSubWidth, ShiftOp, SibScale, SpillDisp, StoreWorldTypedInst, SubWidth,
    SuperoptTypedInst, TypedAsmProgram, X86EncodeError, X86ExtEncodeError, Xmm, Ymm, Zmm,
};

struct DiffCase {
    inst: RegAllocInst,
    lean_query: String,
    expect_lean_decode_roundtrip: bool,
}

fn alu_tag(op: AluOp) -> &'static str {
    match op {
        AluOp::Add => "add",
        AluOp::Sub => "sub",
        AluOp::Band => "band",
        AluOp::Bor => "bor",
        AluOp::Bxor => "bxor",
    }
}

fn shift_tag(op: ShiftOp) -> &'static str {
    match op {
        ShiftOp::Shl => "shl",
        ShiftOp::Shr => "shr",
    }
}

fn cc_tag(cc: CondCode) -> &'static str {
    match cc {
        CondCode::Eq => "eq",
        CondCode::Ne => "ne",
        CondCode::Ult => "ult",
        CondCode::Uge => "uge",
        CondCode::Ule => "ule",
        CondCode::Ugt => "ugt",
        CondCode::Slt => "slt",
        CondCode::Sge => "sge",
        CondCode::Sle => "sle",
        CondCode::Sgt => "sgt",
    }
}

fn subw_tag(w: SubWidth) -> &'static str {
    match w {
        SubWidth::U8 => "u8",
        SubWidth::U16 => "u16",
        SubWidth::U32 => "u32",
    }
}

fn memw_tag(w: MemWidth) -> &'static str {
    match w {
        MemWidth::U8 => "u8",
        MemWidth::U16 => "u16",
        MemWidth::U32 => "u32",
        MemWidth::U64 => "u64",
    }
}

fn disp_query(disp: DispKind) -> String {
    match disp {
        DispKind::Zero => "zero".to_string(),
        DispKind::Disp8(d) => format!("disp8 {}", d as u8),
        DispKind::Disp32(d) => format!("disp32 {}", d as u32),
    }
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

/// Build the full Lean ↔ Rust differential corpus covering all 40 Lean-modeled constructors,
/// all 16 GPRs / REX combinations, SIB/disp special cases, and immediate/displacement boundaries.
fn build_lean_differential_corpus() -> Vec<DiffCase> {
    let mut cases = Vec::new();
    let push_case = |cases: &mut Vec<DiffCase>, inst: RegAllocInst, query: String, rt: bool| {
        cases.push(DiffCase {
            inst,
            lean_query: query,
            expect_lean_decode_roundtrip: rt,
        });
    };

    // Representative registers spanning all REX/ModRM/SIB special cases:
    // rax(0, !ext), rcx(1), rdx(2), rbx(3), rsp(4, low3=4), rbp(5, low3=5),
    // rsi(6, enc>=4 !ext), rdi(7, enc>=4 !ext), r8(8, ext), r9(9), r12(12, ext+low3=4),
    // r13(13, ext+low3=5), r15(15, ext+low3=7).
    let key_regs = [
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rbx,
        Gpr::Rsp,
        Gpr::Rbp,
        Gpr::Rsi,
        Gpr::Rdi,
        Gpr::R8,
        Gpr::R11,
        Gpr::R12,
        Gpr::R13,
        Gpr::R15,
    ];
    let sib_idx_regs = [
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rbp,
        Gpr::Rdi,
        Gpr::R8,
        Gpr::R12,
        Gpr::R13,
        Gpr::R15,
    ];
    let imm8_bounds: [i8; 6] = [0, 1, 127, -128, -1, -127];
    let imm32_bounds: [i32; 9] = [0, 1, 127, -128, 128, -129, i32::MIN, i32::MAX, -1];
    let u32_bounds: [u32; 7] = [0, 1, 127, 128, 0x7fff_ffff, 0x8000_0000, u32::MAX];
    let u64_bounds: [u64; 7] = [
        0,
        1,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x0123_4567_89ab_cdef,
        u64::MAX,
    ];

    // 1-2. PushReg & PopReg across all 16 GPRs
    for r in Gpr::ALL {
        push_case(
            &mut cases,
            RegAllocInst::PushReg(r),
            format!("push_reg {}", r.enc()),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::PopReg(r),
            format!("pop_reg {}", r.enc()),
            true,
        );
    }

    // 3. MovRR across all 4 (REX.R, REX.B) combinations and key regs
    for &dst in &key_regs {
        for &src in &[Gpr::Rax, Gpr::Rsp, Gpr::Rbp, Gpr::R8, Gpr::R12, Gpr::R15] {
            push_case(
                &mut cases,
                RegAllocInst::MovRR { dst, src },
                format!("mov_rr {} {}", dst.enc(), src.enc()),
                true,
            );
        }
    }

    // 4-7. MovImm64, MovImm32Z, MovImm32S, XorSelf32
    for &dst in &[Gpr::Rax, Gpr::Rsp, Gpr::Rbp, Gpr::Rdi, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15] {
        for &imm in &u64_bounds {
            push_case(
                &mut cases,
                RegAllocInst::MovImm64 { dst, imm },
                format!("mov_imm64 {} {imm}", dst.enc()),
                true,
            );
        }
        for &imm in &u32_bounds {
            push_case(
                &mut cases,
                RegAllocInst::MovImm32Z { dst, imm },
                format!("mov_imm32z {} {imm}", dst.enc()),
                true,
            );
        }
        for &imm in &imm32_bounds {
            push_case(
                &mut cases,
                RegAllocInst::MovImm32S { dst, imm },
                format!("mov_imm32s {} {}", dst.enc(), imm as u32),
                true,
            );
        }
    }
    for r in Gpr::ALL {
        push_case(
            &mut cases,
            RegAllocInst::XorSelf32 { dst: r },
            format!("xor_self32 {}", r.enc()),
            true,
        );
    }

    // 8-10. AluRR, AluRI8, AluRI32 across all 5 AluOps
    for op in AluOp::ALL {
        for &dst in &[Gpr::Rax, Gpr::Rsp, Gpr::R8, Gpr::R12, Gpr::R15] {
            for &src in &[Gpr::Rcx, Gpr::Rdi, Gpr::R9, Gpr::R15] {
                push_case(
                    &mut cases,
                    RegAllocInst::AluRR { op, dst, src },
                    format!("alu_rr {} {} {}", alu_tag(op), dst.enc(), src.enc()),
                    true,
                );
            }
            for &imm8 in &imm8_bounds {
                push_case(
                    &mut cases,
                    RegAllocInst::AluRI8 { op, dst, imm8 },
                    format!("alu_ri8 {} {} {}", alu_tag(op), dst.enc(), imm8 as u8),
                    true,
                );
            }
            for &imm32 in &imm32_bounds {
                push_case(
                    &mut cases,
                    RegAllocInst::AluRI32 { op, dst, imm32 },
                    format!("alu_ri32 {} {} {}", alu_tag(op), dst.enc(), imm32 as u32),
                    true,
                );
            }
        }
    }

    // 11. ImulRR
    for &dst in &[Gpr::Rax, Gpr::Rbx, Gpr::R8, Gpr::R15] {
        for &src in &[Gpr::Rcx, Gpr::Rbp, Gpr::R11, Gpr::R13] {
            push_case(
                &mut cases,
                RegAllocInst::ImulRR { dst, src },
                format!("imul_rr {} {}", dst.enc(), src.enc()),
                true,
            );
        }
    }

    // 12-13 + 38. ShiftCl, ShiftImm8 (C1, including shamt=1!) & ShiftOne (D1)
    for op in ShiftOp::ALL {
        for r in Gpr::ALL {
            push_case(
                &mut cases,
                RegAllocInst::ShiftCl { op, dst: r },
                format!("shift_cl {} {}", shift_tag(op), r.enc()),
                true,
            );
            push_case(
                &mut cases,
                RegAllocInst::ShiftOne { op, dst: r },
                format!("shift_one {} {}", shift_tag(op), r.enc()),
                true,
            );
            for shamt in [0u8, 1, 2, 7, 31, 63] {
                push_case(
                    &mut cases,
                    RegAllocInst::ShiftImm8 {
                        op,
                        dst: r,
                        shamt,
                    },
                    format!("shift_imm8 {} {} {shamt}", shift_tag(op), r.enc()),
                    true,
                );
            }
        }
    }

    // 14-18. CmpRR, CmpRI8, CmpRI32, TestSelf, IncReg
    for &lhs in &[Gpr::Rax, Gpr::Rdi, Gpr::R8, Gpr::R12, Gpr::R15] {
        for &rhs in &[Gpr::Rcx, Gpr::Rbp, Gpr::R9, Gpr::R15] {
            push_case(
                &mut cases,
                RegAllocInst::CmpRR { lhs, rhs },
                format!("cmp_rr {} {}", lhs.enc(), rhs.enc()),
                true,
            );
        }
        for &imm8 in &imm8_bounds {
            push_case(
                &mut cases,
                RegAllocInst::CmpRI8 { lhs, imm8 },
                format!("cmp_ri8 {} {}", lhs.enc(), imm8 as u8),
                true,
            );
        }
        for &imm32 in &imm32_bounds {
            push_case(
                &mut cases,
                RegAllocInst::CmpRI32 { lhs, imm32 },
                format!("cmp_ri32 {} {}", lhs.enc(), imm32 as u32),
                true,
            );
        }
    }
    for r in Gpr::ALL {
        push_case(
            &mut cases,
            RegAllocInst::TestSelf(r),
            format!("test_self {}", r.enc()),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::IncReg(r),
            format!("inc_reg {}", r.enc()),
            true,
        );
    }

    // 19-20. SetccAl & MovzxAl
    for cc in CondCode::ALL {
        push_case(
            &mut cases,
            RegAllocInst::SetccAl(cc),
            format!("setcc_al {}", cc_tag(cc)),
            true,
        );
    }
    for r in Gpr::ALL {
        push_case(
            &mut cases,
            RegAllocInst::MovzxAl { dst: r },
            format!("movzx_al {}", r.enc()),
            true,
        );
    }

    // 21-22 & 34-37. LoadSpill/StoreSpill (1..=127), Neg128 (128), Spill32 (136..=32768)
    for r in Gpr::ALL {
        for disp8 in [1u8, 8, 64, 120, 127] {
            push_case(
                &mut cases,
                RegAllocInst::LoadSpill { dst: r, disp8 },
                format!("load_spill {} {disp8}", r.enc()),
                true,
            );
            push_case(
                &mut cases,
                RegAllocInst::StoreSpill { disp8, src: r },
                format!("store_spill {disp8} {}", r.enc()),
                true,
            );
        }
        push_case(
            &mut cases,
            RegAllocInst::LoadSpillNeg128 { dst: r },
            format!("load_spill_neg128 {}", r.enc()),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::StoreSpillNeg128 { src: r },
            format!("store_spill_neg128 {}", r.enc()),
            true,
        );
        for disp32 in [136u32, 144, 256, 4096, 32768] {
            push_case(
                &mut cases,
                RegAllocInst::LoadSpill32 { dst: r, disp32 },
                format!("load_spill32 {} {disp32}", r.enc()),
                true,
            );
            push_case(
                &mut cases,
                RegAllocInst::StoreSpill32 { disp32, src: r },
                format!("store_spill32 {disp32} {}", r.enc()),
                true,
            );
        }
    }

    // 23-24 & 29-30. LoadMemIdx / StoreMemIdx (u64) & LoadMemIdxSubForcedRex / StoreMemIdxSubForcedRex
    // Covers ALL 8 (REX.R, REX.X, REX.B) combinations + base=rbp/r13 (disp8=0) + base=rsp/r12!
    let sib_bases = [Gpr::Rax, Gpr::Rsp, Gpr::Rbp, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15];
    let sib_vals = [Gpr::Rax, Gpr::Rdx, Gpr::Rsi, Gpr::R8, Gpr::R12, Gpr::R15];
    for &val in &sib_vals {
        for &base in &sib_bases {
            for &idx in &sib_idx_regs {
                push_case(
                    &mut cases,
                    RegAllocInst::LoadMemIdx {
                        dst: val,
                        base,
                        idx,
                    },
                    format!("load_mem_idx {} {} {}", val.enc(), base.enc(), idx.enc()),
                    true,
                );
                push_case(
                    &mut cases,
                    RegAllocInst::StoreMemIdx {
                        base,
                        idx,
                        src: val,
                    },
                    format!("store_mem_idx {} {} {}", base.enc(), idx.enc(), val.enc()),
                    true,
                );
            }
        }
    }
    for width in SubWidth::ALL {
        for &val in &[Gpr::Rax, Gpr::Rdx, Gpr::Rsi, Gpr::R8, Gpr::R15] {
            for &base in &[Gpr::Rax, Gpr::Rsp, Gpr::Rbp, Gpr::R12, Gpr::R13] {
                for &idx in &[Gpr::Rcx, Gpr::R8, Gpr::R12, Gpr::R15] {
                    push_case(
                        &mut cases,
                        RegAllocInst::LoadMemIdxSubForcedRex {
                            width,
                            dst: val,
                            base,
                            idx,
                        },
                        format!(
                            "load_mem_sub {} {} {} {}",
                            subw_tag(width),
                            val.enc(),
                            base.enc(),
                            idx.enc()
                        ),
                        true,
                    );
                    push_case(
                        &mut cases,
                        RegAllocInst::StoreMemIdxSubForcedRex {
                            width,
                            base,
                            idx,
                            src: val,
                        },
                        format!(
                            "store_mem_sub {} {} {} {}",
                            subw_tag(width),
                            base.enc(),
                            idx.enc(),
                            val.enc()
                        ),
                        true,
                    );
                }
            }
        }
    }

    // 25-28. JccRel32, JmpRel32, CallRel32, Ret
    for cc in CondCode::ALL {
        for &rel32 in &imm32_bounds {
            push_case(
                &mut cases,
                RegAllocInst::JccRel32 { cc, rel32 },
                format!("jcc_rel32 {} {}", cc_tag(cc), rel32 as u32),
                true,
            );
        }
    }
    for &rel32 in &imm32_bounds {
        push_case(
            &mut cases,
            RegAllocInst::JmpRel32 { rel32 },
            format!("jmp_rel32 {}", rel32 as u32),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::CallRel32 { rel32 },
            format!("call_rel32 {}", rel32 as u32),
            true,
        );
    }
    push_case(&mut cases, RegAllocInst::Ret, "ret".to_string(), true);

    // 31-33. Bswap16/32/64 across all 16 GPRs
    for r in Gpr::ALL {
        push_case(
            &mut cases,
            RegAllocInst::Bswap16Reg(r),
            format!("bswap16 {}", r.enc()),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::Bswap32Reg(r),
            format!("bswap32 {}", r.enc()),
            true,
        );
        push_case(
            &mut cases,
            RegAllocInst::Bswap64Reg(r),
            format!("bswap64 {}", r.enc()),
            true,
        );
    }

    // 39-40. LoadMemDisp & StoreMemDisp (`SuperoptInst`)
    // Exercises:
    // - All 4 MemWidths (U8, U16, U32, U64)
    // - U8 store with spl/bpl/sil/dil (`enc >= 4`, `!is_ext`) forcing 0x40 REX vs `rax..rbx` omitting REX
    // - `rsp`/`r12` SIB `0x24` special case across Zero, Disp8, Disp32
    // - `r13` with `Disp8(0)` (never Zero!) and Disp8(-128)/Disp32(128/-129/i32::MIN/i32::MAX)
    let disp_bases = [Gpr::Rax, Gpr::Rsp, Gpr::Rdi, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15];
    let disp_vals = [Gpr::Rax, Gpr::Rbx, Gpr::Rsp, Gpr::Rsi, Gpr::Rdi, Gpr::R8, Gpr::R15];
    let disps = [
        DispKind::Zero,
        DispKind::Disp8(0),
        DispKind::Disp8(1),
        DispKind::Disp8(127),
        DispKind::Disp8(-128),
        DispKind::Disp32(128),
        DispKind::Disp32(-129),
        DispKind::Disp32(i32::MIN),
        DispKind::Disp32(i32::MAX),
    ];
    for width in MemWidth::ALL {
        for &val in &disp_vals {
            for &base in &disp_bases {
                for &disp in &disps {
                    if disp == DispKind::Zero && base.low3() == 5 {
                        continue; // Rejected fail-closed by both Rust and Lean wfDispBase
                    }
                    push_case(
                        &mut cases,
                        RegAllocInst::LoadMemDisp {
                            width,
                            dst: val,
                            base,
                            disp,
                        },
                        format!(
                            "load_mem_disp {} {} {} {}",
                            memw_tag(width),
                            val.enc(),
                            base.enc(),
                            disp_query(disp)
                        ),
                        true,
                    );
                    push_case(
                        &mut cases,
                        RegAllocInst::StoreMemDisp {
                            width,
                            base,
                            disp,
                            src: val,
                        },
                        format!(
                            "store_mem_disp {} {} {} {}",
                            memw_tag(width),
                            base.enc(),
                            val.enc(),
                            disp_query(disp)
                        ),
                        true,
                    );
                }
            }
        }
    }

    cases
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Ok(explicit) = std::env::var("NOBLE_LEAN_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    let pinned = PathBuf::from(
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
    );
    if pinned.is_file() {
        return Some(pinned);
    }
    if let Ok(output) = Command::new("which").arg("lean").output() {
        if output.status.success() {
            let s = String::from_utf8_lossy(&output.stdout).trim().to_string();
            if !s.is_empty() {
                let p = PathBuf::from(s);
                if p.is_file() {
                    return Some(p);
                }
            }
        }
    }
    None
}

fn compile_lean_mod(lean_bin: &Path, proof_dir: &Path, olean_dir: &Path, module: &str) {
    let olean_out = olean_dir.join(format!("{module}.olean"));
    if olean_out.is_file() {
        return;
    }
    let src = proof_dir.join(format!("{module}.lean"));
    let output = Command::new(lean_bin)
        .env("LEAN_PATH", olean_dir)
        .arg("-R")
        .arg(proof_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("failed spawning lean for {module}: {e}"));
    assert!(
        output.status.success(),
        "failed compiling {module}.lean:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

static OLEAN_BUILD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn ensure_diff_oleans(lean_bin: &Path, proof_dir: &Path) -> PathBuf {
    let _guard = OLEAN_BUILD_LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    // Content-addressed cache strictly outside verification/gpu-lower/proofs/.
    let modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "X86_64RegAllocSuperoptSem",
    ];
    let olean_dir = if let Ok(existing) = std::env::var("NOBLE_LEAN_OLEAN_DIR") {
        let p = PathBuf::from(existing);
        std::fs::create_dir_all(&p).expect("create NOBLE_LEAN_OLEAN_DIR");
        p
    } else {
        let mut hasher = blake3::Hasher::new();
        hasher.update(lean_bin.to_string_lossy().as_bytes());
        for m in modules {
            let bytes = std::fs::read(proof_dir.join(format!("{m}.lean")))
                .unwrap_or_else(|e| panic!("failed reading {m}.lean: {e}"));
            hasher.update(m.as_bytes());
            hasher.update(&bytes);
        }
        let cache_key = &hasher.finalize().to_hex()[..16];
        let p = std::env::temp_dir().join(format!("noble-x86-diff-oleans-{cache_key}"));
        std::fs::create_dir_all(&p).expect("create temp olean dir");
        p
    };

    if olean_dir.join("X86_64RegAllocSuperoptSem.olean").is_file()
        && olean_dir.join("X86_64RegAllocLinkedSem.olean").is_file()
        && olean_dir.join("X86_64RegAllocSem.olean").is_file()
    {
        return olean_dir;
    }

    // Stage 1: sequential base chain
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "NobleMemSem");
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64MemSem");
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64LoopInv");

    // Stage 2a: parallel independent leaf semantics + X86_64RegAllocSem
    std::thread::scope(|s| {
        for m in [
            "X86_64Avx2Sem",
            "X86_64Fnv1aSem",
            "X86_64CksumSem",
            "X86_64RegAllocSem",
        ] {
            let dir = &olean_dir;
            s.spawn(move || compile_lean_mod(lean_bin, proof_dir, dir, m));
        }
    });

    // Stage 2b: modules depending on X86_64Avx2Sem
    std::thread::scope(|s| {
        for m in ["X86_64MemEqSem", "X86_64RespIndexSem"] {
            let dir = &olean_dir;
            s.spawn(move || compile_lean_mod(lean_bin, proof_dir, dir, m));
        }
    });

    // Stage 3: sequential linked + superopt chain
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64CallLinkSem");
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64StoreWorldSem");
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64RegAllocLinkedSem");
    compile_lean_mod(lean_bin, proof_dir, &olean_dir, "X86_64RegAllocSuperoptSem");

    olean_dir
}

#[test]
fn lean435_live_differential_encoding_corpus() {
    let cases = build_lean_differential_corpus();
    assert!(
        cases.len() >= 3000,
        "differential corpus must cover >= 3000 cases, got {}",
        cases.len()
    );

    // Every case must encode cleanly in Rust first.
    let mut rust_hexes = Vec::with_capacity(cases.len());
    for (idx, c) in cases.iter().enumerate() {
        let bytes = c
            .inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("Rust encode failed on case #{idx} ({:?}): {e}", c.inst));
        rust_hexes.push(bytes_to_hex(&bytes));
    }

    let require_lean = std::env::var("NOBLE_REQUIRE_LEAN_DIFF")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let Some(lean_bin) = find_lean_binary() else {
        assert!(
            !require_lean,
            "NOBLE_REQUIRE_LEAN_DIFF=1 set but no Lean 4.35 binary found"
        );
        return;
    };

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let driver = proof_dir.join("X86_64EncodingDiff.lean");
    assert!(driver.is_file(), "missing {}", driver.display());

    let olean_dir = ensure_diff_oleans(&lean_bin, &proof_dir);

    let mut child = Command::new(&lean_bin)
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&driver)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --run X86_64EncodingDiff.lean");

    {
        let mut stdin = child.stdin.take().expect("child stdin");
        for (idx, c) in cases.iter().enumerate() {
            if writeln!(stdin, "{idx} {}", c.lean_query).is_err() {
                break;
            }
        }
    }

    let output = child.wait_with_output().expect("wait lean diff driver");
    assert!(
        output.status.success(),
        "Lean differential driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let mut matched = 0usize;
    let mut roundtripped = 0usize;
    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 3, "unexpected Lean output line: `{line}`");
        let idx: usize = parts[0].parse().expect("parse case idx");
        let lean_hex = parts[1];
        let rt_flag = parts[2];
        assert_eq!(
            rust_hexes[idx], lean_hex,
            "Rust vs Lean encoding mismatch on case #{idx} ({:?}, query=`{}`)",
            cases[idx].inst, cases[idx].lean_query
        );
        if cases[idx].expect_lean_decode_roundtrip {
            assert_eq!(
                rt_flag, "1",
                "Lean prefix decoder failed roundtrip on case #{idx} ({:?}, hex={lean_hex})",
                cases[idx].inst
            );
            roundtripped += 1;
        }
        matched += 1;
    }

    assert_eq!(
        matched,
        cases.len(),
        "Lean returned {matched} lines, expected {}",
        cases.len()
    );
    assert_eq!(roundtripped, cases.len());

    // Confirm zero stray .olean files were written inside verification/gpu-lower/proofs/.
    for entry in std::fs::read_dir(&proof_dir).expect("read proof_dir") {
        let p = entry.expect("dir entry").path();
        assert_ne!(
            p.extension().and_then(|e| e.to_str()),
            Some("olean"),
            "stray .olean created inside proof_dir: {}",
            p.display()
        );
    }

    eprintln!(
        "[x86_typed_differential] LIVE Lean 4.35 PASS: {matched}/{matched} byte-identical, {roundtripped}/{roundtripped} Lean prefix-decoder roundtrips (0 stray .oleans)"
    );
}

#[test]
fn distinct_encoding_forms_shift_one_vs_imm8_and_sub_rex_and_short_vs_near() {
    // Compact shift-by-1 (D1) vs explicit shift-imm8 (C1) — exact Myers `shl r15, 1` case!
    assert_eq!(
        RegAllocInst::ShiftOne {
            op: ShiftOp::Shl,
            dst: Gpr::R15,
        }
        .encode_to_vec()
        .expect("shiftOne"),
        vec![0x49, 0xd1, 0xe7]
    );
    assert_eq!(
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shl,
            dst: Gpr::R15,
            shamt: 1,
        }
        .encode_to_vec()
        .expect("shiftImm8 1"),
        vec![0x49, 0xc1, 0xe7, 0x01]
    );

    // Forced-REX (CanonicalLinkedPcc) vs Compact (OptimizedLeaf) sub-64-bit indexed loads/stores
    assert_eq!(
        RegAllocInst::LoadMemIdxSubForcedRex {
            width: SubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }
        .encode_to_vec()
        .expect("forced u8 load"),
        vec![0x40, 0x0f, 0xb6, 0x04, 0x08]
    );
    assert_eq!(
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }
        .encode_to_vec()
        .expect("compact u8 load"),
        vec![0x0f, 0xb6, 0x04, 0x08]
    );
    assert_eq!(
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U16,
            dst: Gpr::R8,
            base: Gpr::R13,
            idx: Gpr::R12,
        }
        .encode_to_vec()
        .expect("compact u16 load ext+r13"),
        vec![0x47, 0x0f, 0xb7, 0x44, 0x25, 0x00]
    );
    // U8 store from rsi (enc=6 >= 4) MUST force 0x40 REX even in compact form (sil vs dh!)
    assert_eq!(
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rsi,
        }
        .encode_to_vec()
        .expect("compact u8 store sil"),
        vec![0x40, 0x88, 0x34, 0x08]
    );
    // U8 store from rdx (enc=2 < 4) omits REX in compact form, keeps 0x40 in forced-REX form
    assert_eq!(
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }
        .encode_to_vec()
        .expect("compact u8 store dl"),
        vec![0x88, 0x14, 0x08]
    );
    assert_eq!(
        RegAllocInst::StoreMemIdxSubForcedRex {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }
        .encode_to_vec()
        .expect("forced u8 store dl"),
        vec![0x40, 0x88, 0x14, 0x08]
    );
    assert_eq!(
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U16,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }
        .encode_to_vec()
        .expect("compact u16 store"),
        vec![0x66, 0x89, 0x14, 0x08]
    );
    assert_eq!(
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U32,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }
        .encode_to_vec()
        .expect("compact u32 store"),
        vec![0x89, 0x14, 0x08]
    );

    // CmpSpillImm8 & CmpSpillImm32 across disp8 (8, 128) and disp32 (136)
    assert_eq!(
        RegAllocInst::CmpSpillImm8 {
            disp: SpillDisp::Disp8(8),
            imm8: 127,
        }
        .encode_to_vec()
        .expect("cmp spill8 imm8"),
        vec![0x48, 0x83, 0x7d, 0xf8, 0x7f]
    );
    assert_eq!(
        RegAllocInst::CmpSpillImm8 {
            disp: SpillDisp::Disp8(128),
            imm8: -128,
        }
        .encode_to_vec()
        .expect("cmp spill128 imm8"),
        vec![0x48, 0x83, 0x7d, 0x80, 0x80]
    );
    assert_eq!(
        RegAllocInst::CmpSpillImm32 {
            disp: SpillDisp::Disp32(136),
            imm32: 128,
        }
        .encode_to_vec()
        .expect("cmp spill32 imm32"),
        vec![0x48, 0x81, 0xbd, 0x78, 0xff, 0xff, 0xff, 0x80, 0x00, 0x00, 0x00]
    );

    // Short (rel8) vs Near (rel32) branch forms across all 10 CondCodes + Jmp + Int3
    for cc in CondCode::ALL {
        let short = RegAllocInst::JccRel8 { cc, rel8: -128 }
            .encode_to_vec()
            .expect("jcc rel8");
        let near = RegAllocInst::JccRel32 { cc, rel32: -129 }
            .encode_to_vec()
            .expect("jcc rel32");
        assert_eq!(short.len(), 2);
        assert_eq!(near.len(), 6);
        assert_eq!(near[0], 0x0f);
        assert_eq!(short[0] + 0x10, near[1]);
        assert_eq!(short[1], 0x80);
    }
    assert_eq!(
        RegAllocInst::JmpRel8 { rel8: 127 }
            .encode_to_vec()
            .expect("jmp rel8"),
        vec![0xeb, 0x7f]
    );
    assert_eq!(
        RegAllocInst::Int3.encode_to_vec().expect("int3"),
        vec![0xcc]
    );
}

#[test]
fn branch_relaxation_fixed_point_and_fixed_rel32_policy() {
    // Small loop: RelaxShort emits 2-byte short branches; FixedRel32 emits 6/5-byte near branches.
    let mut asm = AsmProgram::new();
    let head = asm.new_label();
    let exit = asm.new_label();
    asm.bind_label(head);
    asm.jcc(CondCode::Uge, exit);
    asm.push(RegAllocInst::IncReg(Gpr::R8));
    asm.jmp(head);
    asm.bind_label(exit);
    asm.push(RegAllocInst::Ret);

    let short = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("relax short");
    assert_eq!(
        short.bytes,
        vec![
            0x73, 0x05, // jae +5 (past inc r8 [3B] + jmp -7 [2B])
            0x49, 0xff, 0xc0, // inc r8
            0xeb, 0xf9, // jmp -7 (back to offset 0)
            0xc3, // ret
        ]
    );

    let near = asm
        .encode_leaf(BranchRelaxPolicy::FixedRel32)
        .expect("fixed rel32");
    assert_eq!(
        near.bytes,
        vec![
            0x0f, 0x83, 0x08, 0x00, 0x00, 0x00, // jae +8
            0x49, 0xff, 0xc0, // inc r8
            0xe9, 0xf2, 0xff, 0xff, 0xff, // jmp -14
            0xc3, // ret
        ]
    );

    // Cascading fixed-point relaxation: outer branch spans 126 bytes initially (fits rel8),
    // inner branch spans 128 bytes (must relax +3/+4 bytes), pushing outer branch over 127!
    let mut cascade = AsmProgram::new();
    let outer_end = cascade.new_label();
    let inner_end = cascade.new_label();
    cascade.jcc(CondCode::Eq, outer_end);
    cascade.jmp(inner_end);
    for _ in 0..128 {
        cascade.push(RegAllocInst::Int3);
    }
    cascade.bind_label(inner_end);
    cascade.bind_label(outer_end);
    cascade.push(RegAllocInst::Ret);

    let enc = cascade
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("cascading relaxation converges");
    // Both outer jcc (6B) and inner jmp (5B) must have relaxed to near forms:
    assert_eq!(&enc.bytes[0..2], &[0x0f, 0x84]);
    assert_eq!(enc.bytes[6], 0xe9);
    assert_eq!(enc.label_offset(outer_end).expect("outer_end"), 6 + 5 + 128);
    assert_eq!(enc.bytes.len(), 6 + 5 + 128 + 1);
}

#[test]
fn fail_closed_invalid_operand_and_assembly_refusals() {
    // 1. Invalid register encoding (>= 16)
    assert_eq!(
        Gpr::from_enc(16),
        Err(X86EncodeError::InvalidRegisterEncoding { enc: 16 })
    );
    assert_eq!(
        Gpr::from_enc(255),
        Err(X86EncodeError::InvalidRegisterEncoding { enc: 255 })
    );

    // 2. Invalid SIB index == rsp on every indexed memory instruction
    let rsp_idx_insts = [
        RegAllocInst::LoadMemIdx {
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        },
        RegAllocInst::StoreMemIdx {
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            src: Gpr::Rax,
        },
        RegAllocInst::LoadMemIdxSubForcedRex {
            width: SubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        },
        RegAllocInst::StoreMemIdxSubForcedRex {
            width: SubWidth::U16,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            src: Gpr::Rax,
        },
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U32,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        },
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U8,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            src: Gpr::Rax,
        },
    ];
    for inst in rsp_idx_insts {
        let mut buf = Vec::new();
        assert_eq!(inst.encode(&mut buf), Err(X86EncodeError::InvalidSibIndexRsp));
        assert!(buf.is_empty(), "failed encode must write zero bytes");
    }

    // 3. Out-of-range shift immediate (> 63)
    for shamt in [64u8, 65, 255] {
        let mut buf = Vec::new();
        assert_eq!(
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::Rax,
                shamt,
            }
            .encode(&mut buf),
            Err(X86EncodeError::InvalidShiftAmount { shamt })
        );
        assert!(buf.is_empty());
    }

    // 4. Out-of-range spill disp8 (0 or >= 128) and disp32 (<= 128 or > i32::MAX)
    for disp8 in [0u8, 128, 255] {
        assert_eq!(
            RegAllocInst::LoadSpill {
                dst: Gpr::Rax,
                disp8,
            }
            .encode_to_vec(),
            Err(X86EncodeError::InvalidSpillDisp8 { disp8 })
        );
        assert_eq!(
            RegAllocInst::StoreSpill {
                disp8,
                src: Gpr::Rax,
            }
            .encode_to_vec(),
            Err(X86EncodeError::InvalidSpillDisp8 { disp8 })
        );
    }
    for disp32 in [0u32, 8, 128, 0x8000_0000, u32::MAX] {
        assert_eq!(
            RegAllocInst::LoadSpill32 {
                dst: Gpr::Rax,
                disp32,
            }
            .encode_to_vec(),
            Err(X86EncodeError::InvalidSpillDisp32 { disp32 })
        );
        assert_eq!(
            RegAllocInst::StoreSpill32 {
                disp32,
                src: Gpr::Rax,
            }
            .encode_to_vec(),
            Err(X86EncodeError::InvalidSpillDisp32 { disp32 })
        );
    }
    assert!(SpillDisp::from_offset(0).is_err());
    assert!(SpillDisp::from_offset(0x8000_0000).is_err());
    assert!(RegAllocInst::CmpSpillImm8 {
        disp: SpillDisp::Disp8(0),
        imm8: 0,
    }
    .encode_to_vec()
    .is_err());
    assert!(RegAllocInst::CmpSpillImm8 {
        disp: SpillDisp::Disp8(129),
        imm8: 0,
    }
    .encode_to_vec()
    .is_err());
    assert!(RegAllocInst::CmpSpillImm32 {
        disp: SpillDisp::Disp32(128),
        imm32: 0,
    }
    .encode_to_vec()
    .is_err());

    // 5. Invalid direct memory base == rbp and DispKind::Zero on r13 (low3 == 5)
    assert_eq!(
        RegAllocInst::LoadMemDisp {
            width: MemWidth::U64,
            dst: Gpr::Rax,
            base: Gpr::Rbp,
            disp: DispKind::Disp8(-8),
        }
        .encode_to_vec(),
        Err(X86EncodeError::InvalidDispBaseRbp)
    );
    assert_eq!(
        RegAllocInst::StoreMemDisp {
            width: MemWidth::U8,
            base: Gpr::R13,
            disp: DispKind::Zero,
            src: Gpr::Rax,
        }
        .encode_to_vec(),
        Err(X86EncodeError::InvalidZeroDispForRbpOrR13 { base: Gpr::R13 })
    );

    // 6. encode_stream fails closed on first invalid instruction
    assert!(encode_stream(&[
        RegAllocInst::Ret,
        RegAllocInst::LoadMemIdx {
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        },
    ])
    .is_err());

    // 7. Symbolic assembly errors: duplicate label, undefined label, missing call target, rel32 overflow, bad padding
    let mut dup = AsmProgram::new();
    let l0 = dup.new_label();
    dup.bind_label(l0);
    dup.bind_label(l0);
    assert_eq!(
        dup.encode_leaf(BranchRelaxPolicy::FixedRel32),
        Err(X86EncodeError::DuplicateLabel { label: l0 })
    );

    let mut undef = AsmProgram::new();
    let l_missing = undef.new_label();
    undef.jmp(l_missing);
    assert_eq!(
        undef.encode_leaf(BranchRelaxPolicy::FixedRel32),
        Err(X86EncodeError::UndefinedLabel { label: l_missing })
    );

    let mut call_prog = AsmProgram::new();
    let cid = call_prog.call_site();
    assert_eq!(
        call_prog.encode_leaf(BranchRelaxPolicy::FixedRel32),
        Err(X86EncodeError::MissingCallTarget { id: cid })
    );

    let layout = call_prog
        .compute_layout(BranchRelaxPolicy::FixedRel32)
        .expect("layout");
    let mut far_targets = BTreeMap::new();
    far_targets.insert(cid, (i32::MAX as usize) + 100);
    assert!(matches!(
        call_prog.encode_with_layout(&layout, &far_targets),
        Err(X86EncodeError::BranchOutOfRange { width: "rel32", .. })
    ));

    let mut pad_buf = vec![0x90, 0x90, 0x90];
    assert_eq!(
        pad_int3_to(&mut pad_buf, 2),
        Err(X86EncodeError::PaddingTargetBehindCursor {
            cursor: 3,
            target: 2,
        })
    );
    assert!(assemble_linked_text(&[0xc3, 0xc3], &[(1, &[0xc3])], 4).is_err());
    // Ensure LabelId and CallSiteId types remain cleanly usable in external consumers
    assert_ne!(LabelId(0), LabelId(1));
    assert_ne!(CallSiteId(0), CallSiteId(1));
}

#[test]
fn pilot_structural_invariants_zero_raw_constructor_and_zero_raw_byte_pushes() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let typed_src = std::fs::read_to_string(manifest_dir.join("../noble-isa-lap/src/x86_typed.rs"))
        .expect("read noble-isa-lap/src/x86_typed.rs");
    let typed_code: String = typed_src
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !typed_code.contains("Raw(") && !typed_code.contains("Raw {"),
        "x86_typed.rs must NEVER define a Raw(...) constructor!"
    );

    let regalloc_src = std::fs::read_to_string(manifest_dir.join("src/store_world_regalloc.rs"))
        .expect("read store_world_regalloc.rs");
    let prod_end = regalloc_src
        .find("#[cfg(test)]")
        .unwrap_or(regalloc_src.len());
    let prod = &regalloc_src[..prod_end];
    let codegen_start = prod
        .find("Low-Level Typed x86-64 Instruction Emitters")
        .expect("codegen section header");
    let hash_start = prod
        .find("fn push_checked_u32_regalloc")
        .expect("ast hash section start");
    let codegen_section = &prod[codegen_start..hash_start];

    for forbidden in [
        "out.push(",
        "out.extend_from_slice(",
        "self.out.",
        "emitter.out.",
        "patch_rel32",
        "linked_text_bytes.extend_from_slice",
        "linked_text_bytes.resize",
    ] {
        assert!(
            !codegen_section.contains(forbidden),
            "store_world_regalloc.rs codegen section must contain ZERO `{forbidden}` raw byte sites"
        );
    }

    // Step 7A structural invariant: ZERO `#[allow(` in x86_typed.rs or any of the 5 newly migrated emitters,
    // and ZERO raw machine-code byte-push / template / patch_rel32 sites across all 5 remaining emitters!
    for rel in [
        "src/x86_typed.rs",
        "../noble-isa-lap/src/lib.rs",
        "../noble-isa-lap/src/x86_typed.rs",
        "src/store_world_superopt.rs",
        "src/store_world_emit.rs",
        "src/nssa_call_emit.rs",
        "src/avx2_emit.rs",
        "src/literal_find_avx2.rs",
    ] {
        let src = std::fs::read_to_string(manifest_dir.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        assert!(
            !src.contains("#[allow("),
            "{rel} must contain ZERO `#[allow(...)]` attributes"
        );
    }

    // store_world_superopt.rs: zero raw codegen pushes or SuperoptCodeStream
    let superopt_src = std::fs::read_to_string(manifest_dir.join("src/store_world_superopt.rs"))
        .expect("read store_world_superopt.rs");
    let superopt_prod = &superopt_src[..superopt_src.find("#[cfg(test)]").unwrap_or(superopt_src.len())];
    for forbidden in [
        "fn emit_rex(",
        "fn emit_vex256(",
        "struct SuperoptCodeStream",
        "self.code.cur",
        "emitter.code.cur",
        "patch_rel32",
    ] {
        assert!(
            !superopt_prod.contains(forbidden),
            "store_world_superopt.rs must contain ZERO `{forbidden}`"
        );
    }

    // store_world_emit.rs: zero patch_rel32 or raw code Vec pushes in codegen section (before AST hash helper)
    let sw_emit_src = std::fs::read_to_string(manifest_dir.join("src/store_world_emit.rs"))
        .expect("read store_world_emit.rs");
    let sw_emit_codegen_end = sw_emit_src
        .find("fn push_checked_u32_emit(")
        .expect("store_world_emit AST hash helper start");
    let sw_emit_prod = &sw_emit_src[..sw_emit_codegen_end];
    for forbidden in [
        "fn patch_rel32(",
        "code.push(",
        "code.extend_from_slice(",
        "out.push(",
        "out.extend_from_slice(",
        "linked_text_bytes.extend_from_slice(",
        "linked_text_bytes.resize(",
    ] {
        assert!(
            !sw_emit_prod.contains(forbidden),
            "store_world_emit.rs must contain ZERO `{forbidden}`"
        );
    }

    // nssa_call_emit.rs: zero raw codegen pushes before ELF64 packaging section
    let call_emit_src = std::fs::read_to_string(manifest_dir.join("src/nssa_call_emit.rs"))
        .expect("read nssa_call_emit.rs");
    let call_prod_end = call_emit_src
        .find("pub fn package_linked_pic_elf64_so")
        .expect("package_linked_pic_elf64_so");
    let call_codegen = &call_emit_src[..call_prod_end];
    for forbidden in [
        "fn patch_rel32(",
        "code.push(",
        "code.extend_from_slice(",
        "out.push(",
        "out.extend_from_slice(",
        "linked_text_bytes.extend_from_slice(",
        "linked_text_bytes.resize(",
    ] {
        assert!(
            !call_codegen.contains(forbidden),
            "nssa_call_emit.rs codegen section must contain ZERO `{forbidden}`"
        );
    }

    // avx2_emit.rs & literal_find_avx2.rs: zero static machine-code byte template arrays
    let avx2_src = std::fs::read_to_string(manifest_dir.join("src/avx2_emit.rs"))
        .expect("read avx2_emit.rs");
    let avx2_prod = &avx2_src[..avx2_src.find("#[cfg(test)]").unwrap_or(avx2_src.len())];
    for forbidden in [
        "AVX2_TEMPLATE_BASE",
        "AVX512_SEG0",
        "RESP_INDEX_AVX512_TEMPLATE_BASE",
    ] {
        assert!(
            !avx2_prod.contains(forbidden),
            "avx2_emit.rs must contain ZERO static template `{forbidden}`"
        );
    }
    let lit_src = std::fs::read_to_string(manifest_dir.join("src/literal_find_avx2.rs"))
        .expect("read literal_find_avx2.rs");
    let lit_prod = &lit_src[..lit_src.find("#[cfg(test)]").unwrap_or(lit_src.len())];
    assert!(
        !lit_prod.contains("LITERAL_FIND_AVX2_TEXT: [u8;"),
        "literal_find_avx2.rs must contain ZERO static raw template array"
    );
}

struct SuperoptDiffCase {
    inst: SuperoptTypedInst,
    lean_query: String,
}

fn build_superopt_lean_differential_corpus() -> Vec<SuperoptDiffCase> {
    let mut cases = Vec::new();
    let mut push = |inst: SuperoptTypedInst, lean_query: String| {
        cases.push(SuperoptDiffCase { inst, lean_query });
    };

    let key_gprs = [
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rsp,
        Gpr::Rbp,
        Gpr::Rdi,
        Gpr::R8,
        Gpr::R12,
        Gpr::R13,
        Gpr::R15,
    ];
    let disp_bases = [Gpr::Rax, Gpr::Rsp, Gpr::Rdi, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15];
    let sib_bases = [Gpr::Rax, Gpr::Rsp, Gpr::Rbp, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15];
    let sib_idxs = [Gpr::Rax, Gpr::Rcx, Gpr::Rbp, Gpr::R8, Gpr::R12, Gpr::R13, Gpr::R15];
    let key_ymms = [
        Ymm::Ymm0,
        Ymm::Ymm1,
        Ymm::Ymm3,
        Ymm::Ymm7,
        Ymm::Ymm8,
        Ymm::Ymm11,
        Ymm::Ymm15,
    ];
    let disps = [
        DispKind::Zero,
        DispKind::Disp8(0),
        DispKind::Disp8(32),
        DispKind::Disp8(127),
        DispKind::Disp8(-128),
        DispKind::Disp32(128),
        DispKind::Disp32(-129),
        DispKind::Disp32(i32::MIN),
        DispKind::Disp32(i32::MAX),
    ];
    let imm8_bounds: [i8; 6] = [0, 1, 127, -128, -1, -33];
    let imm32_bounds: [i32; 7] = [0, 1, 127, -128, 128, i32::MIN, i32::MAX];

    // 1. Mov32ZextRR across key GPR pairs (covers optional REX = none, 0x41, 0x44, 0x45)
    for &dst in &key_gprs {
        for &src in &key_gprs {
            push(
                SuperoptTypedInst::Mov32ZextRR { dst, src },
                format!("mov32_zext_rr {} {}", dst.enc(), src.enc()),
            );
        }
    }

    // 2-3. ImulRRI8 & ImulRRI32
    for &dst in &[Gpr::Rax, Gpr::Rdi, Gpr::R8, Gpr::R15] {
        for &src in &[Gpr::Rcx, Gpr::Rbp, Gpr::R9, Gpr::R13] {
            for &imm8 in &imm8_bounds {
                push(
                    SuperoptTypedInst::ImulRRI8 { dst, src, imm8 },
                    format!("imul_rri8 {} {} {}", dst.enc(), src.enc(), imm8 as u8),
                );
            }
            for &imm32 in &imm32_bounds {
                push(
                    SuperoptTypedInst::ImulRRI32 { dst, src, imm32 },
                    format!("imul_rri32 {} {} {}", dst.enc(), src.enc(), imm32 as u32),
                );
            }
        }
    }

    // 4. LeaDisp (exercises rsp/r12 SIB 0x24 and r13 disp8=0)
    for &dst in &[Gpr::Rax, Gpr::Rdi, Gpr::R8, Gpr::R15] {
        for &base in &disp_bases {
            for &disp in &disps {
                if disp == DispKind::Zero && base.low3() == 5 {
                    continue;
                }
                push(
                    SuperoptTypedInst::LeaDisp { dst, base, disp },
                    format!("lea_disp {} {} {}", dst.enc(), base.enc(), disp_query(disp)),
                );
            }
        }
    }

    // 5-6. VmovdquLoad & VmovdquStore (exercises 2-byte 0xC5 vs 3-byte 0xC4 VEX, ymm0..15, rsp/r12/r13)
    for &ymm in &key_ymms {
        for &base in &disp_bases {
            for &disp in &disps {
                if disp == DispKind::Zero && base.low3() == 5 {
                    continue;
                }
                push(
                    SuperoptTypedInst::VmovdquLoad {
                        dst: ymm,
                        base,
                        disp,
                    },
                    format!(
                        "vmovdqu_load {} {} {}",
                        ymm.enc(),
                        base.enc(),
                        disp_query(disp)
                    ),
                );
                push(
                    SuperoptTypedInst::VmovdquStore {
                        base,
                        disp,
                        src: ymm,
                    },
                    format!(
                        "vmovdqu_store {} {} {}",
                        base.enc(),
                        ymm.enc(),
                        disp_query(disp)
                    ),
                );
            }
        }
    }

    // 7-8. VmovdquLoadIdx & VmovdquStoreIdx (all VEX R/X/B combos + rbp/r13 disp8=0)
    for &ymm in &[Ymm::Ymm0, Ymm::Ymm1, Ymm::Ymm8, Ymm::Ymm15] {
        for &base in &sib_bases {
            for &idx in &sib_idxs {
                push(
                    SuperoptTypedInst::VmovdquLoadIdx {
                        dst: ymm,
                        base,
                        idx,
                    },
                    format!("vmovdqu_load_idx {} {} {}", ymm.enc(), base.enc(), idx.enc()),
                );
                push(
                    SuperoptTypedInst::VmovdquStoreIdx {
                        base,
                        idx,
                        src: ymm,
                    },
                    format!(
                        "vmovdqu_store_idx {} {} {}",
                        base.enc(),
                        idx.enc(),
                        ymm.enc()
                    ),
                );
            }
        }
    }

    // 9-10. Vpaddd & Vpxor (all 3-operand VEX R/B/vvvv combos across low/high YMMs)
    for &dst in &[Ymm::Ymm0, Ymm::Ymm3, Ymm::Ymm8, Ymm::Ymm15] {
        for &src1 in &[Ymm::Ymm0, Ymm::Ymm5, Ymm::Ymm8, Ymm::Ymm15] {
            for &src2 in &[Ymm::Ymm1, Ymm::Ymm7, Ymm::Ymm9, Ymm::Ymm15] {
                push(
                    SuperoptTypedInst::Vpaddd { dst, src1, src2 },
                    format!("vpaddd {} {} {}", dst.enc(), src1.enc(), src2.enc()),
                );
                push(
                    SuperoptTypedInst::Vpxor { dst, src1, src2 },
                    format!("vpxor {} {} {}", dst.enc(), src1.enc(), src2.enc()),
                );
            }
        }
    }

    // 11. Vzeroupper
    push(SuperoptTypedInst::Vzeroupper, "vzeroupper".to_string());

    cases
}

#[test]
fn lean435_live_differential_superopt_and_avx2_corpus() {
    let cases = build_superopt_lean_differential_corpus();
    assert!(
        cases.len() >= 1500,
        "superopt Lean differential corpus must cover >= 1500 cases, got {}",
        cases.len()
    );

    let mut rust_hexes = Vec::with_capacity(cases.len());
    for (idx, c) in cases.iter().enumerate() {
        let bytes = c
            .inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("Rust encode failed on superopt case #{idx} ({:?}): {e}", c.inst));
        rust_hexes.push(bytes_to_hex(&bytes));
    }

    let require_lean = std::env::var("NOBLE_REQUIRE_LEAN_DIFF")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let Some(lean_bin) = find_lean_binary() else {
        assert!(
            !require_lean,
            "NOBLE_REQUIRE_LEAN_DIFF=1 set but no Lean 4.35 binary found"
        );
        return;
    };

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let olean_dir = ensure_diff_oleans(&lean_bin, &proof_dir);

    // Ephemeral Lean driver strictly in temp_dir (never inside verification/gpu-lower/proofs/).
    let driver_path = olean_dir.join("superopt_ext_diff_driver.lean");
    let driver_src = r#"import X86_64RegAllocSuperoptSem
open X86_64RegAllocSem (Gpr)
open X86_64RegAllocSuperoptSem (YmmReg DispKind SuperoptInst encodeSuperoptInst decodeSuperoptPrefix)

private def hexDigit (n : Nat) : Char :=
  match n &&& 0x0f with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat >>> 4) :: hexDigit (b.toNat &&& 0x0f) :: acc) []

private def parseGpr? (s : String) : Option Gpr := do
  let n ← s.toNat?
  if n < 16 then Gpr.ofEnc? (UInt8.ofNat n) else none

private def parseYmm? (s : String) : Option YmmReg := do
  let n ← s.toNat?
  if n < 16 then YmmReg.ofEnc? (UInt8.ofNat n) else none

private def parseBv8? (s : String) : Option (BitVec 8) := do
  let n ← s.toNat?
  if n < 256 then some (BitVec.ofNat 8 n) else none

private def parseBv32? (s : String) : Option (BitVec 32) := do
  let n ← s.toNat?
  if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none

private def parseDisp? : List String → Option DispKind
  | ["zero"] => some .zero
  | ["disp8", d] => do some (.disp8 (← parseBv8? d))
  | ["disp32", d] => do some (.disp32 (← parseBv32? d))
  | _ => none

private def evalSuperopt (inst : SuperoptInst) : List UInt8 × Bool :=
  let bs := encodeSuperoptInst inst
  let rt := match decodeSuperoptPrefix bs with
    | some (dec, len) => decide (dec = inst ∧ len = bs.length)
    | none => false
  (bs, rt)

private def evalQuery (tokens : List String) : Except String (String × List UInt8 × Bool) :=
  match tokens with
  | id :: tag :: args =>
    let run : Option (List UInt8 × Bool) := match tag, args with
      | "mov32_zext_rr", [dst, src] => do
        pure <| evalSuperopt (.mov32ZextRR (← parseGpr? dst) (← parseGpr? src))
      | "imul_rri8", [dst, src, imm] => do
        pure <| evalSuperopt (.imulRRI8 (← parseGpr? dst) (← parseGpr? src) (← parseBv8? imm))
      | "imul_rri32", [dst, src, imm] => do
        pure <| evalSuperopt (.imulRRI32 (← parseGpr? dst) (← parseGpr? src) (← parseBv32? imm))
      | "lea_disp", dst :: base :: dispArgs => do
        pure <| evalSuperopt (.leaDisp (← parseGpr? dst) (← parseGpr? base) (← parseDisp? dispArgs))
      | "vmovdqu_load", dst :: base :: dispArgs => do
        pure <| evalSuperopt (.vmovdquLoad (← parseYmm? dst) (← parseGpr? base) (← parseDisp? dispArgs))
      | "vmovdqu_store", base :: src :: dispArgs => do
        pure <| evalSuperopt (.vmovdquStore (← parseGpr? base) (← parseDisp? dispArgs) (← parseYmm? src))
      | "vmovdqu_load_idx", [dst, base, idx] => do
        pure <| evalSuperopt (.vmovdquLoadIdx (← parseYmm? dst) (← parseGpr? base) (← parseGpr? idx))
      | "vmovdqu_store_idx", [base, idx, src] => do
        pure <| evalSuperopt (.vmovdquStoreIdx (← parseGpr? base) (← parseGpr? idx) (← parseYmm? src))
      | "vpaddd", [dst, s1, s2] => do
        pure <| evalSuperopt (.vpaddd (← parseYmm? dst) (← parseYmm? s1) (← parseYmm? s2))
      | "vpxor", [dst, s1, s2] => do
        pure <| evalSuperopt (.vpxor (← parseYmm? dst) (← parseYmm? s1) (← parseYmm? s2))
      | "vzeroupper", [] =>
        some (evalSuperopt .vzeroupper)
      | _, _ => none
    match run with
    | some (bs, rt) => .ok (id, bs, rt)
    | none => .error s!"malformed query: {String.intercalate " " tokens}"
  | _ => .error "expected '<id> <tag> [args...]'"

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let content ← stdin.readToEnd
  for raw in content.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let toks := (line.splitOn " ").filter (fun s => !s.isEmpty)
    match evalQuery toks with
    | .ok (id, bs, rt) =>
      stdout.putStrLn s!"{id} {bytesToHex bs} {if rt then "1" else "0"}"
    | .error msg =>
      stderr.putStrLn s!"ERROR: {msg}"
      return 1
  return 0
"#;
    std::fs::write(&driver_path, driver_src).expect("write temp superopt diff driver");

    let mut child = Command::new(&lean_bin)
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&driver_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --run superopt_ext_diff_driver.lean");

    {
        let mut stdin = child.stdin.take().expect("child stdin");
        for (idx, c) in cases.iter().enumerate() {
            if writeln!(stdin, "{idx} {}", c.lean_query).is_err() {
                break;
            }
        }
    }

    let output = child.wait_with_output().expect("wait superopt lean diff");
    assert!(
        output.status.success(),
        "Lean superopt diff driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let mut matched = 0usize;
    let mut roundtripped = 0usize;
    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 3, "unexpected Lean output line: `{line}`");
        let idx: usize = parts[0].parse().expect("parse case idx");
        assert_eq!(
            rust_hexes[idx], parts[1],
            "Rust vs Lean superopt mismatch on case #{idx} ({:?}, query=`{}`)",
            cases[idx].inst, cases[idx].lean_query
        );
        assert_eq!(
            parts[2], "1",
            "Lean decodeSuperoptPrefix failed roundtrip on case #{idx} ({:?}, hex={})",
            cases[idx].inst, parts[1]
        );
        matched += 1;
        roundtripped += 1;
    }
    assert_eq!(matched, cases.len());
    assert_eq!(roundtripped, cases.len());

    eprintln!(
        "[x86_typed_differential] LIVE Lean 4.35 Superopt+AVX2 PASS: {matched}/{matched} byte-identical, {roundtripped}/{roundtripped} Lean decodeSuperoptPrefix roundtrips"
    );
}

#[test]
fn step7a_store_world_superopt_and_avx2_typed_encodings_and_refusals() {
    // --- 1. StoreWorldTypedInst forms (baseline StoreWorld + nssa_call_emit) ---
    assert_eq!(
        StoreWorldTypedInst::MovzxAl64 { dst: Gpr::Rax }
            .encode_to_vec()
            .expect("movzx rax, al"),
        vec![0x48, 0x0f, 0xb6, 0xc0]
    );
    assert_eq!(
        StoreWorldTypedInst::MovzxAl64 { dst: Gpr::R11 }
            .encode_to_vec()
            .expect("movzx r11, al"),
        vec![0x4c, 0x0f, 0xb6, 0xd8]
    );
    assert_eq!(
        StoreWorldTypedInst::LoadMemIdxSubRexW {
            width: RexWSubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
        }
        .encode_to_vec()
        .expect("rex.w movzx u8"),
        vec![0x48, 0x0f, 0xb6, 0x04, 0x0f]
    );
    assert_eq!(
        StoreWorldTypedInst::LoadMemIdxSubRexW {
            width: RexWSubWidth::U16,
            dst: Gpr::R8,
            base: Gpr::R13,
            idx: Gpr::R12,
        }
        .encode_to_vec()
        .expect("rex.w movzx u16 ext+r13"),
        vec![0x4f, 0x0f, 0xb7, 0x44, 0x25, 0x00]
    );
    assert_eq!(
        StoreWorldTypedInst::XchgAlAh
            .encode_to_vec()
            .expect("xchg al, ah"),
        vec![0x86, 0xe0]
    );

    // --- 2. SuperoptTypedInst scalar 32-bit, rotate, neg, indexed+disp forms ---
    let superopt_golden: &[(SuperoptTypedInst, &[u8])] = &[
        (
            SuperoptTypedInst::Imul32RRI8 {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
                imm8: -5,
            },
            &[0x6b, 0xc7, 0xfb],
        ),
        (
            SuperoptTypedInst::Imul32RRI32 {
                dst: Gpr::R8,
                src: Gpr::R15,
                imm32: 0x1234_5678,
            },
            &[0x45, 0x69, 0xc7, 0x78, 0x56, 0x34, 0x12],
        ),
        (
            SuperoptTypedInst::Alu32RR {
                op: AluOp::Add,
                dst: Gpr::Rax,
                src: Gpr::Rsi,
            },
            &[0x01, 0xf0],
        ),
        (
            SuperoptTypedInst::Alu32RR {
                op: AluOp::Bxor,
                dst: Gpr::R8,
                src: Gpr::R9,
            },
            &[0x45, 0x31, 0xc8],
        ),
        (
            SuperoptTypedInst::Alu32RI8 {
                op: AluOp::Sub,
                dst: Gpr::R10,
                imm8: 16,
            },
            &[0x41, 0x83, 0xea, 0x10],
        ),
        (
            SuperoptTypedInst::Alu32RI32 {
                op: AluOp::Band,
                dst: Gpr::Rdx,
                imm32: 0x0f0f_0f0f,
            },
            &[0x81, 0xe2, 0x0f, 0x0f, 0x0f, 0x0f],
        ),
        (SuperoptTypedInst::Rol64One(Gpr::Rax), &[0x48, 0xd1, 0xc0]),
        (SuperoptTypedInst::Ror64One(Gpr::R8), &[0x49, 0xd1, 0xc8]),
        (
            SuperoptTypedInst::Rol64Imm8 {
                dst: Gpr::Rdi,
                shamt: 13,
            },
            &[0x48, 0xc1, 0xc7, 0x0d],
        ),
        (SuperoptTypedInst::Rol64Cl(Gpr::R12), &[0x49, 0xd3, 0xc4]),
        (SuperoptTypedInst::Rol32One(Gpr::Rax), &[0xd1, 0xc0]),
        (SuperoptTypedInst::Ror32One(Gpr::R9), &[0x41, 0xd1, 0xc9]),
        (
            SuperoptTypedInst::Rol32Imm8 {
                dst: Gpr::Rdx,
                shamt: 16,
            },
            &[0xc1, 0xc2, 0x10],
        ),
        (SuperoptTypedInst::Neg64(Gpr::Rax), &[0x48, 0xf7, 0xd8]),
        (SuperoptTypedInst::Neg64(Gpr::R14), &[0x49, 0xf7, 0xde]),
        (
            SuperoptTypedInst::LeaIdxDisp {
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                idx: Gpr::Rsi,
                disp: DispKind::Zero,
            },
            &[0x48, 0x8d, 0x04, 0x37],
        ),
        (
            SuperoptTypedInst::LeaIdxDisp {
                dst: Gpr::R8,
                base: Gpr::R13,
                idx: Gpr::R12,
                disp: DispKind::Disp8(0),
            },
            &[0x4f, 0x8d, 0x44, 0x25, 0x00],
        ),
        (
            SuperoptTypedInst::LoadMemIdxDisp {
                width: MemWidth::U32,
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                disp: DispKind::Disp8(16),
            },
            &[0x8b, 0x44, 0x0f, 0x10],
        ),
        (
            SuperoptTypedInst::LoadMemIdxDisp {
                width: MemWidth::U64,
                dst: Gpr::R10,
                base: Gpr::R13,
                idx: Gpr::R11,
                disp: DispKind::Disp32(256),
            },
            &[0x4f, 0x8b, 0x94, 0x1d, 0x00, 0x01, 0x00, 0x00],
        ),
        (
            SuperoptTypedInst::StoreMemIdxDisp {
                width: MemWidth::U8,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                disp: DispKind::Disp8(4),
                src: Gpr::Rsi, // sil forces 0x40 REX
            },
            &[0x40, 0x88, 0x74, 0x0f, 0x04],
        ),
        (
            SuperoptTypedInst::StoreMemIdxDisp {
                width: MemWidth::U16,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                disp: DispKind::Zero,
                src: Gpr::Rax,
            },
            &[0x66, 0x89, 0x04, 0x0f],
        ),
    ];
    for (inst, expected) in superopt_golden {
        assert_eq!(
            inst.encode_to_vec().expect("encode superopt golden"),
            *expected,
            "mismatch for {inst:?}"
        );
    }

    // --- 3. Avx2TypedInst: all 33 AVX2 / AVX-512BW / BMI1 / BMI2 / opmask variants ---
    let avx2_golden: &[(Avx2TypedInst, &[u8])] = &[
        (Avx2TypedInst::DecReg(Gpr::R10), &[0x49, 0xff, 0xca]),
        (Avx2TypedInst::Not32(Gpr::Rcx), &[0xf7, 0xd1]),
        (Avx2TypedInst::Not32(Gpr::R9), &[0x41, 0xf7, 0xd1]),
        (
            Avx2TypedInst::Popcnt32 {
                dst: Gpr::Rcx,
                src: Gpr::Rcx,
            },
            &[0xf3, 0x0f, 0xb8, 0xc9],
        ),
        (
            Avx2TypedInst::Popcnt64 {
                dst: Gpr::Rcx,
                src: Gpr::Rcx,
            },
            &[0xf3, 0x48, 0x0f, 0xb8, 0xc9],
        ),
        (
            Avx2TypedInst::Tzcnt64 {
                dst: Gpr::R11,
                src: Gpr::R8,
            },
            &[0xf3, 0x4d, 0x0f, 0xbc, 0xd8],
        ),
        (
            Avx2TypedInst::Cmp8RI8 {
                lhs: Gpr::R10,
                imm8: 0x0a,
            },
            &[0x41, 0x80, 0xfa, 0x0a],
        ),
        (
            Avx2TypedInst::Cmp8RI8 {
                lhs: Gpr::Rsi, // sil forces 0x40 REX
                imm8: 0x20,
            },
            &[0x40, 0x80, 0xfe, 0x20],
        ),
        (
            Avx2TypedInst::SetccReg8 {
                cc: CondCode::Eq,
                dst: Gpr::Rcx,
            },
            &[0x0f, 0x94, 0xc1],
        ),
        (
            Avx2TypedInst::SetccReg8 {
                cc: CondCode::Ne,
                dst: Gpr::Rdi, // dil forces 0x40 REX
            },
            &[0x40, 0x0f, 0x95, 0xc7],
        ),
        (
            Avx2TypedInst::StoreMemIdxScale8 {
                base: Gpr::Rdx,
                idx: Gpr::R9,
                src: Gpr::R11,
            },
            &[0x4e, 0x89, 0x1c, 0xca],
        ),
        (Avx2TypedInst::Nop1, &[0x90]),
        (Avx2TypedInst::Nop4, &[0x0f, 0x1f, 0x40, 0x00]),
        (
            Avx2TypedInst::Nop8,
            &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
        ),
        (
            Avx2TypedInst::Blsr64 {
                dst: Gpr::R8,
                src: Gpr::R8,
            },
            &[0xc4, 0xc2, 0xb8, 0xf3, 0xc8],
        ),
        (
            Avx2TypedInst::Shrx64 {
                dst: Gpr::Rcx,
                src: Gpr::Rcx,
                count: Gpr::R10,
            },
            &[0xc4, 0xe2, 0xab, 0xf7, 0xc9],
        ),
        (
            Avx2TypedInst::VmovdFromGpr32 {
                dst: Xmm::Xmm0,
                src: Gpr::Rdx,
            },
            &[0xc5, 0xf9, 0x6e, 0xc2],
        ),
        (
            Avx2TypedInst::VmovqFromGpr64 {
                dst: Xmm::Xmm0,
                src: Gpr::Rax,
            },
            &[0xc4, 0xe1, 0xf9, 0x6e, 0xc0],
        ),
        (
            Avx2TypedInst::VpbroadcastbYmm {
                dst: Ymm::Ymm0,
                src: Xmm::Xmm0,
            },
            &[0xc4, 0xe2, 0x7d, 0x78, 0xc0],
        ),
        (
            Avx2TypedInst::VpunpcklqdqXmm {
                dst: Xmm::Xmm0,
                src1: Xmm::Xmm0,
                src2: Xmm::Xmm1,
            },
            &[0xc5, 0xf9, 0x6c, 0xc1],
        ),
        (
            Avx2TypedInst::Vinserti128 {
                dst: Ymm::Ymm0,
                src1: Ymm::Ymm0,
                src2: Xmm::Xmm0,
                imm8: 1,
            },
            &[0xc4, 0xe3, 0x7d, 0x38, 0xc0, 0x01],
        ),
        (
            Avx2TypedInst::VpxorXmm {
                dst: Xmm::Xmm4,
                src1: Xmm::Xmm4,
                src2: Xmm::Xmm4,
            },
            &[0xc5, 0xd9, 0xef, 0xe4],
        ),
        (
            Avx2TypedInst::VpsrlwYmmImm8 {
                dst: Ymm::Ymm3,
                src: Ymm::Ymm2,
                imm8: 4,
            },
            &[0xc5, 0xe5, 0x71, 0xd2, 0x04],
        ),
        (
            Avx2TypedInst::VpandYmm {
                dst: Ymm::Ymm3,
                src1: Ymm::Ymm3,
                src2: Ymm::Ymm1,
            },
            &[0xc5, 0xe5, 0xdb, 0xd9],
        ),
        (
            Avx2TypedInst::VpshufbYmm {
                dst: Ymm::Ymm3,
                src1: Ymm::Ymm0,
                src2: Ymm::Ymm3,
            },
            &[0xc4, 0xe2, 0x7d, 0x00, 0xdb],
        ),
        (
            Avx2TypedInst::VpcmpeqbYmm {
                dst: Ymm::Ymm3,
                src1: Ymm::Ymm3,
                src2: Ymm::Ymm4,
            },
            &[0xc5, 0xe5, 0x74, 0xdc],
        ),
        (
            Avx2TypedInst::VpmovmskbYmm {
                dst: Gpr::Rcx,
                src: Ymm::Ymm3,
            },
            &[0xc5, 0xfd, 0xd7, 0xcb],
        ),
        (
            Avx2TypedInst::KmovqToGpr {
                dst: Gpr::R8,
                src: Opmask::K0,
            },
            &[0xc4, 0x61, 0xfb, 0x93, 0xc0],
        ),
        (
            Avx2TypedInst::KmovqFromGpr {
                dst: Opmask::K1,
                src: Gpr::Rcx,
            },
            &[0xc4, 0xe1, 0xfb, 0x92, 0xc9],
        ),
        (
            Avx2TypedInst::VpbroadcastbZmmFromGpr {
                dst: Zmm::Zmm0,
                src: Gpr::Rax,
            },
            &[0x62, 0xf2, 0x7d, 0x48, 0x7a, 0xc0],
        ),
        (
            Avx2TypedInst::Vshufi64x2Zmm {
                dst: Zmm::Zmm0,
                src1: Zmm::Zmm0,
                src2: Zmm::Zmm0,
                imm8: 0,
            },
            &[0x62, 0xf3, 0xfd, 0x48, 0x43, 0xc0, 0x00],
        ),
        (
            Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
                dst: Zmm::Zmm2,
                base: Gpr::Rdi,
                idx: Gpr::Rdx,
                mask: None,
            },
            &[0x62, 0xf1, 0x7f, 0x48, 0x6f, 0x14, 0x17],
        ),
        (
            Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
                dst: Zmm::Zmm2,
                base: Gpr::Rdi,
                idx: Gpr::Rdx,
                mask: Some((Opmask::K1, true)),
            },
            &[0x62, 0xf1, 0x7f, 0xc9, 0x6f, 0x14, 0x17],
        ),
        (
            Avx2TypedInst::VpsrlwZmmImm8 {
                dst: Zmm::Zmm3,
                src: Zmm::Zmm2,
                imm8: 4,
            },
            &[0x62, 0xf1, 0x65, 0x48, 0x71, 0xd2, 0x04],
        ),
        (
            Avx2TypedInst::VpandqZmm {
                dst: Zmm::Zmm3,
                src1: Zmm::Zmm3,
                src2: Zmm::Zmm1,
            },
            &[0x62, 0xf1, 0xe5, 0x48, 0xdb, 0xd9],
        ),
        (
            Avx2TypedInst::VpshufbZmm {
                dst: Zmm::Zmm3,
                src1: Zmm::Zmm0,
                src2: Zmm::Zmm3,
            },
            &[0x62, 0xf2, 0x7d, 0x48, 0x00, 0xdb],
        ),
        (
            Avx2TypedInst::VptestmbZmm {
                dst: Opmask::K0,
                src1: Zmm::Zmm2,
                src2: Zmm::Zmm3,
                mask: None,
            },
            &[0x62, 0xf2, 0x6d, 0x48, 0x26, 0xc3],
        ),
        (
            Avx2TypedInst::VptestmbZmm {
                dst: Opmask::K0,
                src1: Zmm::Zmm2,
                src2: Zmm::Zmm3,
                mask: Some(Opmask::K1),
            },
            &[0x62, 0xf2, 0x6d, 0x49, 0x26, 0xc3],
        ),
        (
            Avx2TypedInst::VpcmpeqbZmm {
                dst: Opmask::K0,
                src1: Zmm::Zmm1,
                src2: Zmm::Zmm0,
                mask: Some(Opmask::K1),
            },
            &[0x62, 0xf1, 0x75, 0x49, 0x74, 0xc0],
        ),
    ];
    for (inst, expected) in avx2_golden {
        assert_eq!(
            inst.encode_to_vec().expect("encode avx2 golden"),
            *expected,
            "mismatch for {inst:?}"
        );
    }

    // --- 4. Fail-closed invalid-operand refusals for all Step 7A extended error classes ---
    assert_eq!(
        Xmm::from_enc(16),
        Err(X86ExtEncodeError::InvalidVectorRegisterEncoding {
            kind: "xmm",
            enc: 16
        })
    );
    assert_eq!(
        Ymm::from_enc(16),
        Err(X86ExtEncodeError::InvalidVectorRegisterEncoding {
            kind: "ymm",
            enc: 16
        })
    );
    assert_eq!(
        Zmm::from_enc(16),
        Err(X86ExtEncodeError::InvalidVectorRegisterEncoding {
            kind: "zmm",
            enc: 16
        })
    );
    assert_eq!(
        Opmask::from_enc(8),
        Err(X86ExtEncodeError::InvalidVectorRegisterEncoding {
            kind: "opmask",
            enc: 8
        })
    );
    assert_eq!(
        StoreWorldTypedInst::LoadMemIdxSubRexW {
            width: RexWSubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        }
        .encode_to_vec(),
        Err(X86EncodeError::InvalidSibIndexRsp)
    );
    assert_eq!(
        SuperoptTypedInst::Rol64Imm8 {
            dst: Gpr::Rax,
            shamt: 64
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::InvalidRotateAmount {
            shamt: 64,
            width: 64
        })
    );
    assert_eq!(
        SuperoptTypedInst::Rol32Imm8 {
            dst: Gpr::Rax,
            shamt: 32
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::InvalidRotateAmount {
            shamt: 32,
            width: 32
        })
    );
    assert_eq!(
        SuperoptTypedInst::LeaDisp {
            dst: Gpr::Rax,
            base: Gpr::Rbp,
            disp: DispKind::Disp8(8),
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidDispBaseRbp))
    );
    assert_eq!(
        SuperoptTypedInst::LeaDisp {
            dst: Gpr::Rax,
            base: Gpr::R13,
            disp: DispKind::Zero,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(
            X86EncodeError::InvalidZeroDispForRbpOrR13 { base: Gpr::R13 }
        ))
    );
    assert_eq!(
        SuperoptTypedInst::LeaIdxDisp {
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            disp: DispKind::Zero,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert_eq!(
        SuperoptTypedInst::LoadMemIdxDisp {
            width: MemWidth::U64,
            dst: Gpr::Rax,
            base: Gpr::R13,
            idx: Gpr::Rcx,
            disp: DispKind::Zero,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(
            X86EncodeError::InvalidZeroDispForRbpOrR13 { base: Gpr::R13 }
        ))
    );
    assert_eq!(
        SuperoptTypedInst::StoreMemIdxDisp {
            width: MemWidth::U32,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            disp: DispKind::Disp8(4),
            src: Gpr::Rax,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert_eq!(
        SuperoptTypedInst::VmovdquLoad {
            dst: Ymm::Ymm0,
            base: Gpr::Rbp,
            disp: DispKind::Disp8(0),
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidDispBaseRbp))
    );
    assert_eq!(
        SuperoptTypedInst::VmovdquStore {
            base: Gpr::R13,
            disp: DispKind::Zero,
            src: Ymm::Ymm0,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(
            X86EncodeError::InvalidZeroDispForRbpOrR13 { base: Gpr::R13 }
        ))
    );
    assert_eq!(
        SuperoptTypedInst::VmovdquLoadIdx {
            dst: Ymm::Ymm0,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert_eq!(
        SuperoptTypedInst::VmovdquStoreIdx {
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            src: Ymm::Ymm0,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert_eq!(
        Avx2TypedInst::StoreMemIdxScale8 {
            base: Gpr::Rdx,
            idx: Gpr::Rsp,
            src: Gpr::Rax,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert_eq!(
        Avx2TypedInst::Vinserti128 {
            dst: Ymm::Ymm0,
            src1: Ymm::Ymm0,
            src2: Xmm::Xmm0,
            imm8: 2,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::InvalidLaneSelectImm { imm8: 2 })
    );
    assert_eq!(
        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
            dst: Zmm::Zmm2,
            base: Gpr::Rdi,
            idx: Gpr::Rdx,
            mask: Some((Opmask::K0, true)),
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::InvalidZeroingMaskK0)
    );
    assert_eq!(
        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
            dst: Zmm::Zmm2,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
            mask: None,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::Base(X86EncodeError::InvalidSibIndexRsp))
    );
    assert!(encode_typed_stream(&[
        Avx2TypedInst::Nop1,
        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
            dst: Zmm::Zmm0,
            base: Gpr::Rdi,
            idx: Gpr::Rdx,
            mask: Some((Opmask::K0, true)),
        },
    ])
    .is_err());

    // Confirm TypedAsmProgram short_branch_count tracks relaxed branches accurately
    let mut asm: TypedAsmProgram<SuperoptTypedInst> = TypedAsmProgram::new();
    let end = asm.new_label();
    asm.jcc(CondCode::Eq, end);
    asm.push(SuperoptTypedInst::Vzeroupper);
    asm.bind_label(end);
    asm.push(SuperoptTypedInst::Base(RegAllocInst::Ret));
    let enc = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("encode typed superopt stream");
    assert_eq!(enc.short_branch_count, 1);
    assert_eq!(enc.bytes, vec![0x74, 0x03, 0xc5, 0xf8, 0x77, 0xc3]);
}

#[test]
fn lap_bidirectional_roundtrip_all_corpus_and_extended_forms() {
    let mut total_roundtripped = 0usize;

    // 1. Exhaustive RegAllocInst bidirectional roundtrip across ALL 6,000+ Lean corpus cases!
    let regalloc_corpus = build_lean_differential_corpus();
    let mut regalloc_stream_insts = Vec::with_capacity(regalloc_corpus.len() + 64);
    for (idx, c) in regalloc_corpus.iter().enumerate() {
        let bytes = c
            .inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("encode regalloc #{idx} ({:?}): {e}", c.inst));
        let (dec, consumed) = decode_one_regalloc(&bytes)
            .unwrap_or_else(|e| panic!("decode_one_regalloc #{idx} ({:?}, {:02x?}): {e}", c.inst, bytes));
        assert_eq!(consumed, bytes.len(), "length mismatch on regalloc #{idx}");
        assert_eq!(dec, c.inst, "structural mismatch on regalloc #{idx}");
        let reencoded = dec
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("re-encode regalloc #{idx}: {e}"));
        assert_eq!(reencoded, bytes, "byte roundtrip mismatch on regalloc #{idx}");
        // Also verify decode_one_superopt and decode_one_avx2 wrap Base identically!
        let (dec_s, len_s) = decode_one_superopt(&bytes).expect("decode_one_superopt base");
        assert_eq!(len_s, bytes.len());
        assert_eq!(dec_s, SuperoptTypedInst::Base(c.inst));
        let (dec_a, len_a) = decode_one_lap(&bytes).expect("decode_one_lap base");
        assert_eq!(len_a, bytes.len());
        assert_eq!(dec_a, LapInst::base(c.inst));
        regalloc_stream_insts.push(c.inst);
        total_roundtripped += 1;
    }

    // 1b. Non-Lean-corpus RegAllocInst forms (compact sub-64, CmpSpillImm, short branches, Int3)
    let extra_regalloc = vec![
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
        },
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U16,
            dst: Gpr::Rdx,
            base: Gpr::Rbp,
            idx: Gpr::Rsi,
        },
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U32,
            dst: Gpr::Rbx,
            base: Gpr::Rsp,
            idx: Gpr::Rdi,
        },
        RegAllocInst::LoadMemIdxSubCompact {
            width: SubWidth::U16,
            dst: Gpr::R8,
            base: Gpr::R13,
            idx: Gpr::R12,
        },
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        },
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rsi,
        },
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U16,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        },
        RegAllocInst::StoreMemIdxSubCompact {
            width: SubWidth::U32,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        },
        RegAllocInst::CmpSpillImm8 {
            disp: SpillDisp::Disp8(8),
            imm8: 127,
        },
        RegAllocInst::CmpSpillImm8 {
            disp: SpillDisp::Disp8(128),
            imm8: -128,
        },
        RegAllocInst::CmpSpillImm32 {
            disp: SpillDisp::Disp32(136),
            imm32: i32::MIN,
        },
        RegAllocInst::JmpRel8 { rel8: -128 },
        RegAllocInst::JmpRel8 { rel8: 127 },
        RegAllocInst::Int3,
    ];
    for cc in CondCode::ALL {
        let inst = RegAllocInst::JccRel8 { cc, rel8: -19 };
        let bytes = inst.encode_to_vec().expect("encode jcc rel8");
        let (dec, len) = decode_one_regalloc(&bytes).expect("decode jcc rel8");
        assert_eq!(len, bytes.len());
        assert_eq!(dec, inst);
        regalloc_stream_insts.push(inst);
        total_roundtripped += 1;
    }
    for inst in extra_regalloc {
        let bytes = inst.encode_to_vec().expect("encode extra regalloc");
        let (dec, len) = decode_one_regalloc(&bytes)
            .unwrap_or_else(|e| panic!("decode extra regalloc {:?} ({:02x?}): {e}", inst, bytes));
        assert_eq!(len, bytes.len());
        assert_eq!(dec.encode_to_vec().expect("re-encode extra"), bytes);
        regalloc_stream_insts.push(dec);
        total_roundtripped += 1;
    }

    // Stream roundtrip across the ENTIRE concatenated RegAllocInst stream!
    let full_regalloc_bytes = encode_stream(&regalloc_stream_insts).expect("encode full regalloc stream");
    let decoded_regalloc_stream =
        decode_stream_regalloc(&full_regalloc_bytes).expect("decode full regalloc stream");
    assert_eq!(decoded_regalloc_stream, regalloc_stream_insts);

    // 2. StoreWorldTypedInst bidirectional roundtrip
    let mut sw_insts = vec![StoreWorldTypedInst::XchgAlAh];
    for r in Gpr::ALL {
        sw_insts.push(StoreWorldTypedInst::MovzxAl64 { dst: r });
    }
    for width in RexWSubWidth::ALL {
        for dst in [Gpr::Rax, Gpr::Rdi, Gpr::R8, Gpr::R15] {
            for base in [Gpr::Rdi, Gpr::Rsp, Gpr::Rbp, Gpr::R12, Gpr::R13] {
                for idx in [Gpr::Rcx, Gpr::R8, Gpr::R12] {
                    sw_insts.push(StoreWorldTypedInst::LoadMemIdxSubRexW {
                        width,
                        dst,
                        base,
                        idx,
                    });
                }
            }
        }
    }
    for inst in &sw_insts {
        let bytes = inst.encode_to_vec().expect("encode store_world inst");
        let (dec, consumed) = decode_one_store_world(&bytes).expect("decode_one_store_world");
        assert_eq!(consumed, bytes.len());
        assert_eq!(&dec, inst);
    }
    let sw_bytes = encode_typed_stream(&sw_insts).expect("encode store_world stream");
    let sw_dec = decode_stream_store_world(&sw_bytes).expect("decode store_world stream");
    assert_eq!(sw_dec, sw_insts);
    total_roundtripped += sw_insts.len();

    // 3. Exhaustive SuperoptTypedInst bidirectional roundtrip across ALL 1,900+ Lean corpus cases + extra forms!
    let superopt_corpus = build_superopt_lean_differential_corpus();
    let mut superopt_stream_insts = Vec::with_capacity(superopt_corpus.len() + 256);
    for (idx, c) in superopt_corpus.iter().enumerate() {
        let bytes = c
            .inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("encode superopt #{idx} ({:?}): {e}", c.inst));
        let (dec, consumed) = decode_one_superopt(&bytes)
            .unwrap_or_else(|e| panic!("decode_one_superopt #{idx} ({:?}, {:02x?}): {e}", c.inst, bytes));
        assert_eq!(consumed, bytes.len());
        assert_eq!(dec, c.inst, "structural mismatch on superopt #{idx}");
        assert_eq!(dec.encode_to_vec().expect("re-encode superopt"), bytes);
        superopt_stream_insts.push(c.inst);
        total_roundtripped += 1;
    }

    let mut extra_superopt = Vec::new();
    for &dst in &[Gpr::Rax, Gpr::Rdi, Gpr::R8, Gpr::R15] {
        for &src in &[Gpr::Rcx, Gpr::R9, Gpr::R14] {
            extra_superopt.push(SuperoptTypedInst::Imul32RRI8 { dst, src, imm8: -5 });
            extra_superopt.push(SuperoptTypedInst::Imul32RRI32 {
                dst,
                src,
                imm32: 0x1234_5678,
            });
            for op in AluOp::ALL {
                extra_superopt.push(SuperoptTypedInst::Alu32RR { op, dst, src });
            }
        }
        for op in AluOp::ALL {
            extra_superopt.push(SuperoptTypedInst::Alu32RI8 { op, dst, imm8: -16 });
            extra_superopt.push(SuperoptTypedInst::Alu32RI32 {
                op,
                dst,
                imm32: 0x0f0f_0f0f,
            });
        }
        extra_superopt.push(SuperoptTypedInst::Rol64One(dst));
        extra_superopt.push(SuperoptTypedInst::Ror64One(dst));
        extra_superopt.push(SuperoptTypedInst::Rol64Imm8 { dst, shamt: 13 });
        extra_superopt.push(SuperoptTypedInst::Rol64Cl(dst));
        extra_superopt.push(SuperoptTypedInst::Rol32One(dst));
        extra_superopt.push(SuperoptTypedInst::Ror32One(dst));
        extra_superopt.push(SuperoptTypedInst::Rol32Imm8 { dst, shamt: 16 });
        extra_superopt.push(SuperoptTypedInst::Neg64(dst));
    }
    for width in MemWidth::ALL {
        for &disp in &[DispKind::Disp8(16), DispKind::Disp32(512)] {
            for &base in &[Gpr::Rdi, Gpr::Rsp, Gpr::R13] {
                for &idx in &[Gpr::Rcx, Gpr::R8, Gpr::R12] {
                    extra_superopt.push(SuperoptTypedInst::LoadMemIdxDisp {
                        width,
                        dst: Gpr::R10,
                        base,
                        idx,
                        disp,
                    });
                    extra_superopt.push(SuperoptTypedInst::StoreMemIdxDisp {
                        width,
                        base,
                        idx,
                        disp,
                        src: Gpr::Rsi,
                    });
                }
            }
        }
    }
    extra_superopt.push(SuperoptTypedInst::LeaIdxDisp {
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        idx: Gpr::Rsi,
        disp: DispKind::Zero,
    });
    extra_superopt.push(SuperoptTypedInst::LeaIdxDisp {
        dst: Gpr::R8,
        base: Gpr::R13,
        idx: Gpr::R12,
        disp: DispKind::Disp8(0),
    });
    for inst in extra_superopt {
        let bytes = inst.encode_to_vec().expect("encode extra superopt");
        let (dec, len) = decode_one_superopt(&bytes)
            .unwrap_or_else(|e| panic!("decode extra superopt {:?} ({:02x?}): {e}", inst, bytes));
        assert_eq!(len, bytes.len());
        assert_eq!(dec.encode_to_vec().expect("re-encode extra superopt"), bytes);
        superopt_stream_insts.push(dec);
        total_roundtripped += 1;
    }
    let full_superopt_bytes =
        encode_typed_stream(&superopt_stream_insts).expect("encode full superopt stream");
    let decoded_superopt_stream =
        decode_stream_superopt(&full_superopt_bytes).expect("decode full superopt stream");
    assert_eq!(decoded_superopt_stream, superopt_stream_insts);

    // 4. Exhaustive Avx2TypedInst / LapInst bidirectional roundtrip (all 33 AVX2/AVX-512 + all 22 new LAP forms!)
    let mut lap_insts: Vec<LapInst> = vec![
        Avx2TypedInst::DecReg(Gpr::Rax),
        Avx2TypedInst::DecReg(Gpr::R10),
        Avx2TypedInst::Not32(Gpr::Rcx),
        Avx2TypedInst::Not32(Gpr::R9),
        Avx2TypedInst::Popcnt32 {
            dst: Gpr::Rcx,
            src: Gpr::Rcx,
        },
        Avx2TypedInst::Popcnt32 {
            dst: Gpr::R11,
            src: Gpr::R8,
        },
        Avx2TypedInst::Popcnt64 {
            dst: Gpr::Rcx,
            src: Gpr::Rcx,
        },
        Avx2TypedInst::Popcnt64 {
            dst: Gpr::R14,
            src: Gpr::R9,
        },
        Avx2TypedInst::Tzcnt64 {
            dst: Gpr::R11,
            src: Gpr::R8,
        },
        Avx2TypedInst::Cmp8RI8 {
            lhs: Gpr::Rax,
            imm8: 0x0a,
        },
        Avx2TypedInst::Cmp8RI8 {
            lhs: Gpr::Rsi,
            imm8: 0x20,
        },
        Avx2TypedInst::Cmp8RI8 {
            lhs: Gpr::R10,
            imm8: 0x0a,
        },
        Avx2TypedInst::SetccReg8 {
            cc: CondCode::Eq,
            dst: Gpr::Rcx,
        },
        Avx2TypedInst::SetccReg8 {
            cc: CondCode::Ne,
            dst: Gpr::Rdi,
        },
        Avx2TypedInst::SetccReg8 {
            cc: CondCode::Slt,
            dst: Gpr::R15,
        },
        Avx2TypedInst::StoreMemIdxScale8 {
            base: Gpr::Rdx,
            idx: Gpr::R9,
            src: Gpr::R11,
        },
        Avx2TypedInst::StoreMemIdxScale8 {
            base: Gpr::R13,
            idx: Gpr::R12,
            src: Gpr::Rax,
        },
        Avx2TypedInst::Nop1,
        Avx2TypedInst::Nop4,
        Avx2TypedInst::Nop8,
        Avx2TypedInst::Blsr64 {
            dst: Gpr::R8,
            src: Gpr::R8,
        },
        Avx2TypedInst::Shrx64 {
            dst: Gpr::Rcx,
            src: Gpr::Rcx,
            count: Gpr::R10,
        },
        Avx2TypedInst::VmovdFromGpr32 {
            dst: Xmm::Xmm0,
            src: Gpr::Rdx,
        },
        Avx2TypedInst::VmovdFromGpr32 {
            dst: Xmm::Xmm12,
            src: Gpr::R9,
        },
        Avx2TypedInst::VmovqFromGpr64 {
            dst: Xmm::Xmm0,
            src: Gpr::Rax,
        },
        Avx2TypedInst::VmovqFromGpr64 {
            dst: Xmm::Xmm15,
            src: Gpr::R14,
        },
        Avx2TypedInst::VpbroadcastbYmm {
            dst: Ymm::Ymm0,
            src: Xmm::Xmm0,
        },
        Avx2TypedInst::VpbroadcastbYmm {
            dst: Ymm::Ymm11,
            src: Xmm::Xmm9,
        },
        Avx2TypedInst::VpunpcklqdqXmm {
            dst: Xmm::Xmm0,
            src1: Xmm::Xmm0,
            src2: Xmm::Xmm1,
        },
        Avx2TypedInst::Vinserti128 {
            dst: Ymm::Ymm0,
            src1: Ymm::Ymm0,
            src2: Xmm::Xmm0,
            imm8: 0,
        },
        Avx2TypedInst::Vinserti128 {
            dst: Ymm::Ymm10,
            src1: Ymm::Ymm11,
            src2: Xmm::Xmm12,
            imm8: 1,
        },
        Avx2TypedInst::VpxorXmm {
            dst: Xmm::Xmm4,
            src1: Xmm::Xmm4,
            src2: Xmm::Xmm4,
        },
        Avx2TypedInst::VpsrlwYmmImm8 {
            dst: Ymm::Ymm3,
            src: Ymm::Ymm2,
            imm8: 4,
        },
        Avx2TypedInst::VpandYmm {
            dst: Ymm::Ymm3,
            src1: Ymm::Ymm3,
            src2: Ymm::Ymm1,
        },
        Avx2TypedInst::VpshufbYmm {
            dst: Ymm::Ymm3,
            src1: Ymm::Ymm0,
            src2: Ymm::Ymm3,
        },
        Avx2TypedInst::VpcmpeqbYmm {
            dst: Ymm::Ymm3,
            src1: Ymm::Ymm3,
            src2: Ymm::Ymm4,
        },
        Avx2TypedInst::VpmovmskbYmm {
            dst: Gpr::Rcx,
            src: Ymm::Ymm3,
        },
        Avx2TypedInst::KmovqToGpr {
            dst: Gpr::R8,
            src: Opmask::K0,
        },
        Avx2TypedInst::KmovqFromGpr {
            dst: Opmask::K1,
            src: Gpr::Rcx,
        },
        Avx2TypedInst::VpbroadcastbZmmFromGpr {
            dst: Zmm::Zmm0,
            src: Gpr::Rax,
        },
        Avx2TypedInst::Vshufi64x2Zmm {
            dst: Zmm::Zmm0,
            src1: Zmm::Zmm0,
            src2: Zmm::Zmm0,
            imm8: 0,
        },
        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
            dst: Zmm::Zmm2,
            base: Gpr::Rdi,
            idx: Gpr::Rdx,
            mask: None,
        },
        Avx2TypedInst::Vmovdqu8ZmmLoadIdx {
            dst: Zmm::Zmm2,
            base: Gpr::R13,
            idx: Gpr::R12,
            mask: Some((Opmask::K2, true)),
        },
        Avx2TypedInst::VpsrlwZmmImm8 {
            dst: Zmm::Zmm3,
            src: Zmm::Zmm2,
            imm8: 4,
        },
        Avx2TypedInst::VpandqZmm {
            dst: Zmm::Zmm3,
            src1: Zmm::Zmm3,
            src2: Zmm::Zmm1,
        },
        Avx2TypedInst::VpshufbZmm {
            dst: Zmm::Zmm3,
            src1: Zmm::Zmm0,
            src2: Zmm::Zmm3,
        },
        Avx2TypedInst::VptestmbZmm {
            dst: Opmask::K0,
            src1: Zmm::Zmm2,
            src2: Zmm::Zmm3,
            mask: None,
        },
        Avx2TypedInst::VptestmbZmm {
            dst: Opmask::K0,
            src1: Zmm::Zmm2,
            src2: Zmm::Zmm3,
            mask: Some(Opmask::K1),
        },
        Avx2TypedInst::VpcmpeqbZmm {
            dst: Opmask::K0,
            src1: Zmm::Zmm1,
            src2: Zmm::Zmm0,
            mask: Some(Opmask::K1),
        },
        Avx2TypedInst::Cqo,
        Avx2TypedInst::Lfence,
        Avx2TypedInst::Sfence,
    ];
    // All 22 newly added LAP forms across registers, condition codes, scales, widths, disps!
    for r in [Gpr::Rax, Gpr::Rcx, Gpr::Rsi, Gpr::R8, Gpr::R15] {
        lap_insts.push(Avx2TypedInst::MovzxAl64 { dst: r });
        lap_insts.push(Avx2TypedInst::LoadRbpDisp32 { dst: r, disp32: -8 });
        lap_insts.push(Avx2TypedInst::LoadRbpDisp32 { dst: r, disp32: -256 });
        lap_insts.push(Avx2TypedInst::LoadRbpDisp32 { dst: r, disp32: 16 });
        lap_insts.push(Avx2TypedInst::StoreRbpDisp32 { disp32: -16, src: r });
        lap_insts.push(Avx2TypedInst::StoreRbpDisp32 { disp32: -512, src: r });
        lap_insts.push(Avx2TypedInst::Idiv64(r));
        lap_insts.push(Avx2TypedInst::Adc64RI8 { dst: r, imm8: 0 });
        lap_insts.push(Avx2TypedInst::Adc32RI8 { dst: r, imm8: -1 });
        lap_insts.push(Avx2TypedInst::Cmp32RI8 { lhs: r, imm8: 1 });
        lap_insts.push(Avx2TypedInst::Cmp32RI32 {
            lhs: r,
            imm32: 256,
        });
        lap_insts.push(Avx2TypedInst::Test32Self(r));
        lap_insts.push(Avx2TypedInst::IncReg32(r));
        for op in ShiftOp::ALL {
            lap_insts.push(Avx2TypedInst::Shift32Imm8 {
                op,
                dst: r,
                shamt: 16,
            });
        }
    }
    for cc in CondCode::ALL {
        lap_insts.push(Avx2TypedInst::Cmovcc64 {
            cc,
            dst: Gpr::Rdx,
            src: Gpr::Rcx,
        });
        lap_insts.push(Avx2TypedInst::Cmovcc64 {
            cc,
            dst: Gpr::R12,
            src: Gpr::R9,
        });
    }
    for op in AluOp::ALL {
        lap_insts.push(Avx2TypedInst::Alu32EaxImm32 { op, imm32: 0xffff });
    }
    for &lhs in &[Gpr::Rax, Gpr::R8, Gpr::R15] {
        for &rhs in &[Gpr::Rcx, Gpr::R9, Gpr::R14] {
            lap_insts.push(Avx2TypedInst::Cmp32RR { lhs, rhs });
        }
    }
    for &disp in &[DispKind::Zero, DispKind::Disp8(8), DispKind::Disp32(256)] {
        lap_insts.push(Avx2TypedInst::Add64FromMemIdxDisp {
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::R8,
            disp,
        });
        lap_insts.push(Avx2TypedInst::Adc64FromMemIdxDisp {
            dst: Gpr::R10,
            base: Gpr::Rsi,
            idx: Gpr::R12,
            disp,
        });
    }
    for width in MemWidth::ALL {
        for scale in [SibScale::Scale2, SibScale::Scale4, SibScale::Scale8] {
            for &disp in &[DispKind::Zero, DispKind::Disp8(4), DispKind::Disp32(64)] {
                lap_insts.push(Avx2TypedInst::LoadMemIdxScaledDisp {
                    width,
                    dst: Gpr::R10,
                    base: Gpr::Rdi,
                    idx: Gpr::R9,
                    scale,
                    disp,
                });
                lap_insts.push(Avx2TypedInst::StoreMemIdxScaledDisp {
                    width,
                    base: Gpr::Rdi,
                    idx: Gpr::R9,
                    scale,
                    disp,
                    src: Gpr::Rsi,
                });
            }
        }
    }
    for &(base, idx) in &[(Gpr::Rsi, Gpr::Rcx), (Gpr::Rsi, Gpr::R10), (Gpr::R13, Gpr::R12)] {
        lap_insts.push(Avx2TypedInst::StoreMemIdxImm8 { base, idx, imm8: 0 });
        lap_insts.push(Avx2TypedInst::StoreMemIdxImm8 { base, idx, imm8: 1 });
    }

    let mut lap_canonical_stream = Vec::with_capacity(lap_insts.len());
    for (idx, inst) in lap_insts.iter().enumerate() {
        let bytes = inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("encode lap #{idx} ({inst:?}): {e}"));
        let (dec, consumed) = decode_one_avx2(&bytes)
            .unwrap_or_else(|e| panic!("decode_one_avx2 #{idx} ({inst:?}, {:02x?}): {e}", bytes));
        assert_eq!(consumed, bytes.len());
        let reencoded = dec
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("re-encode lap #{idx}: {e}"));
        assert_eq!(reencoded, bytes, "LAP byte roundtrip mismatch on #{idx} ({inst:?})");
        lap_canonical_stream.push(dec);
        total_roundtripped += 1;
    }
    let full_lap_bytes =
        encode_typed_stream(&lap_canonical_stream).expect("encode full LAP stream");
    let decoded_lap_stream = decode_stream_avx2(&full_lap_bytes).expect("decode full LAP stream");
    assert_eq!(decoded_lap_stream, lap_canonical_stream);

    // 5. Verify ALL migrated real emitted kernel streams (emit_kernels + unikernel VirtIO)
    //    are 100% byte-identical AND roundtrip through decode_stream_lap -> encode_typed_stream!
    let expected_virtio_rx_consume: [u8; 119] = [
        0x0f, 0xb7, 0x47, 0x02, 0x44, 0x0f, 0xb7, 0x02, 0x44, 0x39, 0xc0, 0x74, 0x4f, 0x0f, 0xae,
        0xe8, 0x45, 0x89, 0xc1, 0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, 0x46, 0x8b, 0x54, 0xcf,
        0x04, 0x46, 0x8b, 0x5c, 0xcf, 0x08, 0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, 0x73, 0x32,
        0x42, 0x0f, 0xb6, 0x04, 0x16, 0x83, 0xf8, 0x01, 0x75, 0x30, 0x49, 0x39, 0xcb, 0x7f, 0x33,
        0x42, 0xc6, 0x04, 0x16, 0x00, 0x41, 0xff, 0xc0, 0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00,
        0x4c, 0x89, 0x02, 0x4c, 0x89, 0x52, 0x08, 0x4c, 0x89, 0x5a, 0x10, 0xb8, 0x01, 0x00, 0x00,
        0x00, 0xc3, 0x31, 0xc0, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7,
        0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0xc3,
    ];
    let expected_virtio_rx_recycle: [u8; 84] = [
        0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00, 0x73, 0x3b, 0x0f, 0xb6, 0x04, 0x0e, 0x85, 0xc0,
        0x75, 0x3b, 0xc6, 0x04, 0x0e, 0x01, 0x44, 0x0f, 0xb7, 0x02, 0x45, 0x89, 0xc1, 0x41, 0x81,
        0xe1, 0xff, 0x00, 0x00, 0x00, 0x66, 0x42, 0x89, 0x4c, 0x4f, 0x04, 0x0f, 0xae, 0xf8, 0x41,
        0xff, 0xc0, 0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, 0x66, 0x44, 0x89, 0x47, 0x02, 0x4c,
        0x89, 0x02, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff,
        0xc3, 0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
    ];
    let expected_virtio_tx_reclaim: [u8; 96] = [
        0x0f, 0xb7, 0x47, 0x02, 0x44, 0x0f, 0xb7, 0x02, 0x44, 0x39, 0xc0, 0x74, 0x40, 0x0f, 0xae,
        0xe8, 0x45, 0x89, 0xc1, 0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, 0x46, 0x8b, 0x54, 0xcf,
        0x04, 0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, 0x73, 0x28, 0x42, 0x0f, 0xb6, 0x04, 0x16,
        0x83, 0xf8, 0x01, 0x75, 0x26, 0x42, 0xc6, 0x04, 0x16, 0x00, 0x41, 0xff, 0xc0, 0x41, 0x81,
        0xe0, 0xff, 0xff, 0x00, 0x00, 0x4c, 0x89, 0x02, 0x4c, 0x89, 0x11, 0xb8, 0x01, 0x00, 0x00,
        0x00, 0xc3, 0x31, 0xc0, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7,
        0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
    ];

    assert_eq!(emit_virtio_rx_consume_text(), expected_virtio_rx_consume);
    assert_eq!(emit_virtio_rx_recycle_text(), expected_virtio_rx_recycle);
    assert_eq!(emit_virtio_tx_reclaim_text(), expected_virtio_tx_reclaim);
    assert_eq!(emit_virtio_tx_submit_text(), expected_virtio_rx_recycle);

    let kernel_streams: &[(&str, Vec<u8>)] = &[
        (
            "fnv1a",
            emit_fnv1a_text(Fnv1aParams {
                offset_basis: FNV1A_STD_OFFSET_BASIS,
                prime: FNV1A_STD_PRIME,
            }),
        ),
        ("rfc1071_cksum", emit_rfc1071_cksum_text()),
        ("bytes_eq_avx512", emit_bytes_eq_avx512_text()),
        ("virtio_rx_consume", emit_virtio_rx_consume_text()),
        ("virtio_rx_recycle", emit_virtio_rx_recycle_text()),
        ("virtio_tx_reclaim", emit_virtio_tx_reclaim_text()),
        ("virtio_tx_submit", emit_virtio_tx_submit_text()),
    ];
    for (name, bytes) in kernel_streams {
        let decoded = decode_stream_lap(bytes)
            .unwrap_or_else(|e| panic!("decode_stream_lap failed on kernel `{name}`: {e}"));
        let reencoded = encode_typed_stream(&decoded)
            .unwrap_or_else(|e| panic!("encode_typed_stream failed on kernel `{name}`: {e}"));
        assert_eq!(
            &reencoded, bytes,
            "LAP stream roundtrip mismatch on kernel `{name}`"
        );
        total_roundtripped += decoded.len();
    }

    // 5b. Also roundtrip a real compiled bp_o1_dispatch function (arith, div, rem, cmp, select, cyclic swap)!
    let bp_src = r#"
        fn lap_bp_roundtrip(%a: i64, %b: i64, %n: i64) -> i64 {
        entry:
            %q = div %a, %b
            %r = rem %a, %b
            %gt = gt %q, %r
            %sel = select %gt, %q, %r
            br loop(%sel, %b, %n)
        loop(%x: i64, %y: i64, %k: i64):
            %done = le %k, 0
            cbr %done, exit(%x), step(%x, %y, %k)
        step(%sx: i64, %sy: i64, %sk: i64):
            %nk = sub %sk, 1
            br loop(%sy, %sx, %nk)
        exit(%res: i64):
            ret %res
        }
    "#;
    let bp_parsed = parse_block_param_fn(bp_src).expect("parse bp fn");
    let bp_val = validate_block_param_fn(&bp_parsed).expect("validate bp fn");
    let bp_compiled = lower_bp_fn_to_x86_64(&bp_val).expect("lower bp fn");
    let bp_decoded = decode_stream_lap(&bp_compiled.code).expect("decode_stream_lap bp_compiled");
    let bp_reencoded = encode_typed_stream(&bp_decoded).expect("re-encode bp_compiled");
    assert_eq!(bp_reencoded, bp_compiled.code);
    total_roundtripped += bp_decoded.len();

    // 6. Fail-closed LAP decoder refusals
    assert_eq!(decode_one_regalloc(&[]), Err(LapDecodeError::EmptyInput));
    assert_eq!(decode_one_superopt(&[]), Err(LapDecodeError::EmptyInput));
    assert_eq!(decode_one_lap(&[]), Err(LapDecodeError::EmptyInput));
    assert!(matches!(
        decode_one_regalloc(&[0x48, 0xb8, 0x01, 0x02]),
        Err(LapDecodeError::UnexpectedEof { .. })
    ));
    assert!(matches!(
        decode_one_lap(&[0xf4]),
        Err(LapDecodeError::UnknownOpcode { byte: 0xf4, .. })
    ));
    // Non-canonical 3-byte VEX where 2-byte VEX applies (vzeroupper encoded with C4 E1 78 77)
    assert!(matches!(
        decode_one_superopt(&[0xc4, 0xe1, 0x78, 0x77]),
        Err(LapDecodeError::NonCanonicalEncoding { .. })
    ));
    // High-byte register dh without REX on 0x88 store
    assert!(matches!(
        decode_one_regalloc(&[0x88, 0x34, 0x08]),
        Err(LapDecodeError::NonCanonicalEncoding { .. })
    ));
    // EVEX zeroing with k0 (#UD)
    assert!(matches!(
        decode_one_lap(&[0x62, 0xf1, 0x7f, 0xc8, 0x6f, 0x14, 0x17]),
        Err(LapDecodeError::InvalidPrefix { .. })
    ));
    // Shift32Imm8 out-of-range shamt > 31 refusal on both encode and decode
    assert_eq!(
        Avx2TypedInst::Shift32Imm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rax,
            shamt: 32,
        }
        .encode_to_vec(),
        Err(X86ExtEncodeError::InvalidShift32Amount { shamt: 32 })
    );
    assert!(matches!(
        decode_one_lap(&[0xc1, 0xe8, 32]),
        Err(LapDecodeError::InvalidImmediate { .. })
    ));

    assert!(
        total_roundtripped >= 8383,
        "LAP bidirectional roundtrip must cover >= 8383 instructions, got {total_roundtripped}"
    );
    eprintln!(
        "[x86_typed_differential] Adapted LAP Bidirectional PASS: {total_roundtripped}/{total_roundtripped} exact encode->decode->encode roundtrips (including 7 migrated kernel streams)"
    );
}

#[test]
fn lap_zero_raw_x86_emitter_sites() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));

    // 1. x86_typed.rs must NEVER define a Raw(...) constructor and must have 0 #[allow(...)].
    let typed_src = std::fs::read_to_string(manifest_dir.join("../noble-isa-lap/src/x86_typed.rs"))
        .expect("read noble-isa-lap/src/x86_typed.rs");
    let typed_code: String = typed_src
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !typed_code.contains("Raw(") && !typed_code.contains("Raw {"),
        "x86_typed.rs must NEVER define a Raw(...) constructor"
    );

    // 2. Zero #[allow(...)] attributes across x86_typed.rs and ALL migrated emitters.
    for rel in [
        "src/x86_typed.rs",
        "../noble-isa-lap/src/lib.rs",
        "../noble-isa-lap/src/x86_typed.rs",
        "src/store_world_regalloc.rs",
        "src/store_world_superopt.rs",
        "src/store_world_emit.rs",
        "src/nssa_call_emit.rs",
        "src/avx2_emit.rs",
        "src/literal_find_avx2.rs",
        "src/bp_o1_dispatch.rs",
        "src/emit_kernels.rs",
        "src/unikernel.rs",
        "src/package_so.rs",
        "src/lower_noble_native.rs",
        "src/pure_noble_os/mod.rs",
        "src/pure_noble_os/layout.rs",
        "src/pure_noble_os/asm_bridge.rs",
        "src/pure_noble_os/asm_nos.rs",
        "src/pure_noble_os/asm_r5_hw.rs",
        "src/pure_noble_os/elf_layout.rs",
        "src/pure_noble_os/uefi_pe.rs",
        "src/pure_noble_os/os_images.rs",
        "src/pure_noble_os/composed_root.rs",
        "src/pure_noble_os/r5_composed.rs",
        "src/pure_noble_os/tests.rs",
    ] {
        let src = std::fs::read_to_string(manifest_dir.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        assert!(
            !src.contains("#[allow("),
            "{rel} must contain ZERO `#[allow(...)]` attributes"
        );
    }

    // 3. bp_o1_dispatch.rs: zero raw x86 emit_bytes / emit_u8 / manual patch_rel32 / raw stub bytes
    let bp_src = std::fs::read_to_string(manifest_dir.join("src/bp_o1_dispatch.rs"))
        .expect("read bp_o1_dispatch.rs");
    let bp_prod = &bp_src[..bp_src.find("#[cfg(test)]").unwrap_or(bp_src.len())];
    for forbidden in [
        "fn emit_bytes(",
        "fn emit_u8(",
        "emit_bytes(&[",
        "patch_rel32",
        "struct BranchPatch",
        "Ok([0xE8,",
    ] {
        assert!(
            !bp_prod.contains(forbidden),
            "bp_o1_dispatch.rs production code must contain ZERO `{forbidden}`"
        );
    }

    // 4. emit_kernels.rs: zero static machine-code byte template arrays in production code
    let ek_src = std::fs::read_to_string(manifest_dir.join("src/emit_kernels.rs"))
        .expect("read emit_kernels.rs");
    let ek_prod = &ek_src[..ek_src.find("#[cfg(test)]").unwrap_or(ek_src.len())];
    for forbidden in [
        "const FNV1A_SEG",
        "const RFC1071_CKSUM_BYTES",
        "const BYTES_EQ_AVX512_BYTES",
        "extend_from_slice(&[",
    ] {
        assert!(
            !ek_prod.contains(forbidden),
            "emit_kernels.rs production code must contain ZERO `{forbidden}`"
        );
    }

    // 5. unikernel.rs: zero static VirtIO x86 machine-code byte arrays in production code
    let uni_src = std::fs::read_to_string(manifest_dir.join("src/unikernel.rs"))
        .expect("read unikernel.rs");
    let uni_prod = &uni_src[..uni_src.find("#[cfg(test)]").unwrap_or(uni_src.len())];
    for forbidden in [
        "CANONICAL_VIRTIO_RX_CONSUME_BYTES",
        "CANONICAL_VIRTIO_RX_RECYCLE_BYTES",
        "CANONICAL_VIRTIO_TX_RECLAIM_BYTES",
        "CANONICAL_VIRTIO_TX_SUBMIT_BYTES",
    ] {
        assert!(
            !uni_prod.contains(forbidden),
            "unikernel.rs production code must contain ZERO static raw array `{forbidden}`"
        );
    }

    // 6. package_so.rs: zero raw x86 emit_bytes / extend_from_slice(&[0x..]) in production code
    let pkg_src = std::fs::read_to_string(manifest_dir.join("src/package_so.rs"))
        .expect("read package_so.rs");
    let pkg_prod = &pkg_src[..pkg_src.find("#[cfg(test)]").unwrap_or(pkg_src.len())];
    for forbidden in ["emit_bytes(", "extend_from_slice(&[0x"] {
        assert!(
            !pkg_prod.contains(forbidden),
            "package_so.rs production code must contain ZERO `{forbidden}`"
        );
    }

    // 7. Re-assert the 6 Step-7A emitters remain raw-free
    for (rel, forbiddens) in [
        (
            "src/store_world_regalloc.rs",
            &["patch_rel32", "linked_text_bytes.extend_from_slice"][..],
        ),
        (
            "src/store_world_superopt.rs",
            &["fn emit_rex(", "fn emit_vex256(", "struct SuperoptCodeStream", "patch_rel32"][..],
        ),
        (
            "src/store_world_emit.rs",
            &["fn patch_rel32(", "linked_text_bytes.extend_from_slice("][..],
        ),
        (
            "src/nssa_call_emit.rs",
            &["fn patch_rel32(", "linked_text_bytes.extend_from_slice("][..],
        ),
        (
            "src/avx2_emit.rs",
            &["AVX2_TEMPLATE_BASE", "AVX512_SEG0", "RESP_INDEX_AVX512_TEMPLATE_BASE"][..],
        ),
        (
            "src/literal_find_avx2.rs",
            &["LITERAL_FIND_AVX2_TEXT: [u8;"][..],
        ),
    ] {
        let src = std::fs::read_to_string(manifest_dir.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let prod = &src[..src.find("#[cfg(test)]").unwrap_or(src.len())];
        for forbidden in forbiddens {
            assert!(
                !prod.contains(forbidden),
                "{rel} production code must contain ZERO `{forbidden}`"
            );
        }
    }

    // 8. pure_noble_os/ submodules: zero raw x86-64 a.emit(&[...]) / emit_u* emitter sites
    for rel in [
        "src/pure_noble_os/asm_bridge.rs",
        "src/pure_noble_os/asm_nos.rs",
        "src/pure_noble_os/asm_r5_hw.rs",
        "src/pure_noble_os/uefi_pe.rs",
        "src/pure_noble_os/composed_root.rs",
        "src/pure_noble_os/r5_composed.rs",
    ] {
        let src = std::fs::read_to_string(manifest_dir.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        for forbidden in [
            "fn emit(",
            "fn emit_u16(",
            "fn emit_u32(",
            "fn emit_u64(",
            "fn emit_i32(",
            "a.emit(&[",
            "a.emit_u16(",
            "a.emit_u32(",
            "a.emit_u64(",
            "a.emit_i32(",
        ] {
            assert!(
                !src.contains(forbidden),
                "{rel} must contain ZERO raw x86 emitter `{forbidden}`"
            );
        }
    }
}

#[test]
fn lap_os_bridge_bidirectional_roundtrip_and_refusals() {
    use noble_lower::x86_typed::{
        decode_one_os_bridge, decode_stream_os_bridge, BridgeCond, BridgeMem, CtrlReg, DataSegReg,
        HighByteReg, OsBridgeInst, PortIoWidth, StringOp, WordWidth, ZxSrcWidth,
    };

    let mems = [
        BridgeMem::BaseDisp {
            base: Gpr::Rsi,
            disp: DispKind::Zero,
        },
        BridgeMem::BaseDisp {
            base: Gpr::Rbp,
            disp: DispKind::Disp8(0),
        },
        BridgeMem::BaseDisp {
            base: Gpr::Rsp,
            disp: DispKind::Disp8(0x28),
        },
        BridgeMem::BaseDisp {
            base: Gpr::R12,
            disp: DispKind::Disp32(0x1000),
        },
        BridgeMem::Sib {
            base: Gpr::R8,
            idx: Gpr::Rdx,
            scale: SibScale::Scale8,
            disp: DispKind::Zero,
        },
        BridgeMem::Sib {
            base: Gpr::Rbp,
            idx: Gpr::Rcx,
            scale: SibScale::Scale8,
            disp: DispKind::Disp8(0x60),
        },
        BridgeMem::Sib {
            base: Gpr::Rsi,
            idx: Gpr::R8,
            scale: SibScale::Scale2,
            disp: DispKind::Disp8(4),
        },
        BridgeMem::RipRel { disp32: 0x1234 },
        BridgeMem::Abs32 { disp32: 0x0021_9000 },
    ];

    let mut corpus = vec![
        OsBridgeInst::Cli,
        OsBridgeInst::Sti,
        OsBridgeInst::Cld,
        OsBridgeInst::Hlt,
        OsBridgeInst::Pause,
        OsBridgeInst::Lfence,
        OsBridgeInst::Mfence,
        OsBridgeInst::Sfence,
        OsBridgeInst::Iretq,
        OsBridgeInst::Rdmsr,
        OsBridgeInst::Wrmsr,
        OsBridgeInst::Ret,
        OsBridgeInst::InDx { is_32: false },
        OsBridgeInst::InDx { is_32: true },
        OsBridgeInst::OutDx {
            width: PortIoWidth::U8,
        },
        OsBridgeInst::OutDx {
            width: PortIoWidth::U16,
        },
        OsBridgeInst::OutDx {
            width: PortIoWidth::U32,
        },
        OsBridgeInst::OutImm8Al { port: 0x20 },
        OsBridgeInst::PushImm8(0x10),
        OsBridgeInst::PushImm8(-13),
        OsBridgeInst::MovImm32S {
            dst: Gpr::Rax,
            imm32: -98,
        },
        OsBridgeInst::MovImm64 {
            dst: Gpr::Rdx,
            imm64: 0x4e4f_424c_4535_5235,
        },
        OsBridgeInst::XchgAcc {
            is_64: false,
            reg: Gpr::Rdx,
        },
        OsBridgeInst::XchgAcc {
            is_64: true,
            reg: Gpr::Rdi,
        },
        OsBridgeInst::Cmovcc64 {
            cc: CondCode::Ugt,
            dst: Gpr::Rcx,
            src: Gpr::Rax,
        },
        OsBridgeInst::SetccReg8 {
            cc: CondCode::Uge,
            dst: Gpr::Rbx,
        },
        OsBridgeInst::SetccReg8 {
            cc: CondCode::Eq,
            dst: Gpr::Rsi,
        },
        OsBridgeInst::Adc16RI8 {
            dst: Gpr::Rdx,
            imm8: 0,
        },
        OsBridgeInst::CmpAlImm8(b'\n'),
        OsBridgeInst::CmpAxImm16(0x1af4),
        OsBridgeInst::CmpEaxImm32(0x1111_1234),
        OsBridgeInst::CmpRaxImm32(0x0022_5000),
        OsBridgeInst::TestAlImm8(0x01),
        OsBridgeInst::TestR8Imm8 {
            lhs: Gpr::Rcx,
            imm8: 0x01,
        },
        OsBridgeInst::TestRI32 {
            is_64: true,
            lhs: Gpr::Rcx,
            imm32: 0xfff,
        },
        OsBridgeInst::Shift8Imm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rax,
            shamt: 4,
        },
        OsBridgeInst::ShiftImm8 {
            is_64: false,
            op: ShiftOp::Shl,
            dst: Gpr::R13,
            shamt: 6,
        },
        OsBridgeInst::ShiftImm8 {
            is_64: true,
            op: ShiftOp::Shr,
            dst: Gpr::Rax,
            shamt: 32,
        },
        OsBridgeInst::Shift64One {
            op: ShiftOp::Shl,
            dst: Gpr::Rcx,
        },
        OsBridgeInst::Shift64Cl {
            op: ShiftOp::Shr,
            dst: Gpr::Rdx,
        },
        OsBridgeInst::IncReg {
            is_64: false,
            reg: Gpr::R12,
        },
        OsBridgeInst::IncReg {
            is_64: true,
            reg: Gpr::Rsi,
        },
        OsBridgeInst::DecReg {
            is_64: false,
            reg: Gpr::Rcx,
        },
        OsBridgeInst::DecReg {
            is_64: true,
            reg: Gpr::Rcx,
        },
        OsBridgeInst::Neg64(Gpr::Rax),
        OsBridgeInst::Not16(Gpr::Rdx),
        OsBridgeInst::Div64(Gpr::R8),
        OsBridgeInst::Bt32RR {
            dst: Gpr::Rcx,
            bit: Gpr::Rax,
        },
        OsBridgeInst::Bsf32RR {
            dst: Gpr::Rcx,
            src: Gpr::Rax,
        },
        OsBridgeInst::Bts64Imm8 {
            dst: Gpr::Rax,
            bit: 63,
        },
        OsBridgeInst::JmpRel8 { rel8: -16 },
        OsBridgeInst::JmpRel32 { rel32: 0x400 },
        OsBridgeInst::LoopRel8 { rel8: -8 },
        OsBridgeInst::JrcxzRel8 { rel8: 12 },
        OsBridgeInst::CallRel32 { rel32: -0x200 },
        OsBridgeInst::CallReg64(Gpr::Rax),
    ];

    for cr in CtrlReg::ALL {
        corpus.push(OsBridgeInst::MovFromCr { dst: Gpr::Rax, cr });
        corpus.push(OsBridgeInst::MovToCr { cr, src: Gpr::Rax });
    }
    for seg in DataSegReg::ALL {
        corpus.push(OsBridgeInst::MovSegFromReg { seg, src: Gpr::Rax });
    }
    for hi in HighByteReg::ALL {
        corpus.push(OsBridgeInst::MovHigh8Imm { dst: hi, imm8: 0x40 });
        corpus.push(OsBridgeInst::XchgHighLow8(hi));
    }
    for cc in BridgeCond::ALL {
        corpus.push(OsBridgeInst::JccRel8 { cc, rel8: -4 });
        corpus.push(OsBridgeInst::JccRel32 { cc, rel32: 0x100 });
    }
    for op in AluOp::ALL {
        corpus.push(OsBridgeInst::AluAlImm8 { op, imm8: 0x10 });
        corpus.push(OsBridgeInst::AluAxImm16 { op, imm16: 0x1000 });
        corpus.push(OsBridgeInst::AluEaxImm32 { op, imm32: 0x900 });
        corpus.push(OsBridgeInst::AluRaxImm32 {
            op,
            imm32: -0x20_0000,
        });
        corpus.push(OsBridgeInst::AluR8Imm8 {
            op,
            dst: Gpr::R9,
            imm8: 9,
        });
        corpus.push(OsBridgeInst::AluR16Imm16 {
            op,
            dst: Gpr::R12,
            imm16: 0x800,
        });
        for width in [WordWidth::W16, WordWidth::W32, WordWidth::W64] {
            corpus.push(OsBridgeInst::AluRR {
                width,
                op,
                dst: Gpr::Rbx,
                src: Gpr::Rax,
            });
            corpus.push(OsBridgeInst::AluRI8 {
                width,
                op,
                dst: Gpr::Rax,
                imm8: 3,
            });
        }
        corpus.push(OsBridgeInst::AluRI32 {
            is_64: true,
            op,
            dst: Gpr::Rdi,
            imm32: 0x1000,
        });
    }
    for rep in [false, true] {
        for sop in [StringOp::Movs, StringOp::Stos, StringOp::Lods, StringOp::Cmps] {
            for width in [MemWidth::U8, MemWidth::U16, MemWidth::U32, MemWidth::U64] {
                corpus.push(OsBridgeInst::StringInst {
                    rep,
                    op: sop,
                    width,
                });
            }
        }
    }
    for mem in mems {
        for width in [MemWidth::U8, MemWidth::U16, MemWidth::U32, MemWidth::U64] {
            corpus.push(OsBridgeInst::LoadMem {
                width,
                dst: Gpr::Rcx,
                mem,
            });
            corpus.push(OsBridgeInst::StoreMem {
                width,
                mem,
                src: Gpr::Rax,
            });
        }
        corpus.push(OsBridgeInst::LoadMemZx32 {
            width: ZxSrcWidth::U8,
            dst: Gpr::Rax,
            mem,
        });
        corpus.push(OsBridgeInst::LoadMemZx32 {
            width: ZxSrcWidth::U16,
            dst: Gpr::Rcx,
            mem,
        });
        corpus.push(OsBridgeInst::StoreMemImm8 { mem, imm8: 1 });
        corpus.push(OsBridgeInst::StoreMemImm16 { mem, imm16: 16 });
        corpus.push(OsBridgeInst::StoreMemImm32 { mem, imm32: 0x10005 });
        corpus.push(OsBridgeInst::StoreMemImm64S { mem, imm32: 0x219000 });
        corpus.push(OsBridgeInst::Lea {
            is_64: true,
            dst: Gpr::R14,
            mem,
        });
        corpus.push(OsBridgeInst::LidtMem { mem });
        corpus.push(OsBridgeInst::InvlpgMem { mem });
        corpus.push(OsBridgeInst::CallMem64 { mem });
        corpus.push(OsBridgeInst::IncMem8 { mem });
        corpus.push(OsBridgeInst::IncMem64 { mem });
        corpus.push(OsBridgeInst::Imul64RegMem { dst: Gpr::Rax, mem });
        corpus.push(OsBridgeInst::Alu64RegMem {
            op: AluOp::Add,
            dst: Gpr::Rax,
            mem,
        });
        corpus.push(OsBridgeInst::Alu64MemReg {
            op: AluOp::Bor,
            mem,
            src: Gpr::Rax,
        });
        corpus.push(OsBridgeInst::CmpMem8Imm8 { mem, imm8: 1 });
        corpus.push(OsBridgeInst::CmpMem16Imm16 { mem, imm16: 0x1092 });
        corpus.push(OsBridgeInst::CmpMemImm8 {
            is_64: true,
            mem,
            imm8: 0,
        });
        corpus.push(OsBridgeInst::CmpMemImm32 {
            is_64: false,
            mem,
            imm32: 0x100,
        });
        corpus.push(OsBridgeInst::TestMem8Imm8 { mem, imm8: 1 });
        corpus.push(OsBridgeInst::TestMem32Imm32 { mem, imm32: 1 });
    }

    // Exact structural roundtrip on every corpus instruction + full stream
    let mut stream = Vec::new();
    for inst in &corpus {
        let bytes = inst
            .encode_to_vec()
            .unwrap_or_else(|e| panic!("encode failed for {inst:?}: {e}"));
        let (decoded, consumed) = decode_one_os_bridge(&bytes)
            .unwrap_or_else(|e| panic!("decode failed for {inst:?} ({bytes:02x?}): {e}"));
        assert_eq!(consumed, bytes.len());
        assert_eq!(
            decoded, *inst,
            "OsBridgeInst structural roundtrip mismatch for {inst:?}"
        );
        stream.extend_from_slice(&bytes);
    }
    let decoded_stream = decode_stream_os_bridge(&stream).expect("decode full OsBridgeInst stream");
    assert_eq!(decoded_stream, corpus);

    // Fail-closed refusals (encode)
    assert!(OsBridgeInst::XchgAcc {
        is_64: false,
        reg: Gpr::Rax
    }
    .encode_to_vec()
    .is_err());
    assert!(OsBridgeInst::Shift8Imm8 {
        op: ShiftOp::Shl,
        dst: Gpr::Rax,
        shamt: 8
    }
    .encode_to_vec()
    .is_err());
    assert!(OsBridgeInst::ShiftImm8 {
        is_64: false,
        op: ShiftOp::Shr,
        dst: Gpr::Rax,
        shamt: 32
    }
    .encode_to_vec()
    .is_err());
    assert!(OsBridgeInst::Bts64Imm8 {
        dst: Gpr::Rax,
        bit: 64
    }
    .encode_to_vec()
    .is_err());
    assert!(OsBridgeInst::LoadMem {
        width: MemWidth::U64,
        dst: Gpr::Rax,
        mem: BridgeMem::BaseDisp {
            base: Gpr::Rbp,
            disp: DispKind::Zero
        }
    }
    .encode_to_vec()
    .is_err());
    assert!(OsBridgeInst::LoadMem {
        width: MemWidth::U64,
        dst: Gpr::Rax,
        mem: BridgeMem::Sib {
            base: Gpr::Rsi,
            idx: Gpr::Rsp,
            scale: SibScale::Scale1,
            disp: DispKind::Zero
        }
    }
    .encode_to_vec()
    .is_err());

    // Fail-closed refusals (decode)
    assert!(decode_one_os_bridge(&[]).is_err());
    assert!(decode_one_os_bridge(&[0x8e, 0xc8]).is_err()); // mov cs, eax forbidden
    assert!(decode_one_os_bridge(&[0x48, 0x0f, 0xba, 0xe8, 64]).is_err()); // bts bit > 63
    assert!(decode_one_os_bridge(&[0x90]).is_err()); // xchg eax, eax not allowed as XchgAcc
}
