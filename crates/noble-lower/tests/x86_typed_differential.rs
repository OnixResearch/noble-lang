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

use noble_lower::x86_typed::{
    assemble_linked_text, encode_stream, pad_int3_to, AluOp, AsmProgram, BranchRelaxPolicy,
    CallSiteId, CondCode, DispKind, Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp, SpillDisp,
    SubWidth, X86EncodeError,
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

fn ensure_diff_oleans(lean_bin: &Path, proof_dir: &Path) -> PathBuf {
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
    let typed_src =
        std::fs::read_to_string(manifest_dir.join("src/x86_typed.rs")).expect("read x86_typed.rs");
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
}
