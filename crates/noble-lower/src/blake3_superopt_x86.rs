#![forbid(unsafe_code)]
//! Superoptimized x86-64 Native BLAKE3 7-Round Compression Kernel (`blake3_superopt_x86`).
//!
//! Untrusted code generator in `noble-lower` emitting a fully unrolled 7-round scalar x86-64
//! machine-code implementation of `noble_blake3_compress` under the exact 4-argument System V
//! AMD64 StoreWorld ABI:
//!
//! ```c
//! int64_t noble_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);
//! ```
//!
//! - `ctx[0..32)`  : `cv[0..7]` (`8 × u32` little-endian chaining value)
//! - `ctx[32..40)` : `counter` (`u64` little-endian: `t0` at `ctx[32..36)`, `t1` at `ctx[36..40)`)
//! - `ctx[40..44)` : `block_len` (`u32` little-endian)
//! - `ctx[44..48)` : `flags` (`u32` little-endian)
//! - `io[0..64)`   : `block[0..15]` (`16 × u32` little-endian input block, read-only)
//! - `io[64..128)` : `out[0..15]` (`16 × u32` little-endian output words)
//! - `op = 1`      : writes 64-byte `out[0..15]` to `io[64..128)`, returns `64`
//! - `op = 2`      : writes 32-byte `out[0..7]`  to `io[64..96)`,  returns `32`
//! - other `op`    : returns `-44` with ZERO memory or stack mutation
//!
//! ## Microarchitectural Design (Baseline `x86_64`, Zero SIMD Transitions)
//! - **14-GPR State Allocation + 2-Word Symmetric Swap:** Holds 14 of the 16 BLAKE3 state words
//!   in GPRs (`eax..edx`, `r8d..r15d`, `ebp`, `edi`) while keeping `rsi = io` and `rsp = stack`.
//!   Only 2 state words (`v14, v15` <-> `v8, v12`) are swapped through 4 stack dwords per round
//!   with 12+ cycles of distance between store and reload (zero store-to-load forwarding stalls).
//! - **Zero Message Permutation Instructions:** All 7 rounds index `block[0..15]` statically via
//!   3-byte `add r32, [rsi + disp8]` directly from `io[0..64)`.
//! - **Off-Critical-Path Pre-Additions & 1×3 / 2×2 Interleaving:** Every `my` and next-half-round
//!   `mx` addition is hoisted off the 12-cycle `a -> d -> c -> b` dependency chain, saturating
//!   wide out-of-order integer ALU pipelines (~204 core cycles/block).
//! - **Clean 88-Byte Stack Frame (`96 B` peak stack incl. return address):** 6 callee-saved pushes
//!   (`rbx, rbp, r12, r13, r14, r15`) + 40-byte local frame, 16-byte aligned, pure PIC, zero
//!   `.rodata`, zero relocations.
//!
//! Independently certified down to exact machine bytes in
//! `verification/gpu-lower/proofs/NobleBlake3SuperoptByteProof.lean`.

use crate::nssa_call_emit::package_linked_pic_elf64_so;
use noble_ssa::nssa_call_ir::CallError;

/// Canonical exported symbol name.
pub const BLAKE3_SUPEROPT_SYMBOL: &str = "noble_blake3_compress";

/// Peak stack usage in bytes including the 8-byte `call` return address (`8 + 48 + 40 = 96`).
pub const BLAKE3_SUPEROPT_PEAK_STACK_BYTES: usize = 96;

/// Local frame size subtracted from `rsp` after saving the 6 callee-saved GPRs (`40` bytes).
pub const BLAKE3_SUPEROPT_LOCAL_FRAME_BYTES: u8 = 40;

/// Total frame below `rsp0` (`48 + 40 = 88` bytes).
pub const BLAKE3_SUPEROPT_FRAME_BYTES: usize = 88;

/// Official BLAKE3 IV constants (`iv[0..8]`).
pub const BLAKE3_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// Precomputed 7-round BLAKE3 message schedule word indices (`0..16`).
pub const BLAKE3_MSG_SCHEDULE: [[u8; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

/// Architectural x86-64 general-purpose registers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gpr {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

impl Gpr {
    const fn enc(self) -> u8 {
        match self {
            Gpr::Rax => 0,
            Gpr::Rcx => 1,
            Gpr::Rdx => 2,
            Gpr::Rbx => 3,
            Gpr::Rsp => 4,
            Gpr::Rbp => 5,
            Gpr::Rsi => 6,
            Gpr::Rdi => 7,
            Gpr::R8 => 8,
            Gpr::R9 => 9,
            Gpr::R10 => 10,
            Gpr::R11 => 11,
            Gpr::R12 => 12,
            Gpr::R13 => 13,
            Gpr::R14 => 14,
            Gpr::R15 => 15,
        }
    }

    const fn low3(self) -> u8 {
        self.enc() & 7
    }

    const fn is_ext(self) -> bool {
        self.enc() >= 8
    }
}

/// Memory base registers used by `blake3_superopt_x86` (exhaustive closed enum).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemBase {
    Rcx,
    Rsp,
    Rsi,
    Rdi,
}

impl MemBase {
    const fn as_gpr(self) -> Gpr {
        match self {
            MemBase::Rcx => Gpr::Rcx,
            MemBase::Rsp => Gpr::Rsp,
            MemBase::Rsi => Gpr::Rsi,
            MemBase::Rdi => Gpr::Rdi,
        }
    }
}

/// Exact minimal x86-64 instruction subset used by `noble_blake3_compress`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum B3SuperoptInst {
    /// `lea r64, [base + disp8]` (base ∈ {Rdx}).
    Lea64Disp8 { dst: Gpr, base: Gpr, disp: i8 },
    /// `cmp r64, imm8` (sign-extended imm8).
    Cmp64RI8 { dst: Gpr, imm: i8 },
    /// `ja rel32` (unsigned >).
    JaRel32 { rel: i32 },
    /// `jne rel8`.
    JneRel8 { rel: i8 },
    /// `push r64`.
    Push64(Gpr),
    /// `pop r64`.
    Pop64(Gpr),
    /// `sub rsp, imm8`.
    SubRspI8(u8),
    /// `add rsp, imm8`.
    AddRspI8(u8),
    /// `mov [rsp + disp8], r64`.
    Mov64StoreRsp { disp: i8, src: Gpr },
    /// `mov r64, [rsp + disp8]`.
    Mov64LoadRsp { dst: Gpr, disp: i8 },
    /// `mov r32, [base + disp8]` (zero-extending to 64-bit).
    Mov32Load { dst: Gpr, base: MemBase, disp: i8 },
    /// `mov [base + disp8], r32`.
    Mov32Store { base: MemBase, disp: i8, src: Gpr },
    /// `mov r32, imm32` (zero-extending to 64-bit).
    Mov32Imm { dst: Gpr, imm: u32 },
    /// `mov r64, imm32` (sign-extended imm32).
    Mov64ImmSext { dst: Gpr, imm: i32 },
    /// `add r32, r32` (zero-extending to 64-bit).
    Add32RR { dst: Gpr, src: Gpr },
    /// `add r32, [rsi + disp8]` (zero-extending to 64-bit).
    Add32RsiMem { dst: Gpr, disp: i8 },
    /// `xor r32, r32` (zero-extending to 64-bit).
    Xor32RR { dst: Gpr, src: Gpr },
    /// `xor r32, [base + disp8]` (zero-extending to 64-bit).
    Xor32Mem { dst: Gpr, base: MemBase, disp: i8 },
    /// `ror r32, imm8` (zero-extending to 64-bit).
    Ror32RI8 { dst: Gpr, imm: u8 },
    /// `ret`.
    Ret,
}

const fn rex_byte(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

const fn modrm(md: u8, reg: u8, rm: u8) -> u8 {
    ((md & 3) << 6) | ((reg & 7) << 3) | (rm & 7)
}

fn push_mem_disp8(out: &mut Vec<u8>, rex_w: bool, op: u8, reg: Gpr, base: MemBase, disp: i8) {
    let base_gpr = base.as_gpr();
    if rex_w || reg.is_ext() || base_gpr.is_ext() {
        out.push(rex_byte(rex_w, reg.is_ext(), false, base_gpr.is_ext()));
    }
    out.push(op);
    out.push(modrm(1, reg.low3(), base_gpr.low3()));
    if matches!(base, MemBase::Rsp) {
        out.push(0x24); // SIB: scale=1, index=none (4), base=rsp (4)
    }
    out.push(disp as u8);
}

/// Encode a single instruction into exact Intel SDM x86-64 machine bytes.
pub fn encode_inst(inst: B3SuperoptInst, out: &mut Vec<u8>) {
    match inst {
        B3SuperoptInst::Lea64Disp8 { dst, base, disp } => {
            out.push(rex_byte(true, dst.is_ext(), false, base.is_ext()));
            out.push(0x8D);
            out.push(modrm(1, dst.low3(), base.low3()));
            out.push(disp as u8);
        }
        B3SuperoptInst::Cmp64RI8 { dst, imm } => {
            out.push(rex_byte(true, false, false, dst.is_ext()));
            out.push(0x83);
            out.push(modrm(3, 7, dst.low3()));
            out.push(imm as u8);
        }
        B3SuperoptInst::JaRel32 { rel } => {
            out.push(0x0F);
            out.push(0x87);
            out.extend_from_slice(&rel.to_le_bytes());
        }
        B3SuperoptInst::JneRel8 { rel } => {
            out.push(0x75);
            out.push(rel as u8);
        }
        B3SuperoptInst::Push64(reg) => {
            if reg.is_ext() {
                out.push(0x41);
            }
            out.push(0x50 + reg.low3());
        }
        B3SuperoptInst::Pop64(reg) => {
            if reg.is_ext() {
                out.push(0x41);
            }
            out.push(0x58 + reg.low3());
        }
        B3SuperoptInst::SubRspI8(imm) => {
            out.extend_from_slice(&[0x48, 0x83, 0xEC, imm]);
        }
        B3SuperoptInst::AddRspI8(imm) => {
            out.extend_from_slice(&[0x48, 0x83, 0xC4, imm]);
        }
        B3SuperoptInst::Mov64StoreRsp { disp, src } => {
            push_mem_disp8(out, true, 0x89, src, MemBase::Rsp, disp);
        }
        B3SuperoptInst::Mov64LoadRsp { dst, disp } => {
            push_mem_disp8(out, true, 0x8B, dst, MemBase::Rsp, disp);
        }
        B3SuperoptInst::Mov32Load { dst, base, disp } => {
            push_mem_disp8(out, false, 0x8B, dst, base, disp);
        }
        B3SuperoptInst::Mov32Store { base, disp, src } => {
            push_mem_disp8(out, false, 0x89, src, base, disp);
        }
        B3SuperoptInst::Mov32Imm { dst, imm } => {
            if dst.is_ext() {
                out.push(0x41);
            }
            out.push(0xB8 + dst.low3());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        B3SuperoptInst::Mov64ImmSext { dst, imm } => {
            out.push(rex_byte(true, false, false, dst.is_ext()));
            out.push(0xC7);
            out.push(modrm(3, 0, dst.low3()));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        B3SuperoptInst::Add32RR { dst, src } => {
            if src.is_ext() || dst.is_ext() {
                out.push(rex_byte(false, src.is_ext(), false, dst.is_ext()));
            }
            out.push(0x01);
            out.push(modrm(3, src.low3(), dst.low3()));
        }
        B3SuperoptInst::Add32RsiMem { dst, disp } => {
            push_mem_disp8(out, false, 0x03, dst, MemBase::Rsi, disp);
        }
        B3SuperoptInst::Xor32RR { dst, src } => {
            if src.is_ext() || dst.is_ext() {
                out.push(rex_byte(false, src.is_ext(), false, dst.is_ext()));
            }
            out.push(0x31);
            out.push(modrm(3, src.low3(), dst.low3()));
        }
        B3SuperoptInst::Xor32Mem { dst, base, disp } => {
            push_mem_disp8(out, false, 0x33, dst, base, disp);
        }
        B3SuperoptInst::Ror32RI8 { dst, imm } => {
            if dst.is_ext() {
                out.push(0x41);
            }
            out.push(0xC1);
            out.push(modrm(3, 1, dst.low3()));
            out.push(imm);
        }
        B3SuperoptInst::Ret => {
            out.push(0xC3);
        }
    }
}

fn encode_slice(insts: &[B3SuperoptInst]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insts.len() * 4);
    for &inst in insts {
        encode_inst(inst, &mut out);
    }
    out
}

/// 14-GPR state map:
/// - `v0..v3`  -> `eax, ebx, ecx, edx`
/// - `v4..v7`  -> `r8d, r9d, r10d, r11d`
/// - `v8..v11` -> `r12d, r13d, r14d, r15d` (`r12d` swaps with `v14` at `[rsp+0]`/`[rsp+8]`)
/// - `v12,v13` -> `ebp, edi`              (`ebp`  swaps with `v15` at `[rsp+4]`/`[rsp+12]`)
const REG_STATE: [Gpr; 14] = [
    Gpr::Rax,
    Gpr::Rbx,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
    Gpr::Rbp,
    Gpr::Rdi,
];

#[derive(Clone, Copy)]
struct GSpec {
    a: Gpr,
    b: Gpr,
    c: Gpr,
    d: Gpr,
    iy: u8,
    next_ix: Option<u8>,
}

fn emit_interleaved_g(gs: &[GSpec], out: &mut Vec<B3SuperoptInst>) {
    for g in gs {
        out.push(B3SuperoptInst::Add32RR { dst: g.a, src: g.b });
    }
    for g in gs {
        out.push(B3SuperoptInst::Xor32RR { dst: g.d, src: g.a });
    }
    for g in gs {
        out.push(B3SuperoptInst::Ror32RI8 { dst: g.d, imm: 16 });
    }
    for g in gs {
        out.push(B3SuperoptInst::Add32RsiMem {
            dst: g.a,
            disp: (g.iy * 4) as i8,
        });
    }
    for g in gs {
        out.push(B3SuperoptInst::Add32RR { dst: g.c, src: g.d });
    }
    for g in gs {
        out.push(B3SuperoptInst::Xor32RR { dst: g.b, src: g.c });
    }
    for g in gs {
        out.push(B3SuperoptInst::Ror32RI8 { dst: g.b, imm: 12 });
    }
    for g in gs {
        out.push(B3SuperoptInst::Add32RR { dst: g.a, src: g.b });
    }
    for g in gs {
        out.push(B3SuperoptInst::Xor32RR { dst: g.d, src: g.a });
    }
    for g in gs {
        out.push(B3SuperoptInst::Ror32RI8 { dst: g.d, imm: 8 });
    }
    for g in gs {
        if let Some(nix) = g.next_ix {
            out.push(B3SuperoptInst::Add32RsiMem {
                dst: g.a,
                disp: (nix * 4) as i8,
            });
        }
    }
    for g in gs {
        out.push(B3SuperoptInst::Add32RR { dst: g.c, src: g.d });
    }
    for g in gs {
        out.push(B3SuperoptInst::Xor32RR { dst: g.b, src: g.c });
    }
    for g in gs {
        out.push(B3SuperoptInst::Ror32RI8 { dst: g.b, imm: 7 });
    }
}

/// Build the instruction list for one full BLAKE3 round `r ∈ 0..7`.
pub fn build_round_insts(round: usize) -> Vec<B3SuperoptInst> {
    assert!(round < 7, "BLAKE3 round must be 0..7");
    let m = BLAKE3_MSG_SCHEDULE[round];
    let mn = if round < 6 {
        Some(BLAKE3_MSG_SCHEDULE[round + 1])
    } else {
        None
    };
    let r = REG_STATE;
    let mut insts = Vec::with_capacity(124);

    // Column 0: (v0, v4, v8, v12), iy = m[1], next_ix (Diag 0) = m[8]
    emit_interleaved_g(
        &[GSpec {
            a: r[0],
            b: r[4],
            c: r[8],
            d: r[12],
            iy: m[1],
            next_ix: Some(m[8]),
        }],
        &mut insts,
    );

    // Swap A: spill (v8, v12) -> [rsp+8], [rsp+12]; reload (v14, v15) <- [rsp+0], [rsp+4]
    insts.push(B3SuperoptInst::Mov32Store {
        base: MemBase::Rsp,
        disp: 8,
        src: r[8],
    });
    insts.push(B3SuperoptInst::Mov32Store {
        base: MemBase::Rsp,
        disp: 12,
        src: r[12],
    });
    insts.push(B3SuperoptInst::Mov32Load {
        dst: r[8],
        base: MemBase::Rsp,
        disp: 0,
    });
    insts.push(B3SuperoptInst::Mov32Load {
        dst: r[12],
        base: MemBase::Rsp,
        disp: 4,
    });

    // Columns 1, 2, 3 (3-way interleaved)
    emit_interleaved_g(
        &[
            GSpec {
                a: r[1],
                b: r[5],
                c: r[9],
                d: r[13],
                iy: m[3],
                next_ix: Some(m[10]),
            },
            GSpec {
                a: r[2],
                b: r[6],
                c: r[10],
                d: r[8], // holds v14
                iy: m[5],
                next_ix: Some(m[12]),
            },
            GSpec {
                a: r[3],
                b: r[7],
                c: r[11],
                d: r[12], // holds v15
                iy: m[7],
                next_ix: Some(m[14]),
            },
        ],
        &mut insts,
    );

    // Diagonals 0 and 3 (2-way interleaved; both use v14, v15 currently in registers)
    emit_interleaved_g(
        &[
            GSpec {
                a: r[0],
                b: r[5],
                c: r[10],
                d: r[12], // holds v15
                iy: m[9],
                next_ix: mn.map(|n| n[0]),
            },
            GSpec {
                a: r[3],
                b: r[4],
                c: r[9],
                d: r[8], // holds v14
                iy: m[15],
                next_ix: mn.map(|n| n[6]),
            },
        ],
        &mut insts,
    );

    // Swap B: spill (v14, v15) -> [rsp+0], [rsp+4]; reload (v8, v12) <- [rsp+8], [rsp+12]
    insts.push(B3SuperoptInst::Mov32Store {
        base: MemBase::Rsp,
        disp: 0,
        src: r[8],
    });
    insts.push(B3SuperoptInst::Mov32Store {
        base: MemBase::Rsp,
        disp: 4,
        src: r[12],
    });
    insts.push(B3SuperoptInst::Mov32Load {
        dst: r[8],
        base: MemBase::Rsp,
        disp: 8,
    });
    insts.push(B3SuperoptInst::Mov32Load {
        dst: r[12],
        base: MemBase::Rsp,
        disp: 12,
    });

    // Diagonals 1 and 2 (2-way interleaved; both use v8, v12 restored to registers)
    emit_interleaved_g(
        &[
            GSpec {
                a: r[1],
                b: r[6],
                c: r[11],
                d: r[12], // holds v12
                iy: m[11],
                next_ix: mn.map(|n| n[2]),
            },
            GSpec {
                a: r[2],
                b: r[7],
                c: r[8], // holds v8
                d: r[13],
                iy: m[13],
                next_ix: mn.map(|n| n[4]),
            },
        ],
        &mut insts,
    );

    insts
}

/// Build the epilogue instruction list (including `op=1`, `op=2`, and `.Lbad` exit).
pub fn build_epilogue_insts() -> (Vec<B3SuperoptInst>, usize) {
    let r = REG_STATE;

    // op == 1 tail (between `jne .Lop2` and `.Lop2`)
    let op1_tail: Vec<B3SuperoptInst> = vec![
        B3SuperoptInst::Mov64LoadRsp {
            dst: Gpr::Rcx,
            disp: 16,
        },
        B3SuperoptInst::Xor32Mem { dst: r[8], base: MemBase::Rcx, disp: 0 },
        B3SuperoptInst::Xor32Mem { dst: r[9], base: MemBase::Rcx, disp: 4 },
        B3SuperoptInst::Xor32Mem { dst: r[10], base: MemBase::Rcx, disp: 8 },
        B3SuperoptInst::Xor32Mem { dst: r[11], base: MemBase::Rcx, disp: 12 },
        B3SuperoptInst::Xor32Mem { dst: r[12], base: MemBase::Rcx, disp: 16 },
        B3SuperoptInst::Xor32Mem { dst: r[13], base: MemBase::Rcx, disp: 20 },
        B3SuperoptInst::Mov32Load { dst: Gpr::Rax, base: MemBase::Rsp, disp: 0 },
        B3SuperoptInst::Mov32Load { dst: Gpr::Rbx, base: MemBase::Rsp, disp: 4 },
        B3SuperoptInst::Xor32Mem { dst: Gpr::Rax, base: MemBase::Rcx, disp: 24 },
        B3SuperoptInst::Xor32Mem { dst: Gpr::Rbx, base: MemBase::Rcx, disp: 28 },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 96, src: r[8] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 100, src: r[9] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 104, src: r[10] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 108, src: r[11] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 112, src: r[12] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 116, src: r[13] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 120, src: Gpr::Rax },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 124, src: Gpr::Rbx },
        B3SuperoptInst::Mov32Imm { dst: Gpr::Rax, imm: 64 },
        B3SuperoptInst::AddRspI8(BLAKE3_SUPEROPT_LOCAL_FRAME_BYTES),
        B3SuperoptInst::Pop64(Gpr::R15),
        B3SuperoptInst::Pop64(Gpr::R14),
        B3SuperoptInst::Pop64(Gpr::R13),
        B3SuperoptInst::Pop64(Gpr::R12),
        B3SuperoptInst::Pop64(Gpr::Rbp),
        B3SuperoptInst::Pop64(Gpr::Rbx),
        B3SuperoptInst::Ret,
    ];
    let op1_tail_len = encode_slice(&op1_tail).len();
    assert!(op1_tail_len <= 127, "op1_tail must fit rel8");

    let mut insts: Vec<B3SuperoptInst> = vec![
        B3SuperoptInst::Xor32RR { dst: r[0], src: r[8] },
        B3SuperoptInst::Xor32RR { dst: r[1], src: r[9] },
        B3SuperoptInst::Xor32RR { dst: r[2], src: r[10] },
        B3SuperoptInst::Xor32RR { dst: r[3], src: r[11] },
        B3SuperoptInst::Xor32RR { dst: r[4], src: r[12] },
        B3SuperoptInst::Xor32RR { dst: r[5], src: r[13] },
        B3SuperoptInst::Xor32Mem { dst: r[6], base: MemBase::Rsp, disp: 0 },
        B3SuperoptInst::Xor32Mem { dst: r[7], base: MemBase::Rsp, disp: 4 },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 64, src: r[0] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 68, src: r[1] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 72, src: r[2] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 76, src: r[3] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 80, src: r[4] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 84, src: r[5] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 88, src: r[6] },
        B3SuperoptInst::Mov32Store { base: MemBase::Rsi, disp: 92, src: r[7] },
        B3SuperoptInst::Mov64LoadRsp { dst: Gpr::Rax, disp: 24 },
        B3SuperoptInst::Cmp64RI8 { dst: Gpr::Rax, imm: 1 },
        B3SuperoptInst::JneRel8 { rel: op1_tail_len as i8 },
    ];
    insts.extend(op1_tail);

    // .Lop2:
    insts.extend([
        B3SuperoptInst::Mov32Imm { dst: Gpr::Rax, imm: 32 },
        B3SuperoptInst::AddRspI8(BLAKE3_SUPEROPT_LOCAL_FRAME_BYTES),
        B3SuperoptInst::Pop64(Gpr::R15),
        B3SuperoptInst::Pop64(Gpr::R14),
        B3SuperoptInst::Pop64(Gpr::R13),
        B3SuperoptInst::Pop64(Gpr::R12),
        B3SuperoptInst::Pop64(Gpr::Rbp),
        B3SuperoptInst::Pop64(Gpr::Rbx),
        B3SuperoptInst::Ret,
    ]);

    let bad_offset_in_epilogue = encode_slice(&insts).len();

    // .Lbad:
    insts.extend([
        B3SuperoptInst::Mov64ImmSext { dst: Gpr::Rax, imm: -44 },
        B3SuperoptInst::Ret,
    ]);

    (insts, bad_offset_in_epilogue)
}

/// Build the prologue instruction list given `ja_rel32` (relative jump to `.Lbad`).
pub fn build_prologue_insts(ja_rel32: i32) -> Vec<B3SuperoptInst> {
    let r = REG_STATE;
    vec![
        B3SuperoptInst::Lea64Disp8 {
            dst: Gpr::Rax,
            base: Gpr::Rdx,
            disp: -1,
        },
        B3SuperoptInst::Cmp64RI8 {
            dst: Gpr::Rax,
            imm: 1,
        },
        B3SuperoptInst::JaRel32 { rel: ja_rel32 },
        B3SuperoptInst::Push64(Gpr::Rbx),
        B3SuperoptInst::Push64(Gpr::Rbp),
        B3SuperoptInst::Push64(Gpr::R12),
        B3SuperoptInst::Push64(Gpr::R13),
        B3SuperoptInst::Push64(Gpr::R14),
        B3SuperoptInst::Push64(Gpr::R15),
        B3SuperoptInst::SubRspI8(BLAKE3_SUPEROPT_LOCAL_FRAME_BYTES),
        B3SuperoptInst::Mov64StoreRsp {
            disp: 16,
            src: Gpr::Rdi,
        },
        B3SuperoptInst::Mov64StoreRsp {
            disp: 24,
            src: Gpr::Rdx,
        },
        B3SuperoptInst::Mov32Load {
            dst: Gpr::Rax,
            base: MemBase::Rdi,
            disp: 40,
        },
        B3SuperoptInst::Mov32Load {
            dst: Gpr::Rbx,
            base: MemBase::Rdi,
            disp: 44,
        },
        B3SuperoptInst::Mov32Store {
            base: MemBase::Rsp,
            disp: 0,
            src: Gpr::Rax,
        },
        B3SuperoptInst::Mov32Store {
            base: MemBase::Rsp,
            disp: 4,
            src: Gpr::Rbx,
        },
        B3SuperoptInst::Mov32Load { dst: r[0], base: MemBase::Rdi, disp: 0 },
        B3SuperoptInst::Mov32Load { dst: r[1], base: MemBase::Rdi, disp: 4 },
        B3SuperoptInst::Mov32Load { dst: r[2], base: MemBase::Rdi, disp: 8 },
        B3SuperoptInst::Mov32Load { dst: r[3], base: MemBase::Rdi, disp: 12 },
        B3SuperoptInst::Mov32Load { dst: r[4], base: MemBase::Rdi, disp: 16 },
        B3SuperoptInst::Mov32Load { dst: r[5], base: MemBase::Rdi, disp: 20 },
        B3SuperoptInst::Mov32Load { dst: r[6], base: MemBase::Rdi, disp: 24 },
        B3SuperoptInst::Mov32Load { dst: r[7], base: MemBase::Rdi, disp: 28 },
        B3SuperoptInst::Mov32Imm { dst: r[8], imm: BLAKE3_IV[0] },
        B3SuperoptInst::Mov32Imm { dst: r[9], imm: BLAKE3_IV[1] },
        B3SuperoptInst::Mov32Imm { dst: r[10], imm: BLAKE3_IV[2] },
        B3SuperoptInst::Mov32Imm { dst: r[11], imm: BLAKE3_IV[3] },
        B3SuperoptInst::Mov32Load { dst: r[12], base: MemBase::Rdi, disp: 32 },
        B3SuperoptInst::Mov32Load { dst: r[13], base: MemBase::Rdi, disp: 36 },
        // Pre-add Round 0 Column mx so all 7 rounds share the identical pre-added invariant
        B3SuperoptInst::Add32RsiMem { dst: r[0], disp: 0 },
        B3SuperoptInst::Add32RsiMem { dst: r[1], disp: 8 },
        B3SuperoptInst::Add32RsiMem { dst: r[2], disp: 16 },
        B3SuperoptInst::Add32RsiMem { dst: r[3], disp: 24 },
    ]
}

/// All 9 contiguous byte chunks (`[prologue, round0..round6, epilogue]`) matching the Lean proof.
pub struct Blake3SuperoptChunks {
    pub prologue: Vec<u8>,
    pub rounds: [Vec<u8>; 7],
    pub epilogue: Vec<u8>,
    pub ja_rel32: i32,
}

impl Blake3SuperoptChunks {
    pub fn flatten(&self) -> Vec<u8> {
        let mut all = Vec::with_capacity(
            self.prologue.len()
                + self.rounds.iter().map(Vec::len).sum::<usize>()
                + self.epilogue.len(),
        );
        all.extend_from_slice(&self.prologue);
        for r in &self.rounds {
            all.extend_from_slice(r);
        }
        all.extend_from_slice(&self.epilogue);
        all
    }
}

/// Emit all 9 chunks (`prologue`, `round0..round6`, `epilogue`) with exact resolved branches.
pub fn emit_blake3_superopt_chunks() -> Blake3SuperoptChunks {
    let rounds: [Vec<u8>; 7] = std::array::from_fn(|r| encode_slice(&build_round_insts(r)));
    let (epilogue_insts, bad_offset_in_epilogue) = build_epilogue_insts();
    let epilogue = encode_slice(&epilogue_insts);

    // Measure prologue length and offset right after `ja rel32` (3rd instruction: 4 + 4 + 6 = 14 B).
    let dummy_prologue = encode_slice(&build_prologue_insts(0));
    let ja_end_pc: usize = 4 + 4 + 6;
    let rounds_len: usize = rounds.iter().map(Vec::len).sum();
    let bad_pc = dummy_prologue.len() + rounds_len + bad_offset_in_epilogue;
    let ja_rel32 = i32::try_from(bad_pc - ja_end_pc).expect("ja rel32 fits i32");

    let prologue = encode_slice(&build_prologue_insts(ja_rel32));
    debug_assert_eq!(prologue.len(), dummy_prologue.len());

    Blake3SuperoptChunks {
        prologue,
        rounds,
        epilogue,
        ja_rel32,
    }
}

/// Emit the exact position-independent x86-64 machine code for `noble_blake3_compress`.
pub fn emit_blake3_superopt_x86_text() -> Vec<u8> {
    emit_blake3_superopt_chunks().flatten()
}

/// Package the emitted machine code into a standalone PIC ELF64 `.so` exporting
/// `noble_blake3_compress`.
pub fn emit_blake3_superopt_so() -> Result<Vec<u8>, CallError> {
    let text = emit_blake3_superopt_x86_text();
    package_linked_pic_elf64_so(BLAKE3_SUPEROPT_SYMBOL, &text, &[])
}

/// Pure Rust reference implementation of the official BLAKE3 7-round compression function.
pub fn blake3_compress_reference(
    cv: &[u32; 8],
    block: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];

    fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
        s[d] = (s[d] ^ s[a]).rotate_right(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(12);
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
        s[d] = (s[d] ^ s[a]).rotate_right(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(7);
    }

    for sched in &BLAKE3_MSG_SCHEDULE {
        g(&mut s, 0, 4, 8, 12, block[sched[0] as usize], block[sched[1] as usize]);
        g(&mut s, 1, 5, 9, 13, block[sched[2] as usize], block[sched[3] as usize]);
        g(&mut s, 2, 6, 10, 14, block[sched[4] as usize], block[sched[5] as usize]);
        g(&mut s, 3, 7, 11, 15, block[sched[6] as usize], block[sched[7] as usize]);
        g(&mut s, 0, 5, 10, 15, block[sched[8] as usize], block[sched[9] as usize]);
        g(&mut s, 1, 6, 11, 12, block[sched[10] as usize], block[sched[11] as usize]);
        g(&mut s, 2, 7, 8, 13, block[sched[12] as usize], block[sched[13] as usize]);
        g(&mut s, 3, 4, 9, 14, block[sched[14] as usize], block[sched[15] as usize]);
    }

    let mut out = [0u32; 16];
    for i in 0..8 {
        out[i] = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emitted_text_and_so_are_deterministic_and_nonempty() {
        let chunks = emit_blake3_superopt_chunks();
        let text = chunks.flatten();
        assert_eq!(text, emit_blake3_superopt_x86_text());
        assert!(text.len() > 2000 && text.len() < 4000, "unexpected len {}", text.len());
        assert_eq!(*text.last().expect("nonempty"), 0xC3);
        let so = emit_blake3_superopt_so().expect("package .so");
        assert!(so.starts_with(b"\x7fELF"));
    }

    #[test]
    fn reference_matches_official_blake3_kat_empty() {
        let out = blake3_compress_reference(&BLAKE3_IV, &[0u32; 16], 0, 0, 11);
        let mut bytes = [0u8; 64];
        for (i, w) in out.iter().enumerate() {
            bytes[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
        }
        let expected: [u8; 64] = [
            0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
            0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
            0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
            0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
            0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b,
            0x7f, 0xaa, 0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50,
            0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86,
            0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a,
        ];
        assert_eq!(bytes, expected);
    }
}
