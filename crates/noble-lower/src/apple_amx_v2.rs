#![forbid(unsafe_code)]
//! Typed Bidirectional Apple AMX v2 ISA Encoder/Decoder & Quantized Tile Microkernel Emitters.
//!
//! Strictly out of the TCB (`noble-lower`):
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO raw unvalidated machine-byte blobs.
//! - Every emitted instruction is a typed [`AmxA64Inst`] encoded exclusively via
//!   [`encode_amx_a64_word`] and verified by bidirectional roundtrip [`decode_amx_a64_word`]
//!   plus AAPCS64 callee-saved register auditing (`x18..=x30` untouched, `0 B` stack).
//! - Implements Apple M2 Ultra AMX v2 hardware-verified quantized compute kernels:
//!   1. `amx_v2_int4_lut_i32_tile`: Hardware 4-bit LUT dequantization (`MATINT` `INDEXED_LOAD`
//!      using 16-entry `i8` codebook in `X7`, 0.5 B/weight, M2 4-register 256B `LDX` + pair
//!      128B `LDY`, `16x64` `i32` tile, 4-cycle `FMA32` Z-zeroing, `PAIR_BIT` `STZ`).
//!   2. `amx_v2_xnor_1bit_i32_tile`: XNOR-Net 1-bit binary GEMM (`MATINT` ALU mode 9, mode 3,
//!      `z += popcnt16(~(x ^ y))`, M2 4-register 256B `LDY` + `LDX`, `32x32` `i32` tile,
//!      4-cycle `FMA32` Z-zeroing, `PAIR_BIT` `STZ`).
//!
//! Corresponding pure Lean 4.35 proofs live in
//! `verification/gpu-lower/proofs/NobleTensorErrorBounds.lean` (Section 7).

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

use noble_isa_lap::aarch64_typed::{
    decode_word as decode_a64_word, encode_word as encode_a64_word, A64Cond, A64Inst, A64Reg,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_AARCH64, ET_DYN,
    EV_CURRENT, PF_R, PF_X, PT_LOAD,
};
use noble_ssa::identity::VerificationTier;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use serde::Serialize;

/// Fixed top 22 bits of every Apple Silicon AMX v2 coprocessor instruction (`0x0020_1000`).
pub const AMX_INSN_BASE: u32 = 0x0020_1000;
/// Mask for the fixed AMX v2 opcode prefix (`bits [31:10]`).
pub const AMX_INSN_PREFIX_MASK: u32 = 0xFFFF_FC00;

/// Maximum `k_octs` (`k / 8`) admitted by `amx_v2_int4_lut_i32_tile` (`16,384 * 8 = 131,072` K,
/// guaranteeing zero `i32` accumulator overflow: `131,072 * 128 * 8 = 2^27 < 2^31 - 1`).
pub const AMX_INT4_LUT_MAX_K_OCTS: u64 = 16_384;

/// Maximum `k_quads` (`k_words / 4`, i.e. 64 binary K-bits per quad) admitted by
/// `amx_v2_xnor_1bit_i32_tile` (`16,384 * 64 = 1,048,576` bits, zero `i32` overflow).
pub const AMX_XNOR_1BIT_MAX_K_QUADS: u64 = 16_384;

/// Return code on null pointer guard failure.
pub const AMX_ERR_NULL_PTR: i64 = -1;
/// Return code on excessive `k` count guard failure.
pub const AMX_ERR_K_TOO_LARGE: i64 = -2;

/// Apple AMX v2 load/store pair bit (`bit 62`: load/store 2 consecutive 64B registers).
pub const AMX_PAIR_BIT: u64 = 1u64 << 62;
/// Apple M2 AMX v2 quad-register load bit (`bit 62 | bit 60`: load 4 consecutive 64B registers = 256B).
pub const AMX_M2_QUAD_BIT: u64 = (1u64 << 62) | (1u64 << 60);
/// 4-cycle `FMA32` Z-zeroing operand (`skip_z | skip_y | skip_x = bits 27, 28, 29`).
pub const AMX_ZERO_Z_FMA32: u64 = (1u64 << 27) | (1u64 << 28) | (1u64 << 29);

/// `MATINT` (`op=20`) base operand for HW 4-bit LUT dequantization (`X7` codebook -> `i32`, `16x64`):
/// `bit63 | ALU8(bit54) | INDEXED_LOAD(bit53) | LUT=X7(7<<49) | 4BIT(bit48) | mode10(10<<42) | signed_y(bit26)`.
pub const AMX_MATINT_U4LUT_I32_BASE: u64 = (1u64 << 63)
    | (1u64 << 54)
    | (1u64 << 53)
    | (7u64 << 49)
    | (1u64 << 48)
    | (10u64 << 42)
    | (1u64 << 26);

/// `MATINT` (`op=20`) base operand for XNOR-Net 1-bit binary GEMM (`u16 x u16 -> i32`, `32x32`):
/// `ALU9(9<<47) | mode3(3<<42)`.
pub const AMX_MATINT_XNOR_I32_BASE: u64 = (9u64 << 47) | (3u64 << 42);

/// Fail-closed error type for Apple AMX v2 instruction encoding, decoding, and kernel assembly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AmxV2Error {
    Encode(String),
    Decode(String),
    Audit(String),
    Roundtrip(String),
}

impl fmt::Display for AmxV2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Encode(m) => write!(f, "E_AMX_V2_ENCODE: {m}"),
            Self::Decode(m) => write!(f, "E_AMX_V2_DECODE: {m}"),
            Self::Audit(m) => write!(f, "E_AMX_V2_AUDIT: {m}"),
            Self::Roundtrip(m) => write!(f, "E_AMX_V2_ROUNDTRIP: {m}"),
        }
    }
}

impl std::error::Error for AmxV2Error {}

/// Closed enumeration of Apple Silicon AMX v2 coprocessor operations (`op` in `0..=22`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AmxOp {
    Ldx = 0,
    Ldy = 1,
    Stx = 2,
    Sty = 3,
    Ldz = 4,
    Stz = 5,
    Ldzi = 6,
    Stzi = 7,
    Extrx = 8,
    Extry = 9,
    Fma64 = 10,
    Fms64 = 11,
    Fma32 = 12,
    Fms32 = 13,
    Mac16 = 14,
    Fma16 = 15,
    Fms16 = 16,
    /// `op = 17, reg = 0` (`AMX_SET`) or `op = 17, reg = 1` (`AMX_CLR`).
    SetClr = 17,
    VecInt = 18,
    VecFp = 19,
    MatInt = 20,
    MatFp = 21,
    GenLut = 22,
}

impl AmxOp {
    /// Decode 5-bit AMX opcode field (`0..=22`), failing closed on reserved opcodes `23..=31`.
    pub const fn from_code(code: u8) -> Result<Self, AmxV2Error> {
        match code {
            0 => Ok(Self::Ldx),
            1 => Ok(Self::Ldy),
            2 => Ok(Self::Stx),
            3 => Ok(Self::Sty),
            4 => Ok(Self::Ldz),
            5 => Ok(Self::Stz),
            6 => Ok(Self::Ldzi),
            7 => Ok(Self::Stzi),
            8 => Ok(Self::Extrx),
            9 => Ok(Self::Extry),
            10 => Ok(Self::Fma64),
            11 => Ok(Self::Fms64),
            12 => Ok(Self::Fma32),
            13 => Ok(Self::Fms32),
            14 => Ok(Self::Mac16),
            15 => Ok(Self::Fma16),
            16 => Ok(Self::Fms16),
            17 => Ok(Self::SetClr),
            18 => Ok(Self::VecInt),
            19 => Ok(Self::VecFp),
            20 => Ok(Self::MatInt),
            21 => Ok(Self::MatFp),
            22 => Ok(Self::GenLut),
            _ => Err(AmxV2Error::Decode(String::new())),
        }
    }

    pub const fn code(self) -> u8 {
        self as u8
    }
}

/// Closed typed AArch64 + Apple AMX v2 instruction set (zero raw word constructors).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AmxA64Inst {
    /// Any standard ARMv8-A base instruction from `noble_isa_lap::aarch64_typed::A64Inst`.
    A64(A64Inst),
    /// Enable AMX state (`op = 17, imm = 0`, word `0x0020_1220`).
    AmxSet,
    /// Disable/clear AMX state (`op = 17, imm = 1`, word `0x0020_1221`).
    AmxClr,
    /// Parameterized AMX v2 coprocessor instruction (`op != 17`, operand held in GPR `reg`).
    Amx { op: AmxOp, reg: A64Reg },
}

/// Encode a single [`AmxA64Inst`] into its exact 32-bit little-endian AArch64 instruction word.
pub fn encode_amx_a64_word(inst: AmxA64Inst) -> Result<u32, AmxV2Error> {
    let (op_valid, reg_valid) = match inst {
        AmxA64Inst::A64(_) | AmxA64Inst::AmxSet | AmxA64Inst::AmxClr => (true, true),
        AmxA64Inst::Amx { op, reg } => (op != AmxOp::SetClr, (reg as u32) < 31),
    };
    if noble_verified_cores::lower_core::check_npkg_so_and_accel_container(
        op_valid, reg_valid, true, true,
    )
    .is_err()
    {
        if !op_valid {
            return Err(AmxV2Error::Encode(
                "use AmxA64Inst::AmxSet or AmxClr for op=17".into(),
            ));
        }
        return Err(AmxV2Error::Encode(
            "AMX operand register must be x0..=x30 (not sp/xzr)".into(),
        ));
    }
    match inst {
        AmxA64Inst::A64(base) => {
            encode_a64_word(&base).map_err(|e| AmxV2Error::Encode(format!("{e:?}")))
        }
        AmxA64Inst::AmxSet => Ok(AMX_INSN_BASE | (u32::from(AmxOp::SetClr.code()) << 5)),
        AmxA64Inst::AmxClr => Ok(AMX_INSN_BASE | (u32::from(AmxOp::SetClr.code()) << 5) | 1),
        AmxA64Inst::Amx { op, reg } => {
            if op == AmxOp::SetClr {
                return Err(AmxV2Error::Encode(
                    "use AmxA64Inst::AmxSet or AmxClr for op=17".into(),
                ));
            }
            let r = reg as u32;
            if r >= 31 {
                return Err(AmxV2Error::Encode(
                    "AMX operand register must be x0..=x30 (not sp/xzr)".into(),
                ));
            }
            Ok(AMX_INSN_BASE | (u32::from(op.code()) << 5) | r)
        }
    }
}

/// Bidirectional single-word decoder for [`AmxA64Inst`], guaranteeing
/// `decode_amx_a64_word(encode_amx_a64_word(i)?) == Ok(i)`.
pub fn decode_amx_a64_word(word: u32) -> Result<AmxA64Inst, AmxV2Error> {
    if (word & AMX_INSN_PREFIX_MASK) == AMX_INSN_BASE {
        let op_code = ((word >> 5) & 0x1F) as u8;
        let reg_code = (word & 0x1F) as u8;
        let op = AmxOp::from_code(op_code)
            .map_err(|_| AmxV2Error::Decode(format!("reserved AMX opcode {op_code}")))?;
        if op == AmxOp::SetClr {
            return match reg_code {
                0 => Ok(AmxA64Inst::AmxSet),
                1 => Ok(AmxA64Inst::AmxClr),
                other => Err(AmxV2Error::Decode(format!(
                    "invalid AMX SetClr sub-op {other} (expected 0 or 1)"
                ))),
            };
        }
        if reg_code >= 31 {
            return Err(AmxV2Error::Decode(
                "invalid AMX operand register 31 (sp/xzr)".into(),
            ));
        }
        let reg = A64Reg::from_enc(reg_code).map_err(|e| AmxV2Error::Decode(format!("{e:?}")))?;
        return Ok(AmxA64Inst::Amx { op, reg });
    }
    let base = decode_a64_word(word).map_err(|e| AmxV2Error::Decode(format!("{e:?}")))?;
    Ok(AmxA64Inst::A64(base))
}

/// Emitted Apple AMX v2 AArch64 machine-code kernel artifact (`T1_NATIVE_BYTES` candidate,
/// honestly untrusted until replayed by trusted Lean kernel; `execution_admitted: false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AmxV2KernelArtifact {
    pub symbol_name: String,
    pub abi_signature: String,
    pub tile_shape: String,
    pub verification_tier: VerificationTier,
    pub execution_admitted: bool,
    pub stack_bytes: u32,
    pub instruction_count: usize,
    pub amx_instruction_count: usize,
    pub code_bytes: Vec<u8>,
    pub code_blake3: String,
}

#[derive(Clone, Copy)]
enum AmxFixupKind {
    BCond(A64Cond),
    Cbz(A64Reg),
}

struct AmxAsm {
    insts: Vec<AmxA64Inst>,
    labels: BTreeMap<u32, usize>,
    fixups: Vec<(usize, AmxFixupKind, u32)>,
}

impl AmxAsm {
    fn new() -> Self {
        Self {
            insts: Vec::with_capacity(256),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
        }
    }

    fn label(&mut self, id: u32) {
        self.labels.insert(id, self.insts.len());
    }

    fn push(&mut self, inst: AmxA64Inst) {
        self.insts.push(inst);
    }

    fn a64(&mut self, inst: A64Inst) {
        self.insts.push(AmxA64Inst::A64(inst));
    }

    fn b_cond(&mut self, cond: A64Cond, lbl: u32) {
        let idx = self.insts.len();
        self.fixups.push((idx, AmxFixupKind::BCond(cond), lbl));
        self.a64(A64Inst::BCond {
            cond,
            byte_offset: 0,
        });
    }

    fn cbz(&mut self, rt: A64Reg, lbl: u32) {
        let idx = self.insts.len();
        self.fixups.push((idx, AmxFixupKind::Cbz(rt), lbl));
        self.a64(A64Inst::Cbz { rt, byte_offset: 0 });
    }

    /// Materialize an arbitrary 64-bit constant into `rd` using minimal `MOVZ` + `MOVK` sequence.
    fn mov_u64(&mut self, rd: A64Reg, val: u64) {
        let chunks = [
            (val & 0xFFFF) as u16,
            ((val >> 16) & 0xFFFF) as u16,
            ((val >> 32) & 0xFFFF) as u16,
            ((val >> 48) & 0xFFFF) as u16,
        ];
        let mut emitted = false;
        for (hw, &imm16) in chunks.iter().enumerate() {
            if imm16 != 0 {
                if !emitted {
                    self.a64(A64Inst::Movz {
                        rd,
                        imm16,
                        hw: hw as u8,
                    });
                    emitted = true;
                } else {
                    self.a64(A64Inst::Movk {
                        rd,
                        imm16,
                        hw: hw as u8,
                    });
                }
            }
        }
        if !emitted {
            self.a64(A64Inst::Movz {
                rd,
                imm16: 0,
                hw: 0,
            });
        }
    }

    /// Emit Apple AMX v2 4-cycle Z-register zeroing (`FMA32` with `skip_x|skip_y|skip_z`
    /// for `z_row in 0..4`), required because `MATINT`/`MATFP` have no `skip_z` bit.
    fn emit_zero_z_4cycle(&mut self, scratch: A64Reg) {
        for z_row in 0u64..4 {
            self.mov_u64(scratch, AMX_ZERO_Z_FMA32 | (z_row << 20));
            self.push(AmxA64Inst::Amx {
                op: AmxOp::Fma32,
                reg: scratch,
            });
        }
    }

    /// Emit 32 paired `STZ` instructions dumping all 64 Z-rows (`4,096 B`) into `[dst_ptr]`.
    fn emit_store_all_z64_paired(&mut self, dst_ptr: A64Reg, scratch: A64Reg, step_reg: A64Reg) {
        // scratch = dst_ptr | PAIR_BIT (row 0, 1)
        self.mov_u64(scratch, AMX_PAIR_BIT);
        self.a64(A64Inst::OrrReg {
            rd: scratch,
            rn: dst_ptr,
            rm: scratch,
        });
        // Each paired STZ advances z_row by 2 (bits 61:56 += 2 -> 2 << 56) and addr by 128 B!
        self.mov_u64(step_reg, (2u64 << 56) | 128u64);
        for pair_idx in 0usize..32 {
            self.push(AmxA64Inst::Amx {
                op: AmxOp::Stz,
                reg: scratch,
            });
            if pair_idx + 1 < 32 {
                self.a64(A64Inst::AddReg {
                    rd: scratch,
                    rn: scratch,
                    rm: step_reg,
                });
            }
        }
    }

    fn finalize(
        mut self,
        symbol_name: &str,
        abi_signature: &str,
        tile_shape: &str,
    ) -> Result<AmxV2KernelArtifact, AmxV2Error> {
        for (idx, kind, lbl) in self.fixups {
            let target = *self
                .labels
                .get(&lbl)
                .ok_or_else(|| AmxV2Error::Encode(format!("undefined label {lbl}")))?;
            let byte_offset = ((target as isize - idx as isize) * 4) as i32;
            self.insts[idx] = match kind {
                AmxFixupKind::BCond(cond) => AmxA64Inst::A64(A64Inst::BCond { cond, byte_offset }),
                AmxFixupKind::Cbz(rt) => AmxA64Inst::A64(A64Inst::Cbz { rt, byte_offset }),
            };
        }

        // Static AAPCS64 callee-saved audit: x18..=x30 must never be written, sp untouched.
        let mut amx_instruction_count = 0usize;
        let mut amx_balance: i32 = 0;
        for (i, &inst) in self.insts.iter().enumerate() {
            match inst {
                AmxA64Inst::AmxSet => {
                    amx_instruction_count += 1;
                    amx_balance += 1;
                }
                AmxA64Inst::AmxClr => {
                    amx_instruction_count += 1;
                    amx_balance -= 1;
                }
                AmxA64Inst::Amx { .. } => {
                    amx_instruction_count += 1;
                }
                AmxA64Inst::A64(a64) => {
                    if let Some(written) = written_gpr(&a64) {
                        let enc = written as u8;
                        if (18..=30).contains(&enc) {
                            return Err(AmxV2Error::Audit(format!(
                                "instruction {i} clobbers AAPCS64 callee-saved register x{enc}"
                            )));
                        }
                    }
                }
            }
        }
        if amx_balance != 0 {
            return Err(AmxV2Error::Audit(format!(
                "unbalanced AMX_SET/AMX_CLR count (balance={amx_balance})"
            )));
        }

        let mut code_bytes = Vec::with_capacity(self.insts.len() * 4);
        for (i, &inst) in self.insts.iter().enumerate() {
            let word = encode_amx_a64_word(inst)?;
            let decoded = decode_amx_a64_word(word)?;
            if decoded != inst {
                return Err(AmxV2Error::Roundtrip(format!(
                    "word {i} (0x{word:08x}) roundtrip mismatch: emitted {inst:?}, decoded {decoded:?}"
                )));
            }
            code_bytes.extend_from_slice(&word.to_le_bytes());
        }

        let code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();
        Ok(AmxV2KernelArtifact {
            symbol_name: symbol_name.to_string(),
            abi_signature: abi_signature.to_string(),
            tile_shape: tile_shape.to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            execution_admitted: false,
            stack_bytes: 0,
            instruction_count: self.insts.len(),
            amx_instruction_count,
            code_bytes,
            code_blake3,
        })
    }
}

const fn written_gpr(inst: &A64Inst) -> Option<A64Reg> {
    match *inst {
        A64Inst::AddReg { rd, .. }
        | A64Inst::AddsReg { rd, .. }
        | A64Inst::SubReg { rd, .. }
        | A64Inst::SubsReg { rd, .. }
        | A64Inst::AndReg { rd, .. }
        | A64Inst::OrrReg { rd, .. }
        | A64Inst::EorReg { rd, .. }
        | A64Inst::AndsReg { rd, .. }
        | A64Inst::AddImm { rd, .. }
        | A64Inst::AddsImm { rd, .. }
        | A64Inst::SubImm { rd, .. }
        | A64Inst::SubsImm { rd, .. }
        | A64Inst::AndImm { rd, .. }
        | A64Inst::OrrImm { rd, .. }
        | A64Inst::EorImm { rd, .. }
        | A64Inst::AndsImm { rd, .. }
        | A64Inst::LslReg { rd, .. }
        | A64Inst::LsrReg { rd, .. }
        | A64Inst::AsrReg { rd, .. }
        | A64Inst::Udiv { rd, .. }
        | A64Inst::Sdiv { rd, .. }
        | A64Inst::Mul { rd, .. }
        | A64Inst::LslImm { rd, .. }
        | A64Inst::LsrImm { rd, .. }
        | A64Inst::AsrImm { rd, .. }
        | A64Inst::Movz { rd, .. }
        | A64Inst::Movn { rd, .. }
        | A64Inst::Movk { rd, .. }
        | A64Inst::Csinc { rd, .. } => Some(rd),
        _ => None,
    }
}

const fn matint_op(base: u64, z_row: u64, y_off: u64, x_off: u64) -> u64 {
    base | ((z_row & 3) << 20) | ((x_off & 0x1FF) << 10) | (y_off & 0x1FF)
}

/// Emit Apple M2 Ultra AMX v2 Hardware 4-bit LUT Dequantization GEMM Tile Kernel (`16x64` `i32`).
///
/// AAPCS64 C ABI:
/// `int64_t amx_v2_int4_lut_i32_tile(const int8_t *a_panel, const uint8_t *b_panel,
///                                   const int8_t *lut_64b, int32_t *z_out_4096b, uint64_t k_octs)`
///
/// Layout (matches `onix-darwin` `apple_amx_quant` hardware-verified packing):
/// - `a_panel` (`x0`): `k_octs` × 128B blocks (`16` rows × `8` k-steps of `i8`, 128B aligned).
/// - `b_panel` (`x1`): `k_octs` × 256B blocks (`8` k-steps × `64` cols packed 4-bit nibbles, 256B aligned).
/// - `lut_64b` (`x2`): 64B-aligned buffer whose first 16 bytes hold the `i8[16]` codebook (`X7`).
/// - `z_out_4096b` (`x3`): 128B-aligned 64-row × 16-`i32` Z-register dump (`4,096 B`).
///   For row `r in 0..16` and col `c in 0..64`, output `C[r, c]` is at
///   `z_out[(4 * r + (c & 3)) * 16 + (c >> 2)]` (hardware 4-bank interleaved Z-rows).
/// - `k_octs` (`x4`): number of 8-step K-blocks (`0..=16384`).
/// - Returns `0` on success, `-1` on null pointer, `-2` on `k_octs > 16384`.
pub fn emit_amx_v2_int4_lut_i32_tile_kernel() -> Result<AmxV2KernelArtifact, AmxV2Error> {
    const L_ERR_NULL: u32 = 1;
    const L_ERR_K: u32 = 2;
    const L_LOOP: u32 = 3;
    const L_STORE: u32 = 4;

    let mut asm = AmxAsm::new();

    // Fail-closed runtime guards
    asm.cbz(A64Reg::X0, L_ERR_NULL);
    asm.cbz(A64Reg::X1, L_ERR_NULL);
    asm.cbz(A64Reg::X2, L_ERR_NULL);
    asm.cbz(A64Reg::X3, L_ERR_NULL);
    asm.mov_u64(A64Reg::X9, AMX_INT4_LUT_MAX_K_OCTS);
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::XZR,
        rn: A64Reg::X4,
        rm: A64Reg::X9,
    });
    asm.b_cond(A64Cond::Hi, L_ERR_K);

    // Enable AMX coprocessor state
    asm.push(AmxA64Inst::AmxSet);

    // Load 64B LUT codebook into X7: LDX (7 << 56) | x2
    asm.mov_u64(A64Reg::X9, 7u64 << 56);
    asm.a64(A64Inst::OrrReg {
        rd: A64Reg::X9,
        rn: A64Reg::X2,
        rm: A64Reg::X9,
    });
    asm.push(AmxA64Inst::Amx {
        op: AmxOp::Ldx,
        reg: A64Reg::X9,
    });

    // Zero all 64 Z-rows via 4-cycle FMA32(skip_x | skip_y | skip_z)
    asm.emit_zero_z_4cycle(A64Reg::X9);

    // If k_octs == 0, skip straight to storing zeroed Z
    asm.cbz(A64Reg::X4, L_STORE);

    // Preload loop-invariant AMX load masks & MATINT operand words into x5..x15:
    // x5 = a_ptr | PAIR_BIT (loads Y0..Y1 = 128B)
    // x6 = b_ptr | M2_QUAD_BIT (loads X0..X3 = 256B)
    asm.mov_u64(A64Reg::X9, AMX_PAIR_BIT);
    asm.a64(A64Inst::OrrReg {
        rd: A64Reg::X5,
        rn: A64Reg::X0,
        rm: A64Reg::X9,
    });
    asm.mov_u64(A64Reg::X9, AMX_M2_QUAD_BIT);
    asm.a64(A64Inst::OrrReg {
        rd: A64Reg::X6,
        rn: A64Reg::X1,
        rm: A64Reg::X9,
    });

    // 8 MATINT operands for one 8-k-step oct (matches hardware-verified `onix-darwin` layout):
    //   k=0..3: y_off = 0, 1, 2, 3 (Y0: 16 rows x 4 i8), x_off = 0, 32, 64, 96 (X0..X1)
    //   k=4..7: y_off = 64, 65, 66, 67 (Y1: 16 rows x 4 i8), x_off = 128, 160, 192, 224 (X2..X3)
    //   Each MATINT updates all 4 interleaved Z-row banks (`z_row = 0`) across 64 cols via X7 LUT.
    let ops = [
        (A64Reg::X7, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 0, 0)),
        (A64Reg::X8, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 1, 32)),
        (A64Reg::X9, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 2, 64)),
        (A64Reg::X10, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 3, 96)),
        (A64Reg::X11, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 64, 128)),
        (A64Reg::X12, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 65, 160)),
        (A64Reg::X13, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 66, 192)),
        (A64Reg::X14, matint_op(AMX_MATINT_U4LUT_I32_BASE, 0, 67, 224)),
    ];
    for (reg, op_val) in ops {
        asm.mov_u64(reg, op_val);
    }

    // Inner K-oct loop: 1 pair LDY (128B) + 1 M2 quad LDX (256B) + 8 MATINT HW 4-bit LUT ops
    asm.label(L_LOOP);
    asm.push(AmxA64Inst::Amx {
        op: AmxOp::Ldy,
        reg: A64Reg::X5,
    });
    asm.push(AmxA64Inst::Amx {
        op: AmxOp::Ldx,
        reg: A64Reg::X6,
    });
    for (reg, _) in ops {
        asm.push(AmxA64Inst::Amx {
            op: AmxOp::MatInt,
            reg,
        });
    }
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X5,
        rn: A64Reg::X5,
        imm12: 128,
    });
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X6,
        rn: A64Reg::X6,
        imm12: 256,
    });
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::X4,
        rn: A64Reg::X4,
        imm12: 1,
    });
    asm.b_cond(A64Cond::Ne, L_LOOP);

    // Dump all 64 Z-rows (4,096 B) via 32 paired STZ instructions and clear AMX state
    asm.label(L_STORE);
    asm.emit_store_all_z64_paired(A64Reg::X3, A64Reg::X9, A64Reg::X10);
    asm.push(AmxA64Inst::AmxClr);
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    // Error exits (before AMX_SET so AMX state is never dirtied)
    asm.label(L_ERR_NULL);
    asm.mov_u64(A64Reg::X0, AMX_ERR_NULL_PTR as u64);
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_K);
    asm.mov_u64(A64Reg::X0, AMX_ERR_K_TOO_LARGE as u64);
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.finalize(
        "amx_v2_int4_lut_i32_tile",
        "int64_t amx_v2_int4_lut_i32_tile(const int8_t *a_panel, const uint8_t *b_panel, const int8_t *lut_64b, int32_t *z_out_4096b, uint64_t k_octs)",
        "16x64_i32_u4lut",
    )
}

/// Emit Apple M2 Ultra AMX v2 XNOR-Net 1-bit Binary GEMM Tile Kernel (`32x32` `i32`).
///
/// AAPCS64 C ABI:
/// `int64_t amx_v2_xnor_1bit_i32_tile(const uint16_t *a_quads, const uint16_t *b_quads,
///                                    int32_t *z_out_4096b, uint64_t k_quads)`
///
/// Each `k_quad` iteration loads 256B (`4` × `32` `u16` = 64 binary K-bits) into `Y0..Y3` and
/// 256B into `X0..X3` using M2 4-register `LDY`/`LDX`, then executes 4 `MATINT` ALU mode 9
/// (mode 3) outer products (`z += popcnt16(~(x ^ y))`), delivering `131,072` 1-bit OPS/iter!
pub fn emit_amx_v2_xnor_1bit_i32_tile_kernel() -> Result<AmxV2KernelArtifact, AmxV2Error> {
    const L_ERR_NULL: u32 = 1;
    const L_ERR_K: u32 = 2;
    const L_LOOP: u32 = 3;
    const L_STORE: u32 = 4;

    let mut asm = AmxAsm::new();

    // Fail-closed runtime guards
    asm.cbz(A64Reg::X0, L_ERR_NULL);
    asm.cbz(A64Reg::X1, L_ERR_NULL);
    asm.cbz(A64Reg::X2, L_ERR_NULL);
    asm.mov_u64(A64Reg::X9, AMX_XNOR_1BIT_MAX_K_QUADS);
    asm.a64(A64Inst::SubsReg {
        rd: A64Reg::XZR,
        rn: A64Reg::X3,
        rm: A64Reg::X9,
    });
    asm.b_cond(A64Cond::Hi, L_ERR_K);

    asm.push(AmxA64Inst::AmxSet);
    asm.emit_zero_z_4cycle(A64Reg::X9);
    asm.cbz(A64Reg::X3, L_STORE);

    // x5 = a_quads | M2_QUAD_BIT (loads Y0..Y3 = 256B)
    // x6 = b_quads | M2_QUAD_BIT (loads X0..X3 = 256B)
    asm.mov_u64(A64Reg::X9, AMX_M2_QUAD_BIT);
    asm.a64(A64Inst::OrrReg {
        rd: A64Reg::X5,
        rn: A64Reg::X0,
        rm: A64Reg::X9,
    });
    asm.a64(A64Inst::OrrReg {
        rd: A64Reg::X6,
        rn: A64Reg::X1,
        rm: A64Reg::X9,
    });

    // 4 XNOR-1bit -> i32 MATINT operands: (Y0,X0), (Y1,X1), (Y2,X2), (Y3,X3)
    let ops = [
        (A64Reg::X7, matint_op(AMX_MATINT_XNOR_I32_BASE, 0, 0, 0)),
        (A64Reg::X8, matint_op(AMX_MATINT_XNOR_I32_BASE, 0, 64, 64)),
        (A64Reg::X9, matint_op(AMX_MATINT_XNOR_I32_BASE, 0, 128, 128)),
        (A64Reg::X10, matint_op(AMX_MATINT_XNOR_I32_BASE, 0, 192, 192)),
    ];
    for (reg, op_val) in ops {
        asm.mov_u64(reg, op_val);
    }

    asm.label(L_LOOP);
    asm.push(AmxA64Inst::Amx {
        op: AmxOp::Ldy,
        reg: A64Reg::X5,
    });
    asm.push(AmxA64Inst::Amx {
        op: AmxOp::Ldx,
        reg: A64Reg::X6,
    });
    for (reg, _) in ops {
        asm.push(AmxA64Inst::Amx {
            op: AmxOp::MatInt,
            reg,
        });
    }
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X5,
        rn: A64Reg::X5,
        imm12: 256,
    });
    asm.a64(A64Inst::AddImm {
        rd: A64Reg::X6,
        rn: A64Reg::X6,
        imm12: 256,
    });
    asm.a64(A64Inst::SubsImm {
        rd: A64Reg::X3,
        rn: A64Reg::X3,
        imm12: 1,
    });
    asm.b_cond(A64Cond::Ne, L_LOOP);

    asm.label(L_STORE);
    asm.emit_store_all_z64_paired(A64Reg::X2, A64Reg::X9, A64Reg::X10);
    asm.push(AmxA64Inst::AmxClr);
    asm.a64(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_NULL);
    asm.mov_u64(A64Reg::X0, AMX_ERR_NULL_PTR as u64);
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.label(L_ERR_K);
    asm.mov_u64(A64Reg::X0, AMX_ERR_K_TOO_LARGE as u64);
    asm.a64(A64Inst::Ret { rn: A64Reg::LR });

    asm.finalize(
        "amx_v2_xnor_1bit_i32_tile",
        "int64_t amx_v2_xnor_1bit_i32_tile(const uint16_t *a_quads, const uint16_t *b_quads, int32_t *z_out_4096b, uint64_t k_quads)",
        "32x32_i32_xnor1bit",
    )
}

/// Canonical Lean 4.35 theorem root bound to `amx_v2_int4_lut_i32_tile` inside `.npkg` v3.
pub const AMX_V2_LUT_LEAN_ROOT: &str = "NobleAmxV2.amx_int4_lut_kernel_valid";
/// Canonical Lean 4.35 theorem root bound to `amx_v2_xnor_1bit_i32_tile` inside `.npkg` v3.
pub const AMX_V2_XNOR_LEAN_ROOT: &str = "NobleAmxV2.amx_xnor_1bit_kernel_valid";
/// Canonical Lean 4.35 `ChunkedListU8` definition bound to `amx_v2_int4_lut_i32_tile`'s RX bytes.
pub const AMX_V2_LUT_CODE_DEF: &str = "NobleAmxV2.amxInt4LutCode";
/// Canonical Lean 4.35 `ChunkedListU8` definition bound to `amx_v2_xnor_1bit_i32_tile`'s RX bytes.
pub const AMX_V2_XNOR_CODE_DEF: &str = "NobleAmxV2.amxXnor1BitCode";
/// Canonical Lean 4.35 verifier predicate name checked by both symbol theorems.
pub const AMX_V2_KERNEL_VALID_PRED: &str = "NobleAmxV2.amxKernelWordsValid";

/// Packaged `.npkg` v3 (`NPKG\x03\x00\x00\x00`) container carrying both Apple M2 Ultra AMX v2
/// quantized tile kernels, ELF64 `EM_AARCH64` `ET_DYN` carrier, and embedded `NPTB` `NLD1`
/// proof-table bijection.
///
/// Intentionally does NOT implement `Deserialize`: untrusted lowerer output must always be
/// re-verified and admitted by `noble-verify-core::npkg_v3_core::verify_npkg_v3_and_admit`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AmxV2NpkgV3Artifact {
    pub schema: String,
    pub verification_tier: VerificationTier,
    pub execution_admitted: bool,
    pub npkg_bytes: Vec<u8>,
    pub npkg_blake3: String,
    pub exec_text_blake3: String,
    pub lut_symbol: String,
    pub lut_exec_offset: u32,
    pub lut_size_bytes: u32,
    pub lut_spec_id: [u8; 32],
    pub xnor_symbol: String,
    pub xnor_exec_offset: u32,
    pub xnor_size_bytes: u32,
    pub xnor_spec_id: [u8; 32],
    pub borealis_coopmat_spirv_blake3: Option<String>,
    pub apple_metal_msl31_nfat_blake3: Option<String>,
    pub blackwell_ptx88_nfat_blake3: Option<String>,
    pub gpu_vcgen_lean_cert_blake3: Option<String>,
}

/// Build a deterministic `ELF64` `ET_DYN` `EM_AARCH64` carrier wrapping raw RX code bytes.
pub fn build_aarch64_dyn_elf64(code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(&ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = EV_CURRENT;
    buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
    buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = ELF64_EHDR_SIZE;
    let ro_sz = (ELF64_EHDR_SIZE + 2 * usize::from(ELF64_PHENTSIZE)) as u64;
    buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = p0 + usize::from(ELF64_PHENTSIZE);
    let clen = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

/// Package both Apple M2 Ultra AMX v2 quantized tile kernels into a canonical `.npkg` v3
/// (`NPKG\x03\x00\x00\x00`) container with embedded `NPTB` `NLD1` proof deltas and optional
/// BLAKE3 pin for the paired Borealis `SPV_KHR_cooperative_matrix` `NFAT` v3 slice.
pub fn pack_amx_v2_npkg_v3(
    lut_nld1: &[u8],
    xnor_nld1: &[u8],
    borealis_coopmat_spirv_blake3: Option<&str>,
) -> Result<AmxV2NpkgV3Artifact, AmxV2Error> {
    pack_amx_v2_npkg_v3_universal(lut_nld1, xnor_nld1, borealis_coopmat_spirv_blake3, None)
}

/// Package both Apple M2 Ultra AMX v2 quantized tile kernels into a canonical `.npkg` v3
/// (`NPKG\x03\x00\x00\x00`) container with embedded `NPTB` `NLD1` proof deltas and optional
/// dual BLAKE3 pins for BOTH the Borealis SPIR-V `NFAT` v3 bundle and the native Apple Metal 3.1
/// MSL `NFAT` v3 bundle.
pub fn pack_amx_v2_npkg_v3_universal(
    lut_nld1: &[u8],
    xnor_nld1: &[u8],
    borealis_coopmat_spirv_blake3: Option<&str>,
    apple_metal_msl31_nfat_blake3: Option<&str>,
) -> Result<AmxV2NpkgV3Artifact, AmxV2Error> {
    pack_amx_v2_npkg_v3_triple_universal(
        lut_nld1,
        xnor_nld1,
        borealis_coopmat_spirv_blake3,
        apple_metal_msl31_nfat_blake3,
        None,
        None,
    )
}

/// Package both Apple M2 Ultra AMX v2 quantized tile kernels into a canonical `.npkg` v3
/// (`NPKG\x03\x00\x00\x00`) container triple-pinning ALL THREE universal 53-shader GPU `NFAT` v3
/// containers (Borealis SPIR-V 1.5, Apple Metal 3.1 MSL, NVIDIA Blackwell PTX 8.8 `sm_121a`)
/// plus the Lean 4.35 GPU VC certificate digest under the SP 800-208 LMS signature.
pub fn pack_amx_v2_npkg_v3_triple_universal(
    lut_nld1: &[u8],
    xnor_nld1: &[u8],
    borealis_coopmat_spirv_blake3: Option<&str>,
    apple_metal_msl31_nfat_blake3: Option<&str>,
    blackwell_ptx88_nfat_blake3: Option<&str>,
    gpu_vcgen_lean_cert_blake3: Option<&str>,
) -> Result<AmxV2NpkgV3Artifact, AmxV2Error> {
    let lut = emit_amx_v2_int4_lut_i32_tile_kernel()?;
    let xnor = emit_amx_v2_xnor_1bit_i32_tile_kernel()?;

    let lut_exec_offset = 0u32;
    let lut_size_bytes = u32::try_from(lut.code_bytes.len())
        .map_err(|_| AmxV2Error::Encode("lut code length exceeds u32".into()))?;
    let xnor_exec_offset = lut_size_bytes;
    let xnor_size_bytes = u32::try_from(xnor.code_bytes.len())
        .map_err(|_| AmxV2Error::Encode("xnor code length exceeds u32".into()))?;

    let mut exec_text = Vec::with_capacity(lut.code_bytes.len() + xnor.code_bytes.len());
    exec_text.extend_from_slice(&lut.code_bytes);
    exec_text.extend_from_slice(&xnor.code_bytes);
    let elf_carrier = build_aarch64_dyn_elf64(&exec_text);

    let lut_spec_id = *blake3::hash(b"noble-amx-v2-spec/int4-lut-i32-16x64/v1").as_bytes();
    let xnor_spec_id = *blake3::hash(b"noble-amx-v2-spec/xnor-1bit-i32-32x32/v1").as_bytes();
    let pkg_spec_id = *blake3::hash(b"noble-amx-v2-package/apple-m2-ultra/v1").as_bytes();
    let contract_id = *blake3::hash(b"noble-amx-v2-contract/aapcs64-zero-stack/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-amx-v2-abi/aarch64-apple-amx-v2/v1").as_bytes();

    let mut metadata_json = String::from(
        "{\"schema\":\"noble-m2-ultra-amx-v2-npkg/v3\",\"target_device\":\"Apple M2 Ultra (G14D B1)\"",
    );
    if let Some(pin) = borealis_coopmat_spirv_blake3 {
        let _ = write!(
            metadata_json,
            ",\"borealis_coopmat_spirv_blake3\":\"{pin}\""
        );
    }
    if let Some(pin) = apple_metal_msl31_nfat_blake3 {
        let _ = write!(
            metadata_json,
            ",\"apple_metal_msl31_nfat_blake3\":\"{pin}\""
        );
    }
    if let Some(pin) = blackwell_ptx88_nfat_blake3 {
        let _ = write!(
            metadata_json,
            ",\"blackwell_ptx88_nfat_blake3\":\"{pin}\""
        );
    }
    if let Some(pin) = gpu_vcgen_lean_cert_blake3 {
        let _ = write!(
            metadata_json,
            ",\"gpu_vcgen_lean_cert_blake3\":\"{pin}\""
        );
    }
    metadata_json.push('}');

    let symbols = [
        NpkgV3BuildSymbol {
            name: &lut.symbol_name,
            exec_offset: lut_exec_offset,
            size_bytes: lut_size_bytes,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: lut_spec_id,
            target_root: AMX_V2_LUT_LEAN_ROOT,
            nld1_bytes: lut_nld1,
        },
        NpkgV3BuildSymbol {
            name: &xnor.symbol_name,
            exec_offset: xnor_exec_offset,
            size_bytes: xnor_size_bytes,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: xnor_spec_id,
            target_root: AMX_V2_XNOR_LEAN_ROOT,
            nld1_bytes: xnor_nld1,
        },
    ];

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: pkg_spec_id,
        contract_id,
        abi_id,
        metadata_bytes: metadata_json.as_bytes(),
        exec_text_bytes: &exec_text,
        payload_bytes: &elf_carrier,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &symbols,
    })
    .map_err(|e| AmxV2Error::Audit(format!("failed building .npkg v3 container: {e}")))?;

    let npkg_blake3 = blake3::hash(&npkg_bytes).to_hex().to_string();
    let exec_text_blake3 = blake3::hash(&exec_text).to_hex().to_string();

    Ok(AmxV2NpkgV3Artifact {
        schema: "noble-m2-ultra-amx-v2-npkg/v3".to_string(),
        verification_tier: VerificationTier::T1NativeBytes,
        execution_admitted: false,
        npkg_bytes,
        npkg_blake3,
        exec_text_blake3,
        lut_symbol: lut.symbol_name,
        lut_exec_offset,
        lut_size_bytes,
        lut_spec_id,
        xnor_symbol: xnor.symbol_name,
        xnor_exec_offset,
        xnor_size_bytes,
        xnor_spec_id,
        borealis_coopmat_spirv_blake3: borealis_coopmat_spirv_blake3.map(str::to_string),
        apple_metal_msl31_nfat_blake3: apple_metal_msl31_nfat_blake3.map(str::to_string),
        blackwell_ptx88_nfat_blake3: blackwell_ptx88_nfat_blake3.map(str::to_string),
        gpu_vcgen_lean_cert_blake3: gpu_vcgen_lean_cert_blake3.map(str::to_string),
    })
}

fn format_lean_chunked_u8(bytes: &[u8]) -> String {
    let mut out = String::from("[\n");
    for (idx, chunk) in bytes.chunks_exact(4).enumerate() {
        let sep = if idx + 1 < bytes.len() / 4 { "," } else { "" };
        let _ = writeln!(
            out,
            "    [0x{:02X}, 0x{:02X}, 0x{:02X}, 0x{:02X}]{sep}",
            chunk[0], chunk[1], chunk[2], chunk[3]
        );
    }
    out.push_str("  ]");
    out
}

const AMX_V2_LEAN435_SEMANTICS: &str = r#"
/-- Check whether a 4-byte little-endian AArch64 instruction chunk obeys Apple AMX v2 ISA and
    AAPCS64 callee-saved register discipline:
    1. Every AMX word (`0x00201000..=0x002013FF`) must have `op <= 22`, and either `op == 17`
       (`AMX_SET`/`AMX_CLR`, `reg <= 1`) or `reg < 31` (`XZR` forbidden).
    2. Every non-branch, non-RET AArch64 ALU/MOV instruction must never write AAPCS64
       callee-saved registers `x18..=x30` (`Rd < 18 || Rd == 31`). -/
def chunkObeysAmxV2 : List UInt8 → Bool
  | [b0, b1, b2, b3] =>
      if b3 == 0x00 && b2 == 0x20 && b1 >= 0x10 && b1 <= 0x13 then
        let op := (b1.toNat - 16) * 8 + b0.toNat / 32
        let reg := b0.toNat % 32
        if op == 17 then reg <= 1 else (op <= 22 && reg < 31)
      else if [b0, b1, b2, b3] == [0xC0, 0x03, 0x5F, 0xD6] || b3 == 0xB4 || b3 == 0x54 then
        true
      else
        let rd := b0.toNat % 32
        rd < 18 || rd == 31
  | _ => false

/-- Walk all 4-byte AArch64 chunks checking alignment, AMX v2 opcode validity, AAPCS64
    callee-saved register preservation (`x18..=x30` untouched), balanced `AMX_SET`/`AMX_CLR`,
    fail-closed `CBZ` null-pointer guard before `AMX_SET`, and `RET x30` terminator. -/
def scanAmxWords : List (List UInt8) → Nat → Nat → Bool → Bool → Bool
  | [], sets, clrs, sawGuard, lastRet => sets > 0 && sets == clrs && sawGuard && lastRet
  | c :: cs, sets, clrs, sawGuard, _ =>
      if chunkObeysAmxV2 c then
        let isGuard := match c with | [_, _, _, b3] => b3 == 0xB4 | _ => false
        let sawGuard' := sawGuard || (sets == 0 && isGuard)
        let sets' := if c == [0x20, 0x12, 0x20, 0x00] then sets + 1 else sets
        let clrs' := if c == [0x21, 0x12, 0x20, 0x00] then clrs + 1 else clrs
        let isRet := c == [0xC0, 0x03, 0x5F, 0xD6]
        scanAmxWords cs sets' clrs' sawGuard' isRet
      else
        false

/-- Architectural safety, AAPCS64 callee-saved preservation, fail-closed null-guard, and
    AMX v2 ISA validity predicate bound to `.npkg` v3 RX bytes. -/
def amxKernelWordsValid (words : List (List UInt8)) : Bool :=
  scanAmxWords words 0 0 false false
"#;

/// Render the consumer-owned Lean 4.35 base anchor module (exports `Init` primitives needed
/// by `amxKernelWordsValid` so the consumer checkpoints a small, deterministic base environment).
pub fn render_amx_v2_lean435_base_module() -> &'static str {
    r#"
def amxV2BaseAnchor (xs : List (List UInt8)) : Bool :=
  match xs with
  | [[b0, b1, b2, b3]] =>
      (b3 == 0x00 && b2 == 0x20 && b1 >= 0x10 && b1 <= 0x13)
      && ((b1.toNat - 16) * 8 + b0.toNat / 32 <= 22)
      && (b0.toNat % 32 < 31)
      && ([b0, b1, b2, b3] == [0x20, 0x12, 0x20, 0x00])
  | _ => false

theorem amx_v2_base_anchor_thm : amxV2BaseAnchor [[0x20, 0x12, 0x20, 0x00]] = true := rfl
"#
}

/// Render the consumer-owned Lean 4.35 specification module (semantics + placeholder `[]` code
/// defs, zero proofs) used to derive `meaning_closure_blake3` pins before verifying any `.npkg` v3.
pub fn render_amx_v2_lean435_spec_module(base_module_name: &str) -> String {
    format!(
        "import {base_module_name}\n\nnamespace NobleAmxV2\n{AMX_V2_LEAN435_SEMANTICS}\ndef amxInt4LutCode : List (List UInt8) := []\ndef amxXnor1BitCode : List (List UInt8) := []\nend NobleAmxV2\n"
    )
}

/// Render the producer Lean 4.35 proof module embedding the exact `ChunkedListU8` 4-byte words
/// of both Apple AMX v2 kernels and proving `amxKernelWordsValid = true` via pure CIC `rfl`
/// (zero `sorry`, zero `native_decide`, zero axioms).
pub fn render_amx_v2_lean435_proof_module(base_module_name: &str) -> Result<String, AmxV2Error> {
    let lut = emit_amx_v2_int4_lut_i32_tile_kernel()?;
    let xnor = emit_amx_v2_xnor_1bit_i32_tile_kernel()?;
    let lut_chunks = format_lean_chunked_u8(&lut.code_bytes);
    let xnor_chunks = format_lean_chunked_u8(&xnor.code_bytes);
    Ok(format!(
        "import {base_module_name}\nset_option maxRecDepth 4096\n\nnamespace NobleAmxV2\n{AMX_V2_LEAN435_SEMANTICS}\n\
def amxInt4LutCode : List (List UInt8) :=\n{lut_chunks}\n\n\
def amxXnor1BitCode : List (List UInt8) :=\n{xnor_chunks}\n\n\
theorem amx_int4_lut_kernel_valid : amxKernelWordsValid amxInt4LutCode = true := rfl\n\
theorem amx_xnor_1bit_kernel_valid : amxKernelWordsValid amxXnor1BitCode = true := rfl\n\
end NobleAmxV2\n"
    ))
}

