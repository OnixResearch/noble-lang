#![forbid(unsafe_code)]
//! Deterministic System V AMD64 machine-byte encoder matching `NobleReflectiveExecCertSem.lean`
//! for the constant-time branch-free ASN.1 DER and Canonical CBOR structural gates.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    pub const fn enc3(self) -> u8 {
        match self {
            Self::Rax | Self::R8 => 0,
            Self::Rcx | Self::R9 => 1,
            Self::Rdx | Self::R10 => 2,
            Self::Rbx | Self::R11 => 3,
            Self::Rsp | Self::R12 => 4,
            Self::Rbp | Self::R13 => 5,
            Self::Rsi | Self::R14 => 6,
            Self::Rdi | Self::R15 => 7,
        }
    }

    pub const fn is_ext(self) -> bool {
        matches!(
            self,
            Self::R8 | Self::R9 | Self::R10 | Self::R11 | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }

    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::Rax => ".rax",
            Self::Rcx => ".rcx",
            Self::Rdx => ".rdx",
            Self::Rbx => ".rbx",
            Self::Rsp => ".rsp",
            Self::Rbp => ".rbp",
            Self::Rsi => ".rsi",
            Self::Rdi => ".rdi",
            Self::R8 => ".r8",
            Self::R9 => ".r9",
            Self::R10 => ".r10",
            Self::R11 => ".r11",
            Self::R12 => ".r12",
            Self::R13 => ".r13",
            Self::R14 => ".r14",
            Self::R15 => ".r15",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateInstr {
    LoadU64Disp0(Gpr, Gpr),
    LoadU64Disp8(Gpr, Gpr, u8),
    MovRR64(Gpr, Gpr),
    AddRR64(Gpr, Gpr),
    SubRR64(Gpr, Gpr),
    XorRR64(Gpr, Gpr),
    AndRR64(Gpr, Gpr),
    OrRR64(Gpr, Gpr),
    ShrImm64(Gpr, u8),
    Ret,
}

impl GateInstr {
    pub fn encode(self) -> Vec<u8> {
        let rex = |r_ext: bool, b_ext: bool| -> u8 {
            0x48 | if r_ext { 0x04 } else { 0 } | if b_ext { 0x01 } else { 0 }
        };
        match self {
            Self::LoadU64Disp0(dst, base) => {
                vec![rex(dst.is_ext(), base.is_ext()), 0x8b, (dst.enc3() << 3) | base.enc3()]
            }
            Self::LoadU64Disp8(dst, base, disp8) => {
                vec![
                    rex(dst.is_ext(), base.is_ext()),
                    0x8b,
                    0x40 | (dst.enc3() << 3) | base.enc3(),
                    disp8,
                ]
            }
            Self::MovRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x89, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::AddRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x01, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::SubRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x29, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::XorRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x31, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::AndRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x21, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::OrRR64(dst, src) => {
                vec![rex(src.is_ext(), dst.is_ext()), 0x09, 0xc0 | (src.enc3() << 3) | dst.enc3()]
            }
            Self::ShrImm64(dst, imm) => {
                vec![rex(false, dst.is_ext()), 0xc1, 0xe8 | dst.enc3(), imm]
            }
            Self::Ret => vec![0xc3],
        }
    }
}

/// Emit `ult64Msb(x, y)` into `r9` using `r10`, `r11` as scratch (`x`, `y` preserved unless aliased).
fn push_ult64_into_r9(out: &mut Vec<GateInstr>, x: Gpr, y: Gpr) {
    out.push(GateInstr::MovRR64(Gpr::R9, x));
    out.push(GateInstr::SubRR64(Gpr::R9, y));
    out.push(GateInstr::MovRR64(Gpr::R10, Gpr::R9));
    out.push(GateInstr::XorRR64(Gpr::R10, y));
    out.push(GateInstr::MovRR64(Gpr::R11, x));
    out.push(GateInstr::XorRR64(Gpr::R11, y));
    out.push(GateInstr::AndRR64(Gpr::R10, Gpr::R11));
    out.push(GateInstr::XorRR64(Gpr::R9, Gpr::R10));
    out.push(GateInstr::ShrImm64(Gpr::R9, 63));
}

/// Constant-time ASN.1 DER TLV structural gate (`in[7]` at `[rdi + 0..48]`):
/// - `in[0]`: hdr_flags (bit0: indefinite 0x80, bit1: len_octets>4/0xFF, bit2: high-tag overflow/non-minimal, bit3: leading-zero length)
/// - `in[1]`: is_long_form (0 short, >0 long)
/// - `in[2]`: content_len
/// - `in[3]`: hdr_len
/// - `in[4]`: rem_buf_len
/// - `in[5]`: depth (must be <= 31)
/// - `in[6]`: trailing_bytes (must be 0)
pub fn asn1_der_gate_instrs() -> Vec<GateInstr> {
    let mut v = Vec::with_capacity(48);
    // rax = hdr_flags
    v.push(GateInstr::LoadU64Disp0(Gpr::Rax, Gpr::Rdi));
    // depth >= 32 -> (depth >> 5)
    v.push(GateInstr::LoadU64Disp8(Gpr::Rcx, Gpr::Rdi, 40));
    v.push(GateInstr::ShrImm64(Gpr::Rcx, 5));
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::Rcx));
    // trailing_bytes
    v.push(GateInstr::LoadU64Disp8(Gpr::Rcx, Gpr::Rdi, 48));
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::Rcx));
    // is_long_form -> rsi, content_len -> rdx
    v.push(GateInstr::LoadU64Disp8(Gpr::Rsi, Gpr::Rdi, 8));
    v.push(GateInstr::LoadU64Disp8(Gpr::Rdx, Gpr::Rdi, 16));
    // nz_long in r8 = (((0 - rsi) | rsi) >> 63)
    v.push(GateInstr::XorRR64(Gpr::R8, Gpr::R8));
    v.push(GateInstr::SubRR64(Gpr::R8, Gpr::Rsi));
    v.push(GateInstr::OrRR64(Gpr::R8, Gpr::Rsi));
    v.push(GateInstr::ShrImm64(Gpr::R8, 63));
    // ge128 in r9 = (((0 - (rdx >> 7)) | (rdx >> 7)) >> 63)
    v.push(GateInstr::MovRR64(Gpr::R10, Gpr::Rdx));
    v.push(GateInstr::ShrImm64(Gpr::R10, 7));
    v.push(GateInstr::XorRR64(Gpr::R9, Gpr::R9));
    v.push(GateInstr::SubRR64(Gpr::R9, Gpr::R10));
    v.push(GateInstr::OrRR64(Gpr::R9, Gpr::R10));
    v.push(GateInstr::ShrImm64(Gpr::R9, 63));
    // non_minimal = nz_long & (nz_long ^ ge128)
    v.push(GateInstr::XorRR64(Gpr::R9, Gpr::R8));
    v.push(GateInstr::AndRR64(Gpr::R8, Gpr::R9));
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R8));
    // hdr_len -> rcx, rem_buf_len -> r8
    v.push(GateInstr::LoadU64Disp8(Gpr::Rcx, Gpr::Rdi, 24));
    v.push(GateInstr::LoadU64Disp8(Gpr::R8, Gpr::Rdi, 32));
    // total = hdr_len + content_len -> rsi
    v.push(GateInstr::MovRR64(Gpr::Rsi, Gpr::Rcx));
    v.push(GateInstr::AddRR64(Gpr::Rsi, Gpr::Rdx));
    // add_ovf = ult64Msb(total, hdr_len)
    push_ult64_into_r9(&mut v, Gpr::Rsi, Gpr::Rcx);
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R9));
    // trunc = ult64Msb(rem_buf_len, total)
    push_ult64_into_r9(&mut v, Gpr::R8, Gpr::Rsi);
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R9));
    v.push(GateInstr::Ret);
    v
}

/// Constant-time RFC 8949 §4.2 Canonical CBOR structural gate (`in[7]` at `[rdi + 0..48]`):
/// - `in[0]`: ai_flags (bit0: indefinite ai=31, bit1: reserved ai=28..30, bit2: simple/trailing violation)
/// - `in[1]`: arg_val
/// - `in[2]`: min_canon_val (0 for ai<24, 24 for ai=24, 256 for ai=25, 65536 for ai=26, 2^32 for ai=27)
/// - `in[3]`: hdr_len
/// - `in[4]`: payload_len
/// - `in[5]`: rem_buf_len
/// - `in[6]`: depth (must be <= 31)
pub fn cbor_canon_gate_instrs() -> Vec<GateInstr> {
    let mut v = Vec::with_capacity(48);
    // rax = ai_flags
    v.push(GateInstr::LoadU64Disp0(Gpr::Rax, Gpr::Rdi));
    // depth >= 32 -> (depth >> 5)
    v.push(GateInstr::LoadU64Disp8(Gpr::Rcx, Gpr::Rdi, 48));
    v.push(GateInstr::ShrImm64(Gpr::Rcx, 5));
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::Rcx));
    // arg_val -> rsi, min_canon_val -> rdx
    v.push(GateInstr::LoadU64Disp8(Gpr::Rsi, Gpr::Rdi, 8));
    v.push(GateInstr::LoadU64Disp8(Gpr::Rdx, Gpr::Rdi, 16));
    // non_canon = ult64Msb(arg_val, min_canon_val)
    push_ult64_into_r9(&mut v, Gpr::Rsi, Gpr::Rdx);
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R9));
    // hdr_len -> rcx, payload_len -> rdx, rem_buf_len -> r8
    v.push(GateInstr::LoadU64Disp8(Gpr::Rcx, Gpr::Rdi, 24));
    v.push(GateInstr::LoadU64Disp8(Gpr::Rdx, Gpr::Rdi, 32));
    v.push(GateInstr::LoadU64Disp8(Gpr::R8, Gpr::Rdi, 40));
    // total = hdr_len + payload_len -> rsi
    v.push(GateInstr::MovRR64(Gpr::Rsi, Gpr::Rcx));
    v.push(GateInstr::AddRR64(Gpr::Rsi, Gpr::Rdx));
    // add_ovf = ult64Msb(total, hdr_len)
    push_ult64_into_r9(&mut v, Gpr::Rsi, Gpr::Rcx);
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R9));
    // trunc = ult64Msb(rem_buf_len, total)
    push_ult64_into_r9(&mut v, Gpr::R8, Gpr::Rsi);
    v.push(GateInstr::OrRR64(Gpr::Rax, Gpr::R9));
    v.push(GateInstr::Ret);
    v
}

pub fn encode_gate_bytes(instrs: &[GateInstr]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for ins in instrs {
        bytes.extend_from_slice(&ins.encode());
    }
    bytes
}

/// Pure mathematical oracle matching `NobleAsn1DerByteProof.asn1DerGateSpec`.
pub fn asn1_der_gate_spec(in7: [u64; 7]) -> u64 {
    let [hdr_flags, is_long, content_len, hdr_len, rem_buf, depth, trailing] = in7;
    let deep = depth >> 5;
    let nz_long = ((0u64.wrapping_sub(is_long)) | is_long) >> 63;
    let c_ge128 = content_len >> 7;
    let nz_ge128 = ((0u64.wrapping_sub(c_ge128)) | c_ge128) >> 63;
    let non_minimal = nz_long & (nz_long ^ nz_ge128);
    let total = hdr_len.wrapping_add(content_len);
    let add_ovf = u64::from(total < hdr_len);
    let trunc = u64::from(rem_buf < total);
    hdr_flags | deep | trailing | non_minimal | add_ovf | trunc
}

/// Pure mathematical oracle matching `NobleCborCanonByteProof.cborCanonGateSpec`.
pub fn cbor_canon_gate_spec(in7: [u64; 7]) -> u64 {
    let [ai_flags, arg_val, min_canon_val, hdr_len, payload_len, rem_buf, depth] = in7;
    let deep = depth >> 5;
    let non_canon = u64::from(arg_val < min_canon_val);
    let total = hdr_len.wrapping_add(payload_len);
    let add_ovf = u64::from(total < hdr_len);
    let trunc = u64::from(rem_buf < total);
    ai_flags | deep | non_canon | add_ovf | trunc
}
