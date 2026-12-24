#![forbid(unsafe_code)]
//! Noble SSA GPU (`NSSA-GPU`) Typed Compute Kernel IR, Parser, and Static Verifier.
//!
//! Strictly out of the TCB (`noble-lower`). Provides a genuine `.nssa` source-level GPU compute
//! representation that compiles from the **same parsed, statically typechecked AST** to:
//! - Vulkan SPIR-V 1.5 (`nssa_gpu_spirv`) for Apple M2 Ultra Borealis / Vulkan 1.3 GPUs,
//! - NVIDIA PTX 8.5 `sm_121a` (`nssa_gpu_ptx`) for Blackwell GB10 / CUDA GPUs, and
//! - Deterministic workgroup-level CPU execution (`nssa_gpu_eval`) for translation validation.
//!
//! Every `.nssa` GPU kernel declares its exact ABI (`local_size`, descriptor bindings, workgroup
//! shared arrays) and body in single-static-assignment (SSA) form with structured `if`/`else`
//! selections and structured `loop` blocks with explicit phi-carried state.

use std::collections::{BTreeMap, BTreeSet};

use crate::tensor_kernels::TensorKernelError;

/// Scalar or vector value type in `NSSA-GPU`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GpuType {
    Bool,
    U32,
    F32,
    Vec2,
    Vec4,
    UVec2,
    UVec4,
}

impl GpuType {
    /// Parse a type keyword from `.nssa` source.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "bool" => Some(Self::Bool),
            "u32" => Some(Self::U32),
            "f32" => Some(Self::F32),
            "vec2" => Some(Self::Vec2),
            "vec4" => Some(Self::Vec4),
            "uvec2" => Some(Self::UVec2),
            "uvec4" => Some(Self::UVec4),
            _ => None,
        }
    }

    /// Element byte stride in storage/workgroup memory (std430 / PTX aligned).
    pub fn byte_stride(self) -> u32 {
        match self {
            Self::Bool | Self::U32 | Self::F32 => 4,
            Self::Vec2 | Self::UVec2 => 8,
            Self::Vec4 | Self::UVec4 => 16,
        }
    }

    /// Component scalar type and lane count for vector types.
    pub fn vector_info(self) -> Option<(Self, u32)> {
        match self {
            Self::Vec2 => Some((Self::F32, 2)),
            Self::Vec4 => Some((Self::F32, 4)),
            Self::UVec2 => Some((Self::U32, 2)),
            Self::UVec4 => Some((Self::U32, 4)),
            Self::Bool | Self::U32 | Self::F32 => None,
        }
    }

    /// Whether this type is valid as a storage buffer element type.
    pub fn is_buffer_elem(self) -> bool {
        !matches!(self, Self::Bool)
    }

    /// Whether this type is valid as a workgroup shared array element type.
    pub fn is_wg_elem(self) -> bool {
        matches!(self, Self::U32 | Self::F32 | Self::Vec4)
    }
}

/// Storage buffer binding declaration (`@buf(N) %name : buf<ty>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BufferDecl {
    pub binding: u32,
    pub name: String,
    pub elem_ty: GpuType,
}

/// Workgroup shared memory array declaration (`@wg %name : wg<ty>[len]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkgroupDecl {
    pub name: String,
    pub elem_ty: GpuType,
    pub len: u32,
}

/// GPU thread/workgroup coordinate builtin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GpuBuiltin {
    GlobalIdX,
    GlobalIdY,
    GlobalIdZ,
    WorkgroupIdX,
    WorkgroupIdY,
    WorkgroupIdZ,
    LocalIdX,
    LocalIdY,
    LocalIdZ,
}

/// Unsigned 32-bit binary integer / bitwise operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum U32BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

/// Unsigned 32-bit comparison producing `bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum U32CmpOp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
}

/// 32-bit IEEE-754 floating-point binary operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum F32BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
}

/// 32-bit IEEE-754 floating-point unary operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum F32UnaryOp {
    Neg,
    Exp,
    Log,
    Rsqrt,
    Cos,
    Sin,
    Round,
}

/// 32-bit IEEE-754 floating-point comparison producing `bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum F32CmpOp {
    Ogt,
    Olt,
}

/// Right-hand-side expression of an SSA assignment (`%dst = <expr>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuExpr {
    ConstU32(u32),
    /// Stored as IEEE-754 bit pattern so AST equality & hashing are exact and deterministic.
    ConstF32(u32),
    Builtin(GpuBuiltin),
    /// Load push-constant word `0..4` as `u32`.
    PushConstU32(u32),
    /// Load push-constant word `0..4` and bitcast to `f32`.
    PushConstF32(u32),
    BufLoad {
        buf: String,
        idx: String,
    },
    WgLoad {
        arr: String,
        idx: String,
    },
    U32Bin {
        op: U32BinOp,
        lhs: String,
        rhs: String,
    },
    U32Cmp {
        op: U32CmpOp,
        lhs: String,
        rhs: String,
    },
    F32Bin {
        op: F32BinOp,
        lhs: String,
        rhs: String,
    },
    F32Unary {
        op: F32UnaryOp,
        val: String,
    },
    F32Cmp {
        op: F32CmpOp,
        lhs: String,
        rhs: String,
    },
    F32Fma {
        a: String,
        b: String,
        c: String,
    },
    F32Clamp {
        x: String,
        lo: String,
        hi: String,
    },
    U32ToF32(String),
    F32ToU32(String),
    U32BitcastF32(String),
    F32BitcastU32(String),
    Select {
        cond: String,
        t_val: String,
        f_val: String,
    },
    VecExtract {
        vec: String,
        index: u32,
    },
    Vec2Make(String, String),
    Vec4Make(String, String, String, String),
    SubgroupAddF32(String),
    SubgroupShuffleXorF32 {
        val: String,
        mask: String,
    },
    SubgroupShuffleXorU32 {
        val: String,
        mask: String,
    },
}

/// Loop-carried SSA phi variable declaration (`%name : ty = %init`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopPhi {
    pub name: String,
    pub ty: GpuType,
    pub init: String,
}

/// Loop continuation condition (`while <cmp> %lhs, %rhs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopCond {
    pub op: U32CmpOp,
    pub lhs: String,
    pub rhs: String,
}

/// Statement inside a GPU kernel or nested structured control-flow block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuStmt {
    Assign {
        dst: String,
        expr: GpuExpr,
    },
    BufStore {
        buf: String,
        idx: String,
        val: String,
    },
    WgStore {
        arr: String,
        idx: String,
        val: String,
    },
    BarrierWg,
    If {
        cond: String,
        then_body: Vec<GpuStmt>,
        else_body: Vec<GpuStmt>,
    },
    Loop {
        phis: Vec<LoopPhi>,
        cond: LoopCond,
        body: Vec<GpuStmt>,
        next_vals: Vec<String>,
    },
}

/// Complete parsed & statically verified `NSSA-GPU` compute kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NssaGpuProgram {
    pub name: String,
    pub local_size: [u32; 3],
    pub buffers: Vec<BufferDecl>,
    pub workgroups: Vec<WorkgroupDecl>,
    pub body: Vec<GpuStmt>,
    /// Static type map for every SSA value defined in the program.
    pub value_types: BTreeMap<String, GpuType>,
    /// Canonical BLAKE3 digest of the `.nssa` source bytes.
    pub source_blake3: String,
}

/// Capabilities/features detected statically on a verified `NssaGpuProgram`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GpuFeatureSet {
    pub uses_glsl_ext: bool,
    pub uses_subgroup_add: bool,
    pub uses_subgroup_shuffle: bool,
    pub uses_global_id: bool,
    pub uses_workgroup_id: bool,
    pub uses_local_id: bool,
    pub uses_push_const: bool,
}

impl NssaGpuProgram {
    /// Collect all statically used GPU capabilities/builtins in this kernel.
    pub fn features(&self) -> GpuFeatureSet {
        let mut f = GpuFeatureSet::default();
        collect_stmt_features(&self.body, &mut f);
        f
    }

    /// Look up a declared storage buffer by name.
    pub fn buffer(&self, name: &str) -> Option<&BufferDecl> {
        self.buffers.iter().find(|b| b.name == name)
    }

    /// Look up a declared workgroup array by name.
    pub fn workgroup(&self, name: &str) -> Option<&WorkgroupDecl> {
        self.workgroups.iter().find(|w| w.name == name)
    }
}

fn collect_expr_features(expr: &GpuExpr, f: &mut GpuFeatureSet) {
    match expr {
        GpuExpr::Builtin(b) => match b {
            GpuBuiltin::GlobalIdX | GpuBuiltin::GlobalIdY | GpuBuiltin::GlobalIdZ => {
                f.uses_global_id = true;
            }
            GpuBuiltin::WorkgroupIdX | GpuBuiltin::WorkgroupIdY | GpuBuiltin::WorkgroupIdZ => {
                f.uses_workgroup_id = true;
            }
            GpuBuiltin::LocalIdX | GpuBuiltin::LocalIdY | GpuBuiltin::LocalIdZ => {
                f.uses_local_id = true;
            }
        },
        GpuExpr::PushConstU32(_) | GpuExpr::PushConstF32(_) => f.uses_push_const = true,
        GpuExpr::F32Bin { op: F32BinOp::Min | F32BinOp::Max, .. }
        | GpuExpr::F32Unary {
            op:
                F32UnaryOp::Exp
                | F32UnaryOp::Log
                | F32UnaryOp::Rsqrt
                | F32UnaryOp::Cos
                | F32UnaryOp::Sin
                | F32UnaryOp::Round,
            ..
        }
        | GpuExpr::F32Fma { .. }
        | GpuExpr::F32Clamp { .. } => f.uses_glsl_ext = true,
        GpuExpr::SubgroupAddF32(_) => f.uses_subgroup_add = true,
        GpuExpr::SubgroupShuffleXorF32 { .. } | GpuExpr::SubgroupShuffleXorU32 { .. } => {
            f.uses_subgroup_shuffle = true;
        }
        _ => {}
    }
}

fn collect_stmt_features(stmts: &[GpuStmt], f: &mut GpuFeatureSet) {
    for stmt in stmts {
        match stmt {
            GpuStmt::Assign { expr, .. } => collect_expr_features(expr, f),
            GpuStmt::If { then_body, else_body, .. } => {
                collect_stmt_features(then_body, f);
                collect_stmt_features(else_body, f);
            }
            GpuStmt::Loop { body, .. } => collect_stmt_features(body, f),
            GpuStmt::BufStore { .. } | GpuStmt::WgStore { .. } | GpuStmt::BarrierWg => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Var(String),
    AtIdent(String),
    Num(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Comma,
    Colon,
    Eq,
    Newline,
}

#[derive(Clone, Debug)]
struct SpannedTok {
    tok: Tok,
    line: usize,
}

fn lex_nssa_gpu(src: &str) -> Result<Vec<SpannedTok>, TensorKernelError> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;

    while i < len {
        let b = bytes[i];
        match b {
            b' ' | b'\t' | b'\r' => {
                i += 1;
            }
            b'\n' => {
                out.push(SpannedTok { tok: Tok::Newline, line });
                line += 1;
                i += 1;
            }
            b';' => {
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < len && bytes[i + 1] == b'/' => {
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                out.push(SpannedTok { tok: Tok::LParen, line });
                i += 1;
            }
            b')' => {
                out.push(SpannedTok { tok: Tok::RParen, line });
                i += 1;
            }
            b'{' => {
                out.push(SpannedTok { tok: Tok::LBrace, line });
                i += 1;
            }
            b'}' => {
                out.push(SpannedTok { tok: Tok::RBrace, line });
                i += 1;
            }
            b'[' => {
                out.push(SpannedTok { tok: Tok::LBracket, line });
                i += 1;
            }
            b']' => {
                out.push(SpannedTok { tok: Tok::RBracket, line });
                i += 1;
            }
            b'<' => {
                out.push(SpannedTok { tok: Tok::LAngle, line });
                i += 1;
            }
            b'>' => {
                out.push(SpannedTok { tok: Tok::RAngle, line });
                i += 1;
            }
            b',' => {
                out.push(SpannedTok { tok: Tok::Comma, line });
                i += 1;
            }
            b':' => {
                out.push(SpannedTok { tok: Tok::Colon, line });
                i += 1;
            }
            b'=' => {
                out.push(SpannedTok { tok: Tok::Eq, line });
                i += 1;
            }
            b'%' => {
                let start = i + 1;
                i += 1;
                while i < len && is_ident_cont(bytes[i]) {
                    i += 1;
                }
                if i == start {
                    return Err(parse_err(line, "expected SSA variable name after '%'"));
                }
                let name = src[start..i].to_string();
                out.push(SpannedTok { tok: Tok::Var(name), line });
            }
            b'@' => {
                let start = i + 1;
                i += 1;
                while i < len && is_ident_cont(bytes[i]) {
                    i += 1;
                }
                if i == start {
                    return Err(parse_err(line, "expected symbol name after '@'"));
                }
                let name = src[start..i].to_string();
                out.push(SpannedTok { tok: Tok::AtIdent(name), line });
            }
            b'-' | b'0'..=b'9' => {
                let start = i;
                if b == b'-' {
                    i += 1;
                    // Support `-inf` float literal
                    if src[i..].starts_with("inf")
                        && (i + 3 >= len || !is_ident_cont(bytes[i + 3]))
                    {
                        i += 3;
                        out.push(SpannedTok { tok: Tok::Num("-inf".to_string()), line });
                        continue;
                    }
                    if i >= len || !bytes[i].is_ascii_digit() {
                        return Err(parse_err(line, "expected digit or 'inf' after '-'"));
                    }
                }
                if src[i..].starts_with("0x") || src[i..].starts_with("0X") {
                    i += 2;
                    let hex_start = i;
                    while i < len && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                        i += 1;
                    }
                    if i == hex_start {
                        return Err(parse_err(line, "expected hex digits after '0x'"));
                    }
                } else {
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                    }
                    if i < len && bytes[i] == b'.' {
                        i += 1;
                        while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                    if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
                        i += 1;
                        if i < len && (bytes[i] == b'+' || bytes[i] == b'-') {
                            i += 1;
                        }
                        let exp_start = i;
                        while i < len && bytes[i].is_ascii_digit() {
                            i += 1;
                        }
                        if i == exp_start {
                            return Err(parse_err(line, "expected exponent digits in float literal"));
                        }
                    }
                }
                out.push(SpannedTok { tok: Tok::Num(src[start..i].to_string()), line });
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                i += 1;
                while i < len && (is_ident_cont(bytes[i]) || bytes[i] == b'.') {
                    i += 1;
                }
                out.push(SpannedTok { tok: Tok::Ident(src[start..i].to_string()), line });
            }
            other => {
                return Err(parse_err(
                    line,
                    &format!("unexpected character '{}' (0x{:02x})", other as char, other),
                ));
            }
        }
    }
    Ok(out)
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn parse_err(line: usize, msg: &str) -> TensorKernelError {
    TensorKernelError::SpirvValidation(format!("NSSA-GPU parse error at line {line}: {msg}"))
}

fn verify_err(msg: &str) -> TensorKernelError {
    TensorKernelError::SpirvValidation(format!("NSSA-GPU verification error: {msg}"))
}

// ---------------------------------------------------------------------------
// Recursive-Descent Parser
// ---------------------------------------------------------------------------

struct Parser {
    toks: Vec<SpannedTok>,
    pos: usize,
}

impl Parser {
    fn new(toks: Vec<SpannedTok>) -> Self {
        Self { toks, pos: 0 }
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek_tok(), Some(Tok::Newline)) {
            self.pos += 1;
        }
    }

    fn peek_tok(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|s| &s.tok)
    }

    fn cur_line(&self) -> usize {
        self.toks
            .get(self.pos)
            .or_else(|| self.toks.last())
            .map_or(1, |s| s.line)
    }

    fn next(&mut self) -> Result<SpannedTok, TensorKernelError> {
        let line = self.cur_line();
        if self.pos >= self.toks.len() {
            return Err(parse_err(line, "unexpected end of file"));
        }
        let tok = self.toks[self.pos].clone();
        self.pos += 1;
        Ok(tok)
    }

    fn expect(&mut self, expected: &Tok) -> Result<(), TensorKernelError> {
        let st = self.next()?;
        if &st.tok == expected {
            Ok(())
        } else {
            Err(parse_err(st.line, &format!("expected {:?}, found {:?}", expected, st.tok)))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, usize), TensorKernelError> {
        let st = self.next()?;
        match st.tok {
            Tok::Ident(s) => Ok((s, st.line)),
            other => Err(parse_err(st.line, &format!("expected identifier, found {other:?}"))),
        }
    }

    fn expect_var(&mut self) -> Result<(String, usize), TensorKernelError> {
        let st = self.next()?;
        match st.tok {
            Tok::Var(s) => Ok((s, st.line)),
            other => Err(parse_err(st.line, &format!("expected '%var', found {other:?}"))),
        }
    }

    fn expect_at_ident(&mut self) -> Result<(String, usize), TensorKernelError> {
        let st = self.next()?;
        match st.tok {
            Tok::AtIdent(s) => Ok((s, st.line)),
            other => Err(parse_err(st.line, &format!("expected '@name', found {other:?}"))),
        }
    }

    fn expect_u32(&mut self) -> Result<(u32, usize), TensorKernelError> {
        let st = self.next()?;
        match st.tok {
            Tok::Num(raw) => {
                let v = parse_u32_lit(&raw).ok_or_else(|| {
                    parse_err(st.line, &format!("invalid u32 literal '{raw}'"))
                })?;
                Ok((v, st.line))
            }
            other => Err(parse_err(st.line, &format!("expected u32 literal, found {other:?}"))),
        }
    }

    fn expect_f32_bits(&mut self) -> Result<(u32, usize), TensorKernelError> {
        let st = self.next()?;
        match st.tok {
            Tok::Num(raw) => {
                let bits = parse_f32_lit_bits(&raw).ok_or_else(|| {
                    parse_err(st.line, &format!("invalid f32 literal '{raw}'"))
                })?;
                Ok((bits, st.line))
            }
            other => Err(parse_err(st.line, &format!("expected f32 literal, found {other:?}"))),
        }
    }

    fn parse_program(&mut self, source_blake3: String) -> Result<NssaGpuProgram, TensorKernelError> {
        self.skip_newlines();
        let (kw, line) = self.expect_ident()?;
        if kw != "gpu_kernel" {
            return Err(parse_err(line, &format!("expected 'gpu_kernel', found '{kw}'")));
        }
        let (name, _) = self.expect_at_ident()?;
        let (ls_kw, ls_line) = self.expect_ident()?;
        if ls_kw != "local_size" {
            return Err(parse_err(ls_line, &format!("expected 'local_size', found '{ls_kw}'")));
        }
        self.expect(&Tok::LParen)?;
        let (lx, _) = self.expect_u32()?;
        self.expect(&Tok::Comma)?;
        let (ly, _) = self.expect_u32()?;
        self.expect(&Tok::Comma)?;
        let (lz, _) = self.expect_u32()?;
        self.expect(&Tok::RParen)?;
        self.skip_newlines();
        self.expect(&Tok::LBrace)?;

        let mut buffers = Vec::new();
        let mut workgroups = Vec::new();

        loop {
            self.skip_newlines();
            match self.peek_tok() {
                Some(Tok::AtIdent(tag)) if tag == "buf" => {
                    let _ = self.next()?;
                    self.expect(&Tok::LParen)?;
                    let (binding, _) = self.expect_u32()?;
                    self.expect(&Tok::RParen)?;
                    let (bname, _) = self.expect_var()?;
                    self.expect(&Tok::Colon)?;
                    let (bkw, bline) = self.expect_ident()?;
                    if bkw != "buf" {
                        return Err(parse_err(bline, &format!("expected 'buf<ty>', found '{bkw}'")));
                    }
                    self.expect(&Tok::LAngle)?;
                    let (ty_s, ty_line) = self.expect_ident()?;
                    let elem_ty = GpuType::parse(&ty_s).ok_or_else(|| {
                        parse_err(ty_line, &format!("unknown buffer element type '{ty_s}'"))
                    })?;
                    self.expect(&Tok::RAngle)?;
                    buffers.push(BufferDecl { binding, name: bname, elem_ty });
                }
                Some(Tok::AtIdent(tag)) if tag == "wg" => {
                    let _ = self.next()?;
                    let (wname, _) = self.expect_var()?;
                    self.expect(&Tok::Colon)?;
                    let (wkw, wline) = self.expect_ident()?;
                    if wkw != "wg" {
                        return Err(parse_err(wline, &format!("expected 'wg<ty>[N]', found '{wkw}'")));
                    }
                    self.expect(&Tok::LAngle)?;
                    let (ty_s, ty_line) = self.expect_ident()?;
                    let elem_ty = GpuType::parse(&ty_s).ok_or_else(|| {
                        parse_err(ty_line, &format!("unknown workgroup element type '{ty_s}'"))
                    })?;
                    self.expect(&Tok::RAngle)?;
                    self.expect(&Tok::LBracket)?;
                    let (len, _) = self.expect_u32()?;
                    self.expect(&Tok::RBracket)?;
                    workgroups.push(WorkgroupDecl { name: wname, elem_ty, len });
                }
                _ => break,
            }
        }

        let body = self.parse_block_stmts(false)?;
        self.expect(&Tok::RBrace)?;
        self.skip_newlines();
        if self.pos != self.toks.len() {
            return Err(parse_err(self.cur_line(), "unexpected trailing tokens after kernel '}'"));
        }

        let mut prog = NssaGpuProgram {
            name,
            local_size: [lx, ly, lz],
            buffers,
            workgroups,
            body,
            value_types: BTreeMap::new(),
            source_blake3,
        };
        verify_program(&mut prog)?;
        Ok(prog)
    }

    fn parse_block_stmts(&mut self, stop_on_continue: bool) -> Result<Vec<GpuStmt>, TensorKernelError> {
        let mut stmts = Vec::new();
        loop {
            self.skip_newlines();
            match self.peek_tok() {
                Some(Tok::RBrace) | None => break,
                Some(Tok::Ident(kw)) if stop_on_continue && kw == "next" => break,
                Some(Tok::Var(_)) => {
                    let (dst, _) = self.expect_var()?;
                    self.expect(&Tok::Eq)?;
                    let expr = self.parse_expr()?;
                    stmts.push(GpuStmt::Assign { dst, expr });
                }
                Some(Tok::Ident(_)) => {
                    let (kw, line) = self.expect_ident()?;
                    match kw.as_str() {
                        "buf.store" => {
                            let (buf, _) = self.expect_var()?;
                            self.expect(&Tok::LBracket)?;
                            let (idx, _) = self.expect_var()?;
                            self.expect(&Tok::RBracket)?;
                            self.expect(&Tok::Comma)?;
                            let (val, _) = self.expect_var()?;
                            stmts.push(GpuStmt::BufStore { buf, idx, val });
                        }
                        "wg.store" => {
                            let (arr, _) = self.expect_var()?;
                            self.expect(&Tok::LBracket)?;
                            let (idx, _) = self.expect_var()?;
                            self.expect(&Tok::RBracket)?;
                            self.expect(&Tok::Comma)?;
                            let (val, _) = self.expect_var()?;
                            stmts.push(GpuStmt::WgStore { arr, idx, val });
                        }
                        "gpu.barrier.wg" => {
                            stmts.push(GpuStmt::BarrierWg);
                        }
                        "if" => {
                            let (cond, _) = self.expect_var()?;
                            self.skip_newlines();
                            self.expect(&Tok::LBrace)?;
                            let then_body = self.parse_block_stmts(false)?;
                            self.expect(&Tok::RBrace)?;
                            self.skip_newlines();
                            let else_body = if matches!(
                                self.peek_tok(),
                                Some(Tok::Ident(s)) if s == "else"
                            ) {
                                let _ = self.next()?;
                                self.skip_newlines();
                                self.expect(&Tok::LBrace)?;
                                let eb = self.parse_block_stmts(false)?;
                                self.expect(&Tok::RBrace)?;
                                eb
                            } else {
                                Vec::new()
                            };
                            stmts.push(GpuStmt::If { cond, then_body, else_body });
                        }
                        "for" => {
                            self.expect(&Tok::LParen)?;
                            let mut phis = Vec::new();
                            if !matches!(self.peek_tok(), Some(Tok::RParen)) {
                                loop {
                                    let (pname, _) = self.expect_var()?;
                                    self.expect(&Tok::Colon)?;
                                    let (ty_s, ty_line) = self.expect_ident()?;
                                    let ty = GpuType::parse(&ty_s).ok_or_else(|| {
                                        parse_err(ty_line, &format!("unknown phi type '{ty_s}'"))
                                    })?;
                                    self.expect(&Tok::Eq)?;
                                    let (init, _) = self.expect_var()?;
                                    phis.push(LoopPhi { name: pname, ty, init });
                                    if matches!(self.peek_tok(), Some(Tok::Comma)) {
                                        let _ = self.next()?;
                                    } else {
                                        break;
                                    }
                                }
                            }
                            self.expect(&Tok::RParen)?;
                            let (wkw, wline) = self.expect_ident()?;
                            if wkw != "bounded" {
                                return Err(parse_err(
                                    wline,
                                    &format!("expected 'bounded' in for header, found '{wkw}'"),
                                ));
                            }
                            let (cmp_s, cmp_line) = self.expect_ident()?;
                            let op = parse_u32_cmp(&cmp_s).ok_or_else(|| {
                                parse_err(
                                    cmp_line,
                                    &format!("expected u32 comparison op after 'bounded', found '{cmp_s}'"),
                                )
                            })?;
                            let (lhs, _) = self.expect_var()?;
                            self.expect(&Tok::Comma)?;
                            let (rhs, _) = self.expect_var()?;
                            self.skip_newlines();
                            self.expect(&Tok::LBrace)?;
                            let body = self.parse_block_stmts(true)?;
                            self.skip_newlines();
                            let (ckw, cline) = self.expect_ident()?;
                            if ckw != "next" {
                                return Err(parse_err(
                                    cline,
                                    &format!("expected 'next (...)' at end of bounded for, found '{ckw}'"),
                                ));
                            }
                            self.expect(&Tok::LParen)?;
                            let mut next_vals = Vec::new();
                            if !matches!(self.peek_tok(), Some(Tok::RParen)) {
                                loop {
                                    let (nv, _) = self.expect_var()?;
                                    next_vals.push(nv);
                                    if matches!(self.peek_tok(), Some(Tok::Comma)) {
                                        let _ = self.next()?;
                                    } else {
                                        break;
                                    }
                                }
                            }
                            self.expect(&Tok::RParen)?;
                            self.skip_newlines();
                            self.expect(&Tok::RBrace)?;
                            stmts.push(GpuStmt::Loop {
                                phis,
                                cond: LoopCond { op, lhs, rhs },
                                body,
                                next_vals,
                            });
                        }
                        other => {
                            return Err(parse_err(line, &format!("unexpected statement '{other}'")));
                        }
                    }
                }
                Some(other) => {
                    return Err(parse_err(
                        self.cur_line(),
                        &format!("unexpected token {other:?} in statement"),
                    ));
                }
            }
        }
        Ok(stmts)
    }

    fn parse_expr(&mut self) -> Result<GpuExpr, TensorKernelError> {
        let (op, line) = self.expect_ident()?;
        match op.as_str() {
            "const.u32" => {
                let (v, _) = self.expect_u32()?;
                Ok(GpuExpr::ConstU32(v))
            }
            "const.f32" => {
                let (bits, _) = self.expect_f32_bits()?;
                Ok(GpuExpr::ConstF32(bits))
            }
            "gpu.gid.x" => Ok(GpuExpr::Builtin(GpuBuiltin::GlobalIdX)),
            "gpu.gid.y" => Ok(GpuExpr::Builtin(GpuBuiltin::GlobalIdY)),
            "gpu.gid.z" => Ok(GpuExpr::Builtin(GpuBuiltin::GlobalIdZ)),
            "gpu.wg_id.x" => Ok(GpuExpr::Builtin(GpuBuiltin::WorkgroupIdX)),
            "gpu.wg_id.y" => Ok(GpuExpr::Builtin(GpuBuiltin::WorkgroupIdY)),
            "gpu.wg_id.z" => Ok(GpuExpr::Builtin(GpuBuiltin::WorkgroupIdZ)),
            "gpu.lid.x" => Ok(GpuExpr::Builtin(GpuBuiltin::LocalIdX)),
            "gpu.lid.y" => Ok(GpuExpr::Builtin(GpuBuiltin::LocalIdY)),
            "gpu.lid.z" => Ok(GpuExpr::Builtin(GpuBuiltin::LocalIdZ)),
            "pc.u32" => {
                let (slot, _) = self.expect_u32()?;
                Ok(GpuExpr::PushConstU32(slot))
            }
            "pc.f32" => {
                let (slot, _) = self.expect_u32()?;
                Ok(GpuExpr::PushConstF32(slot))
            }
            "buf.load" => {
                let (buf, _) = self.expect_var()?;
                self.expect(&Tok::LBracket)?;
                let (idx, _) = self.expect_var()?;
                self.expect(&Tok::RBracket)?;
                Ok(GpuExpr::BufLoad { buf, idx })
            }
            "wg.load" => {
                let (arr, _) = self.expect_var()?;
                self.expect(&Tok::LBracket)?;
                let (idx, _) = self.expect_var()?;
                self.expect(&Tok::RBracket)?;
                Ok(GpuExpr::WgLoad { arr, idx })
            }
            "u32.add" => self.parse_u32_bin(U32BinOp::Add),
            "u32.sub" => self.parse_u32_bin(U32BinOp::Sub),
            "u32.mul" => self.parse_u32_bin(U32BinOp::Mul),
            "u32.and" => self.parse_u32_bin(U32BinOp::And),
            "u32.or" => self.parse_u32_bin(U32BinOp::Or),
            "u32.xor" => self.parse_u32_bin(U32BinOp::Xor),
            "u32.shl" => self.parse_u32_bin(U32BinOp::Shl),
            "u32.shr" => self.parse_u32_bin(U32BinOp::Shr),
            "u32.eq" => self.parse_u32_cmp_expr(U32CmpOp::Eq),
            "u32.ne" => self.parse_u32_cmp_expr(U32CmpOp::Ne),
            "u32.ult" => self.parse_u32_cmp_expr(U32CmpOp::Ult),
            "u32.ule" => self.parse_u32_cmp_expr(U32CmpOp::Ule),
            "u32.ugt" => self.parse_u32_cmp_expr(U32CmpOp::Ugt),
            "u32.uge" => self.parse_u32_cmp_expr(U32CmpOp::Uge),
            "f32.add" => self.parse_f32_bin(F32BinOp::Add),
            "f32.sub" => self.parse_f32_bin(F32BinOp::Sub),
            "f32.mul" => self.parse_f32_bin(F32BinOp::Mul),
            "f32.div" => self.parse_f32_bin(F32BinOp::Div),
            "f32.min" => self.parse_f32_bin(F32BinOp::Min),
            "f32.max" => self.parse_f32_bin(F32BinOp::Max),
            "f32.neg" => Ok(GpuExpr::F32Unary { op: F32UnaryOp::Neg, val: self.expect_var()?.0 }),
            "f32.exp" => Ok(GpuExpr::F32Unary { op: F32UnaryOp::Exp, val: self.expect_var()?.0 }),
            "f32.log" => Ok(GpuExpr::F32Unary { op: F32UnaryOp::Log, val: self.expect_var()?.0 }),
            "f32.rsqrt" => {
                Ok(GpuExpr::F32Unary { op: F32UnaryOp::Rsqrt, val: self.expect_var()?.0 })
            }
            "f32.cos" => Ok(GpuExpr::F32Unary { op: F32UnaryOp::Cos, val: self.expect_var()?.0 }),
            "f32.sin" => Ok(GpuExpr::F32Unary { op: F32UnaryOp::Sin, val: self.expect_var()?.0 }),
            "f32.round" => {
                Ok(GpuExpr::F32Unary { op: F32UnaryOp::Round, val: self.expect_var()?.0 })
            }
            "f32.ogt" => self.parse_f32_cmp_expr(F32CmpOp::Ogt),
            "f32.olt" => self.parse_f32_cmp_expr(F32CmpOp::Olt),
            "f32.fma" => {
                let (a, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (b, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (c, _) = self.expect_var()?;
                Ok(GpuExpr::F32Fma { a, b, c })
            }
            "f32.clamp" => {
                let (x, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (lo, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (hi, _) = self.expect_var()?;
                Ok(GpuExpr::F32Clamp { x, lo, hi })
            }
            "u32.to_f32" => Ok(GpuExpr::U32ToF32(self.expect_var()?.0)),
            "f32.to_u32" => Ok(GpuExpr::F32ToU32(self.expect_var()?.0)),
            "u32.bitcast_f32" => Ok(GpuExpr::U32BitcastF32(self.expect_var()?.0)),
            "f32.bitcast_u32" => Ok(GpuExpr::F32BitcastU32(self.expect_var()?.0)),
            "select" => {
                let (cond, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (t_val, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (f_val, _) = self.expect_var()?;
                Ok(GpuExpr::Select { cond, t_val, f_val })
            }
            "vec.extract" => {
                let (vec, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (index, _) = self.expect_u32()?;
                Ok(GpuExpr::VecExtract { vec, index })
            }
            "vec2.make" => {
                let (a, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (b, _) = self.expect_var()?;
                Ok(GpuExpr::Vec2Make(a, b))
            }
            "vec4.make" => {
                let (a, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (b, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (c, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (d, _) = self.expect_var()?;
                Ok(GpuExpr::Vec4Make(a, b, c, d))
            }
            "subgroup.add.f32" => Ok(GpuExpr::SubgroupAddF32(self.expect_var()?.0)),
            "subgroup.shuffle_xor.f32" => {
                let (val, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (mask, _) = self.expect_var()?;
                Ok(GpuExpr::SubgroupShuffleXorF32 { val, mask })
            }
            "subgroup.shuffle_xor.u32" => {
                let (val, _) = self.expect_var()?;
                self.expect(&Tok::Comma)?;
                let (mask, _) = self.expect_var()?;
                Ok(GpuExpr::SubgroupShuffleXorU32 { val, mask })
            }
            other => Err(parse_err(line, &format!("unknown expression opcode '{other}'"))),
        }
    }

    fn parse_u32_bin(&mut self, op: U32BinOp) -> Result<GpuExpr, TensorKernelError> {
        let (lhs, _) = self.expect_var()?;
        self.expect(&Tok::Comma)?;
        let (rhs, _) = self.expect_var()?;
        Ok(GpuExpr::U32Bin { op, lhs, rhs })
    }

    fn parse_u32_cmp_expr(&mut self, op: U32CmpOp) -> Result<GpuExpr, TensorKernelError> {
        let (lhs, _) = self.expect_var()?;
        self.expect(&Tok::Comma)?;
        let (rhs, _) = self.expect_var()?;
        Ok(GpuExpr::U32Cmp { op, lhs, rhs })
    }

    fn parse_f32_bin(&mut self, op: F32BinOp) -> Result<GpuExpr, TensorKernelError> {
        let (lhs, _) = self.expect_var()?;
        self.expect(&Tok::Comma)?;
        let (rhs, _) = self.expect_var()?;
        Ok(GpuExpr::F32Bin { op, lhs, rhs })
    }

    fn parse_f32_cmp_expr(&mut self, op: F32CmpOp) -> Result<GpuExpr, TensorKernelError> {
        let (lhs, _) = self.expect_var()?;
        self.expect(&Tok::Comma)?;
        let (rhs, _) = self.expect_var()?;
        Ok(GpuExpr::F32Cmp { op, lhs, rhs })
    }
}

fn parse_u32_cmp(s: &str) -> Option<U32CmpOp> {
    match s {
        "u32.eq" => Some(U32CmpOp::Eq),
        "u32.ne" => Some(U32CmpOp::Ne),
        "u32.ult" => Some(U32CmpOp::Ult),
        "u32.ule" => Some(U32CmpOp::Ule),
        "u32.ugt" => Some(U32CmpOp::Ugt),
        "u32.uge" => Some(U32CmpOp::Uge),
        _ => None,
    }
}

fn parse_u32_lit(raw: &str) -> Option<u32> {
    let cleaned = raw.replace('_', "");
    if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16).ok()
    } else {
        cleaned.parse::<u32>().ok()
    }
}

fn parse_f32_lit_bits(raw: &str) -> Option<u32> {
    if raw == "-inf" {
        return Some(f32::NEG_INFINITY.to_bits());
    }
    let cleaned = raw.replace('_', "");
    if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16).ok()
    } else {
        cleaned.parse::<f32>().ok().map(f32::to_bits)
    }
}

// ---------------------------------------------------------------------------
// Static SSA, Binding, Bounds, & Type Verifier
// ---------------------------------------------------------------------------

struct VerifyCtx<'a> {
    buf_types: BTreeMap<&'a str, GpuType>,
    wg_types: BTreeMap<&'a str, GpuType>,
    all_defs: BTreeSet<String>,
    all_types: BTreeMap<String, GpuType>,
}

impl<'a> VerifyCtx<'a> {
    fn define(
        &mut self,
        scope: &mut BTreeMap<String, GpuType>,
        name: &str,
        ty: GpuType,
    ) -> Result<(), TensorKernelError> {
        if !self.all_defs.insert(name.to_string()) {
            return Err(verify_err(&format!("duplicate SSA definition '%{name}'")));
        }
        scope.insert(name.to_string(), ty);
        self.all_types.insert(name.to_string(), ty);
        Ok(())
    }

    fn require_var(
        &self,
        scope: &BTreeMap<String, GpuType>,
        name: &str,
    ) -> Result<GpuType, TensorKernelError> {
        scope
            .get(name)
            .copied()
            .ok_or_else(|| verify_err(&format!("undeclared or out-of-scope SSA value '%{name}'")))
    }

    fn require_ty(
        &self,
        scope: &BTreeMap<String, GpuType>,
        name: &str,
        expected: GpuType,
    ) -> Result<(), TensorKernelError> {
        let actual = self.require_var(scope, name)?;
        if actual != expected {
            return Err(verify_err(&format!(
                "type mismatch for '%{name}': expected {expected:?}, got {actual:?}"
            )));
        }
        Ok(())
    }

    fn verify_expr(
        &self,
        scope: &BTreeMap<String, GpuType>,
        expr: &GpuExpr,
    ) -> Result<GpuType, TensorKernelError> {
        match expr {
            GpuExpr::ConstU32(_) | GpuExpr::Builtin(_) => Ok(GpuType::U32),
            GpuExpr::ConstF32(_) => Ok(GpuType::F32),
            GpuExpr::PushConstU32(slot) => {
                if *slot >= 4 {
                    return Err(verify_err(&format!("push-constant slot {slot} out of range 0..4")));
                }
                Ok(GpuType::U32)
            }
            GpuExpr::PushConstF32(slot) => {
                if *slot >= 4 {
                    return Err(verify_err(&format!("push-constant slot {slot} out of range 0..4")));
                }
                Ok(GpuType::F32)
            }
            GpuExpr::BufLoad { buf, idx } => {
                self.require_ty(scope, idx, GpuType::U32)?;
                self.buf_types
                    .get(buf.as_str())
                    .copied()
                    .ok_or_else(|| verify_err(&format!("undeclared buffer '%{buf}'")))
            }
            GpuExpr::WgLoad { arr, idx } => {
                self.require_ty(scope, idx, GpuType::U32)?;
                self.wg_types
                    .get(arr.as_str())
                    .copied()
                    .ok_or_else(|| verify_err(&format!("undeclared workgroup array '%{arr}'")))
            }
            GpuExpr::U32Bin { lhs, rhs, .. } => {
                self.require_ty(scope, lhs, GpuType::U32)?;
                self.require_ty(scope, rhs, GpuType::U32)?;
                Ok(GpuType::U32)
            }
            GpuExpr::U32Cmp { lhs, rhs, .. } => {
                self.require_ty(scope, lhs, GpuType::U32)?;
                self.require_ty(scope, rhs, GpuType::U32)?;
                Ok(GpuType::Bool)
            }
            GpuExpr::F32Bin { lhs, rhs, .. } => {
                self.require_ty(scope, lhs, GpuType::F32)?;
                self.require_ty(scope, rhs, GpuType::F32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::F32Unary { val, .. } => {
                self.require_ty(scope, val, GpuType::F32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::F32Cmp { lhs, rhs, .. } => {
                self.require_ty(scope, lhs, GpuType::F32)?;
                self.require_ty(scope, rhs, GpuType::F32)?;
                Ok(GpuType::Bool)
            }
            GpuExpr::F32Fma { a, b, c } => {
                self.require_ty(scope, a, GpuType::F32)?;
                self.require_ty(scope, b, GpuType::F32)?;
                self.require_ty(scope, c, GpuType::F32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::F32Clamp { x, lo, hi } => {
                self.require_ty(scope, x, GpuType::F32)?;
                self.require_ty(scope, lo, GpuType::F32)?;
                self.require_ty(scope, hi, GpuType::F32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::U32ToF32(v) | GpuExpr::U32BitcastF32(v) => {
                self.require_ty(scope, v, GpuType::U32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::F32ToU32(v) | GpuExpr::F32BitcastU32(v) => {
                self.require_ty(scope, v, GpuType::F32)?;
                Ok(GpuType::U32)
            }
            GpuExpr::Select { cond, t_val, f_val } => {
                self.require_ty(scope, cond, GpuType::Bool)?;
                let tt = self.require_var(scope, t_val)?;
                let ft = self.require_var(scope, f_val)?;
                if tt != ft {
                    return Err(verify_err(&format!(
                        "select branch types differ: {tt:?} vs {ft:?}"
                    )));
                }
                if !matches!(tt, GpuType::U32 | GpuType::F32) {
                    return Err(verify_err(&format!(
                        "select only supports scalar u32/f32, got {tt:?}"
                    )));
                }
                Ok(tt)
            }
            GpuExpr::VecExtract { vec, index } => {
                let vt = self.require_var(scope, vec)?;
                let (elem, count) = vt.vector_info().ok_or_else(|| {
                    verify_err(&format!("vec.extract requires vector operand, got {vt:?}"))
                })?;
                if *index >= count {
                    return Err(verify_err(&format!(
                        "vec.extract index {index} out of bounds for {vt:?} (len {count})"
                    )));
                }
                Ok(elem)
            }
            GpuExpr::Vec2Make(a, b) => {
                self.require_ty(scope, a, GpuType::F32)?;
                self.require_ty(scope, b, GpuType::F32)?;
                Ok(GpuType::Vec2)
            }
            GpuExpr::Vec4Make(a, b, c, d) => {
                self.require_ty(scope, a, GpuType::F32)?;
                self.require_ty(scope, b, GpuType::F32)?;
                self.require_ty(scope, c, GpuType::F32)?;
                self.require_ty(scope, d, GpuType::F32)?;
                Ok(GpuType::Vec4)
            }
            GpuExpr::SubgroupAddF32(v) => {
                self.require_ty(scope, v, GpuType::F32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::SubgroupShuffleXorF32 { val, mask } => {
                self.require_ty(scope, val, GpuType::F32)?;
                self.require_ty(scope, mask, GpuType::U32)?;
                Ok(GpuType::F32)
            }
            GpuExpr::SubgroupShuffleXorU32 { val, mask } => {
                self.require_ty(scope, val, GpuType::U32)?;
                self.require_ty(scope, mask, GpuType::U32)?;
                Ok(GpuType::U32)
            }
        }
    }

    fn verify_block(
        &mut self,
        scope: &mut BTreeMap<String, GpuType>,
        stmts: &[GpuStmt],
    ) -> Result<(), TensorKernelError> {
        for stmt in stmts {
            match stmt {
                GpuStmt::Assign { dst, expr } => {
                    let ty = self.verify_expr(scope, expr)?;
                    self.define(scope, dst, ty)?;
                }
                GpuStmt::BufStore { buf, idx, val } => {
                    self.require_ty(scope, idx, GpuType::U32)?;
                    let ety = self
                        .buf_types
                        .get(buf.as_str())
                        .copied()
                        .ok_or_else(|| verify_err(&format!("undeclared buffer '%{buf}'")))?;
                    self.require_ty(scope, val, ety)?;
                }
                GpuStmt::WgStore { arr, idx, val } => {
                    self.require_ty(scope, idx, GpuType::U32)?;
                    let ety = self
                        .wg_types
                        .get(arr.as_str())
                        .copied()
                        .ok_or_else(|| {
                            verify_err(&format!("undeclared workgroup array '%{arr}'"))
                        })?;
                    self.require_ty(scope, val, ety)?;
                }
                GpuStmt::BarrierWg => {}
                GpuStmt::If { cond, then_body, else_body } => {
                    self.require_ty(scope, cond, GpuType::Bool)?;
                    let mut then_scope = scope.clone();
                    self.verify_block(&mut then_scope, then_body)?;
                    let mut else_scope = scope.clone();
                    self.verify_block(&mut else_scope, else_body)?;
                }
                GpuStmt::Loop { phis, cond, body, next_vals } => {
                    if phis.len() != next_vals.len() {
                        return Err(verify_err(&format!(
                            "loop phi count ({}) != continue value count ({})",
                            phis.len(),
                            next_vals.len()
                        )));
                    }
                    // Verify initializers in outer scope first.
                    for phi in phis {
                        if !matches!(phi.ty, GpuType::U32 | GpuType::F32) {
                            return Err(verify_err(&format!(
                                "loop phi '%{}' must be scalar u32/f32, got {:?}",
                                phi.name, phi.ty
                            )));
                        }
                        self.require_ty(scope, &phi.init, phi.ty)?;
                    }
                    // Define phi variables in the enclosing scope too (header dominates merge).
                    for phi in phis {
                        self.define(scope, &phi.name, phi.ty)?;
                    }
                    self.require_ty(scope, &cond.lhs, GpuType::U32)?;
                    self.require_ty(scope, &cond.rhs, GpuType::U32)?;

                    let mut body_scope = scope.clone();
                    self.verify_block(&mut body_scope, body)?;
                    for (phi, nxt) in phis.iter().zip(next_vals.iter()) {
                        self.require_ty(&body_scope, nxt, phi.ty)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn verify_program(prog: &mut NssaGpuProgram) -> Result<(), TensorKernelError> {
    if prog.name.is_empty() {
        return Err(verify_err("kernel name must be non-empty"));
    }
    let [lx, ly, lz] = prog.local_size;
    if lx == 0 || ly == 0 || lz == 0 {
        return Err(verify_err("local_size dimensions must be > 0"));
    }
    let wg_threads = lx
        .checked_mul(ly)
        .and_then(|v| v.checked_mul(lz))
        .ok_or_else(|| verify_err("local_size product overflow"))?;
    if wg_threads > 1024 {
        return Err(verify_err(&format!(
            "local_size total threads {wg_threads} exceeds Vulkan/CUDA 1024 limit"
        )));
    }

    let mut seen_bindings = BTreeSet::new();
    let mut buf_types = BTreeMap::new();
    for b in &prog.buffers {
        if !b.elem_ty.is_buffer_elem() {
            return Err(verify_err(&format!(
                "buffer '%{}' has invalid element type {:?}",
                b.name, b.elem_ty
            )));
        }
        if !seen_bindings.insert(b.binding) {
            return Err(verify_err(&format!("duplicate @buf binding index {}", b.binding)));
        }
        if buf_types.insert(b.name.as_str(), b.elem_ty).is_some() {
            return Err(verify_err(&format!("duplicate buffer name '%{}'", b.name)));
        }
    }

    let mut wg_types = BTreeMap::new();
    for w in &prog.workgroups {
        if !w.elem_ty.is_wg_elem() {
            return Err(verify_err(&format!(
                "workgroup array '%{}' has unsupported element type {:?}",
                w.name, w.elem_ty
            )));
        }
        if w.len == 0 || w.len > 16_384 {
            return Err(verify_err(&format!(
                "workgroup array '%{}' length {} out of range 1..=16384",
                w.name, w.len
            )));
        }
        if wg_types.insert(w.name.as_str(), w.elem_ty).is_some() {
            return Err(verify_err(&format!("duplicate workgroup array '%{}'", w.name)));
        }
    }

    let mut ctx = VerifyCtx {
        buf_types,
        wg_types,
        all_defs: BTreeSet::new(),
        all_types: BTreeMap::new(),
    };
    let mut root_scope = BTreeMap::new();
    ctx.verify_block(&mut root_scope, &prog.body)?;
    prog.value_types = ctx.all_types;
    Ok(())
}

/// Instantiate a parameterized `.nssa.gpu` template by substituting `{{KEY}}` placeholders
/// before static parsing & typechecking.
pub fn instantiate_nssa_gpu_template(template: &str, params: &[(&str, &str)]) -> String {
    let mut out = template.to_string();
    for (k, v) in params {
        let needle = format!("{{{{{k}}}}}");
        out = out.replace(&needle, v);
    }
    out
}

/// Parse and statically verify an `NSSA-GPU` (`.nssa.gpu`) compute kernel source string.
pub fn parse_nssa_gpu(src: &str) -> Result<NssaGpuProgram, TensorKernelError> {
    let source_blake3 = blake3::hash(src.as_bytes()).to_hex().to_string();
    let toks = lex_nssa_gpu(src)?;
    let mut parser = Parser::new(toks);
    parser.parse_program(source_blake3)
}
