#![forbid(unsafe_code)]
//! Minimal canonical `StoreWorld` AST types, validated `Blake3Hex` digest newtype, and
//! private-witness definite-assignment-checked `StoreWorldSsaProgram`.

use alloc::{boxed::Box, format, string::{String, ToString}, vec::Vec};
use core::fmt;
use crate::merkle::{decode_hex_bytes, encode_hex_bytes};

pub const MAX_STORE_WORLD_SSA_BYTES: usize = 1024 * 1024;
pub const MAX_SW_NESTING_DEPTH: usize = 64;
pub const MAX_SW_SLOTS: usize = 16_384;
pub const MAX_SW_FRAME_BYTES: usize = 1024 * 1024;
pub const MAX_SW_STATIC_STACK_BYTES: usize = (1 << 20) - 1;
pub const MAX_SW_CALL_DEPTH: usize = 64;
pub const MAX_SPEC_DEPTH: usize = 32;
pub const MAX_SPEC_ANNOTATIONS: usize = 256;

/// Structured fail-closed error carrying a machine-checkable error code (`E_SW_*` / `E_CALL_*`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstError {
    pub code: String,
    pub message: String,
}

impl AstError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self { code: code.into(), message: message.into() }
    }
}

impl fmt::Display for AstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for AstError {}

/// Strictly validated 64-character lowercase hexadecimal BLAKE3 digest (`[0-9a-f]{64}`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex(String);

impl Blake3Hex {
    pub fn parse(raw: &str) -> Result<Self, AstError> {
        if raw.len() != 64 || !raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(AstError::new(
                "E_INVALID_BLAKE3_HEX",
                format!(
                    "expected 64-char lowercase hex BLAKE3 digest, got length {} (`{}`)",
                    raw.len(),
                    raw.chars().take(32).collect::<String>()
                ),
            ));
        }
        Ok(Self(raw.to_string()))
    }

    pub fn from_digest_bytes(bytes: &[u8; 32]) -> Self { Self(encode_hex_bytes(bytes)) }
    pub fn as_str(&self) -> &str { &self.0 }
    pub fn as_bytes(&self) -> &[u8] { self.0.as_bytes() }

    pub fn to_bytes_32(&self) -> Result<[u8; 32], AstError> {
        decode_hex_bytes(&self.0)?.try_into().map_err(|_| {
            AstError::new("E_INVALID_BLAKE3_HEX", format!("expected 32-byte BLAKE3 digest, got `{}`", self.0))
        })
    }
}

impl fmt::Display for Blake3Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) }
}
impl AsRef<str> for Blake3Hex {
    fn as_ref(&self) -> &str { &self.0 }
}
impl PartialEq<str> for Blake3Hex {
    fn eq(&self, other: &str) -> bool { self.0 == other }
}
impl PartialEq<&str> for Blake3Hex {
    fn eq(&self, other: &&str) -> bool { self.0 == *other }
}
impl PartialEq<String> for Blake3Hex {
    fn eq(&self, other: &String) -> bool { self.0 == *other }
}

/// Closed byte-order selector replacing raw `bool` parameters in load/store parsing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrder {
    LittleEndian,
    BigEndian,
}

/// 64-bit scalar binary operations mirroring `NobleBaseDefs.ScalarBinOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarBinOp {
    Add, Sub, Mul, Band, Bor, Bxor, Shl, Shr, Eq, Ne, Ult, Ule, Slt, Sle,
}

impl ScalarBinOp {
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Add => ".add", Self::Sub => ".sub", Self::Mul => ".mul",
            Self::Band => ".band", Self::Bor => ".bor", Self::Bxor => ".bxor",
            Self::Shl => ".shl", Self::Shr => ".shr", Self::Eq => ".eq",
            Self::Ne => ".ne", Self::Ult => ".ult", Self::Ule => ".ule",
            Self::Slt => ".slt", Self::Sle => ".sle",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1, Self::Sub => 2, Self::Mul => 3, Self::Band => 4,
            Self::Bor => 5, Self::Bxor => 6, Self::Shl => 7, Self::Shr => 8,
            Self::Eq => 9, Self::Ne => 10, Self::Ult => 11, Self::Ule => 12,
            Self::Slt => 13, Self::Sle => 14,
        }
    }
}

/// Width selector for memory loads (`NobleBaseDefs.LoadWidth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadWidth { U8, U16, U32, U64 }

impl LoadWidth {
    pub const fn lean_ctor(self) -> &'static str {
        match self { Self::U8 => ".u8", Self::U16 => ".u16", Self::U32 => ".u32", Self::U64 => ".u64" }
    }
    pub const fn canonical_tag(self) -> u8 {
        match self { Self::U8 => 1, Self::U16 => 2, Self::U32 => 3, Self::U64 => 4 }
    }
    pub const fn byte_len(self) -> usize {
        match self { Self::U8 => 1, Self::U16 => 2, Self::U32 => 4, Self::U64 => 8 }
    }
}

/// Width selector for mutable little-endian and packed big-endian stores (`NobleBaseDefs.StoreWidth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreWidth { U8, U16, U32, U64 }

impl StoreWidth {
    pub const fn lean_ctor(self) -> &'static str {
        match self { Self::U8 => ".u8", Self::U16 => ".u16", Self::U32 => ".u32", Self::U64 => ".u64" }
    }
    pub const fn canonical_tag(self) -> u8 {
        match self { Self::U8 => 1, Self::U16 => 2, Self::U32 => 3, Self::U64 => 4 }
    }
    pub const fn byte_len(self) -> usize {
        match self { Self::U8 => 1, Self::U16 => 2, Self::U32 => 4, Self::U64 => 8 }
    }
}

/// Memory region class tag on every load/store (`NobleBaseDefs.MemRegionClass`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemRegionClass { Ram, MmioVolatile }

impl MemRegionClass {
    pub const fn lean_ctor(self) -> &'static str {
        match self { Self::Ram => ".ram", Self::MmioVolatile => ".mmioVolatile" }
    }
    pub const fn canonical_tag(self) -> u8 {
        match self { Self::Ram => 1, Self::MmioVolatile => 2 }
    }
}

/// Built-in formally proved leaf kernel identities matching `noble_ssa::nssa_call_ir::BuiltinCalleeKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8, BytesEqAvx512, Rfc1071CksumU8, RespIndexLfAvx512,
    K1BaseScalar, K1FastBitmask, K1Avx2Lut,
}

impl BuiltinCalleeKind {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Fnv1aHashU8 => 1, Self::BytesEqAvx512 => 2, Self::Rfc1071CksumU8 => 3,
            Self::RespIndexLfAvx512 => 4, Self::K1BaseScalar => 5, Self::K1FastBitmask => 6,
            Self::K1Avx2Lut => 7,
        }
    }
}

/// Writable fixed-capacity power-of-two-stride table extent (`@pre writable_table`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WritableTableExtent {
    pub ptr_arg: usize,
    pub cap_arg: usize,
    pub elem_stride: u64,
    pub max_cap: u64,
}

impl WritableTableExtent {
    pub fn stride_shift(&self) -> Result<usize, AstError> {
        if self.ptr_arg >= 4 || self.cap_arg >= 4 {
            return Err(AstError::new(
                "E_SW_PARSE",
                format!("writable_table arg indices ({}, {}) out of System V range (0..4)", self.ptr_arg, self.cap_arg),
            ));
        }
        if !self.elem_stride.is_power_of_two() {
            return Err(AstError::new(
                "E_SW_PARSE",
                format!("writable_table elem_stride {} must be a power of two", self.elem_stride),
            ));
        }
        let shift = usize::try_from(self.elem_stride.trailing_zeros())
            .map_err(|_| AstError::new("E_SW_PARSE", "writable_table strideShift exceeds usize::MAX"))?;
        if shift >= 30 {
            return Err(AstError::new("E_SW_PARSE", format!("writable_table strideShift {shift} must be < 30")));
        }
        let total = u128::from(self.max_cap)
            .checked_add(1)
            .and_then(|slots| slots.checked_mul(u128::from(self.elem_stride)));
        match total {
            Some(bytes) if bytes < (1u128 << 62) => Ok(shift),
            Some(_) | None => Err(AstError::new(
                "E_SW_PARSE",
                format!("writable_table (max_cap + 1) * elem_stride = ({} + 1) * {} must be < 2^62", self.max_cap, self.elem_stride),
            )),
        }
    }
}

/// Entry extent preconditions mirroring `NobleBaseDefs.StoreWorldEntryPre`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldEntryPre {
    pub readable_const: Vec<(usize, u64)>,
    pub writable_const: Vec<(usize, u64)>,
    pub readable_slices: Vec<(usize, usize, u64)>,
    pub writable_tables: Vec<WritableTableExtent>,
    pub arg_bounds: Vec<(usize, u64, u64)>,
    pub has_world_token: bool,
}

impl Default for StoreWorldEntryPre {
    fn default() -> Self {
        Self {
            readable_const: Vec::new(),
            writable_const: Vec::new(),
            readable_slices: Vec::new(),
            writable_tables: Vec::new(),
            arg_bounds: Vec::new(),
            has_world_token: true,
        }
    }
}

/// Canonical stateful statement AST mirroring `X86_64StoreWorldSem.StoreWorldStmt` + `BreakIf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreWorldStmt {
    Nop,
    SetConst { dst: usize, imm: u64 },
    Copy { dst: usize, src: usize },
    BinOp { op: ScalarBinOp, dst: usize, lhs: usize, rhs: usize },
    Load { rc: MemRegionClass, width: LoadWidth, dst: usize, base: usize, idx: usize },
    LoadBE { rc: MemRegionClass, width: LoadWidth, dst: usize, base: usize, idx: usize },
    Store { rc: MemRegionClass, width: StoreWidth, base: usize, idx: usize, val: usize },
    StoreBE { rc: MemRegionClass, width: StoreWidth, base: usize, idx: usize, val: usize },
    Call { dst: usize, callee_idx: usize, callee_hash: Blake3Hex, args: Vec<usize> },
    CallSW { dst: usize, callee_idx: usize, callee_hash: Blake3Hex, args: Vec<usize> },
    IfNz { cond: usize, then_body: Box<StoreWorldStmt>, else_body: Box<StoreWorldStmt> },
    ForLoop { count_slot: usize, iter_slot: usize, body: Box<StoreWorldStmt> },
    BreakIf { cond_slot: usize },
    Pair(Box<StoreWorldStmt>, Box<StoreWorldStmt>),
}

impl StoreWorldStmt {
    pub fn stmt_count(&self) -> usize {
        match self {
            Self::Nop => 0,
            Self::IfNz { cond: _, then_body, else_body } => {
                1usize.saturating_add(then_body.stmt_count()).saturating_add(else_body.stmt_count())
            }
            Self::ForLoop { count_slot: _, iter_slot: _, body } => 1usize.saturating_add(body.stmt_count()),
            Self::Pair(a, b) => a.stmt_count().saturating_add(b.stmt_count()),
            Self::SetConst { dst: _, imm: _ }
            | Self::Copy { dst: _, src: _ }
            | Self::BinOp { op: _, dst: _, lhs: _, rhs: _ }
            | Self::Load { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::Store { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::Call { dst: _, callee_idx: _, callee_hash: _, args: _ }
            | Self::CallSW { dst: _, callee_idx: _, callee_hash: _, args: _ }
            | Self::BreakIf { cond_slot: _ } => 1,
        }
    }

    pub fn call_count(&self) -> usize {
        match self {
            Self::Call { dst: _, callee_idx: _, callee_hash: _, args: _ }
            | Self::CallSW { dst: _, callee_idx: _, callee_hash: _, args: _ } => 1,
            Self::IfNz { cond: _, then_body, else_body } => {
                then_body.call_count().saturating_add(else_body.call_count())
            }
            Self::ForLoop { count_slot: _, iter_slot: _, body } => body.call_count(),
            Self::Pair(a, b) => a.call_count().saturating_add(b.call_count()),
            Self::Nop
            | Self::SetConst { dst: _, imm: _ }
            | Self::Copy { dst: _, src: _ }
            | Self::BinOp { op: _, dst: _, lhs: _, rhs: _ }
            | Self::Load { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::Store { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::BreakIf { cond_slot: _ } => 0,
        }
    }

    pub fn max_callee_call_stack(
        &self,
        callees: &[ResolvedBuiltinCallee],
        sw_callees: &[ResolvedSwCallee],
        sw_imports: &[ResolvedSwImport],
    ) -> usize {
        match self {
            Self::Call { dst: _, callee_idx, callee_hash: _, args: _ } => callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| c.static_stack_bytes.saturating_add(8))
                .unwrap_or(0),
            Self::CallSW { dst: _, callee_idx, callee_hash: _, args: _ } => sw_callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| c.static_stack_bytes.saturating_add(8))
                .or_else(|| {
                    sw_imports
                        .iter()
                        .find(|c| c.callee_idx == *callee_idx)
                        .map(|c| c.static_stack_bytes.saturating_add(8))
                })
                .unwrap_or(0),
            Self::IfNz { cond: _, then_body, else_body } => then_body
                .max_callee_call_stack(callees, sw_callees, sw_imports)
                .max(else_body.max_callee_call_stack(callees, sw_callees, sw_imports)),
            Self::ForLoop { count_slot: _, iter_slot: _, body } => {
                body.max_callee_call_stack(callees, sw_callees, sw_imports)
            }
            Self::Pair(a, b) => a
                .max_callee_call_stack(callees, sw_callees, sw_imports)
                .max(b.max_callee_call_stack(callees, sw_callees, sw_imports)),
            Self::Nop
            | Self::SetConst { dst: _, imm: _ }
            | Self::Copy { dst: _, src: _ }
            | Self::BinOp { op: _, dst: _, lhs: _, rhs: _ }
            | Self::Load { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
            | Self::Store { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
            | Self::BreakIf { cond_slot: _ } => 0,
        }
    }
}

/// Minimal built-in callee edge metadata needed for parsing and canonical hashing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedBuiltinCallee {
    pub callee_idx: usize,
    pub builtin_kind: BuiltinCalleeKind,
    pub canonical_name: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub ssa_blake3: Blake3Hex,
    pub raw_text_blake3: Blake3Hex,
}

/// Minimal certified v1 `StoreWorld` callee edge metadata (zero machine bytes, zero Lean names).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedSwCallee {
    pub callee_idx: usize,
    pub canonical_name: String,
    pub depth: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub ssa_blake3: Blake3Hex,
    pub raw_text_blake3: Blake3Hex,
    pub entry_pre: StoreWorldEntryPre,
}

/// Minimal v2 portable `SwImportId` callee edge metadata (`noble-sw-import/v2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedSwImport {
    pub callee_idx: usize,
    pub diagnostic_label: String,
    pub import_id_hex: Blake3Hex,
    pub depth: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub entry_pre: StoreWorldEntryPre,
}

/// Resolution result for a `call_sw` selector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedSwTarget {
    V1Callee(ResolvedSwCallee),
    V2Import(ResolvedSwImport),
}

/// Port trait for resolving `call` and `call_sw` hash selectors during parsing.
pub trait CalleeLookup {
    fn resolve_builtin(&self, hash_selector: &str, arity: usize, callee_idx: usize) -> Result<ResolvedBuiltinCallee, AstError>;
    fn resolve_sw(&self, hash_selector: &str, arity: usize, callee_idx: usize) -> Result<ResolvedSwTarget, AstError>;
}

/// Fail-closed empty resolver for pure leaf `StoreWorld` `.nssa` kernels with zero calls.
#[derive(Clone, Copy, Debug, Default)]
pub struct EmptyCalleeResolver;

impl CalleeLookup for EmptyCalleeResolver {
    fn resolve_builtin(&self, hash_selector: &str, _arity: usize, _callee_idx: usize) -> Result<ResolvedBuiltinCallee, AstError> {
        Err(AstError::new("E_CALL_UNKNOWN_HASH", format!("no built-in callee resolver configured for `#{hash_selector}`")))
    }
    fn resolve_sw(&self, hash_selector: &str, _arity: usize, _callee_idx: usize) -> Result<ResolvedSwTarget, AstError> {
        Err(AstError::new("E_SW_CALLEE_UNKNOWN_HASH", format!("no StoreWorld callee resolver configured for `#{hash_selector}`")))
    }
}

/// Closed scope selector distinguishing function `@post` annotations from loop `@inv` annotations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecScopeMode {
    /// Function-level `@post` annotation (`ret` permitted; parameters in scope).
    Postcondition,
    /// Loop-header `@inv` annotation (`ret` forbidden; pre-loop vars + loop iterator in scope).
    LoopInvariant,
}

/// Binary arithmetic / bitwise operator permitted inside first-order `@post` and `@inv` terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecArithOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
}

impl SpecArithOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Band => 4,
            Self::Bor => 5,
            Self::Bxor => 6,
            Self::Shl => 7,
            Self::Shr => 8,
        }
    }
}

/// Comparison operator permitted inside first-order `@post` and `@inv` predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecCmpOp {
    Eq,
    Ne,
    Ule,
    Ult,
    Uge,
    Ugt,
}

impl SpecCmpOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Eq => 1,
            Self::Ne => 2,
            Self::Ule => 3,
            Self::Ult => 4,
            Self::Uge => 5,
            Self::Ugt => 6,
        }
    }
}

/// Memory snapshot selector inside `@post`/`@inv` memory reads (`mem.*` vs `old.mem.*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMemSnapshot {
    Current,
    EntryOld,
}

impl SpecMemSnapshot {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Current => 1,
            Self::EntryOld => 2,
        }
    }
}

/// First-order 64-bit scalar / memory term inside `@post` and `@inv` annotations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecExpr {
    /// Resolved SSA variable slot (`%x` -> slot index).
    Slot(usize),
    /// Alpha-normalized De Bruijn index for a `forall`-bound quantifier variable (0 = innermost).
    BoundVar(usize),
    /// Function return value (`ret`, valid only in `@post`).
    Ret,
    /// 64-bit unsigned integer immediate.
    Imm(u64),
    /// Binary arithmetic or bitwise operation.
    BinOp {
        op: SpecArithOp,
        lhs: Box<SpecExpr>,
        rhs: Box<SpecExpr>,
    },
    /// Typed memory read `mem.uN[base + offset]` or `old.mem.uN[base + offset]`.
    MemLoad {
        snapshot: SpecMemSnapshot,
        width: LoadWidth,
        base: Box<SpecExpr>,
        offset: Box<SpecExpr>,
    },
}

/// First-order predicate AST for optional `@post` and `@inv` annotations on NSSA.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecPred {
    /// Scalar comparison (`lhs <op> rhs`).
    Cmp {
        op: SpecCmpOp,
        lhs: SpecExpr,
        rhs: SpecExpr,
    },
    /// Logical conjunction (`lhs && rhs`).
    And(Box<SpecPred>, Box<SpecPred>),
    /// Logical implication (`lhs => rhs`).
    Implies(Box<SpecPred>, Box<SpecPred>),
    /// Bounded universal quantification (`forall %j in lo..hi: body`).
    ForallRange {
        lo: SpecExpr,
        hi: SpecExpr,
        body: Box<SpecPred>,
    },
    /// Write-footprint frame predicate (`writes_only base[lo..hi)`).
    WritesOnly {
        base: SpecExpr,
        lo: SpecExpr,
        hi: SpecExpr,
    },
    /// Unmodified-region preservation predicate (`preserved base[lo..hi)`).
    Preserved {
        base: SpecExpr,
        lo: SpecExpr,
        hi: SpecExpr,
    },
}

/// Structured optional function postcondition (`@post <pred>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostAnnotation {
    pub pred: SpecPred,
}

/// Structured optional loop invariant (`@inv <pred>`) bound to a `for` loop in pre-order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopInvariant {
    pub loop_idx: usize,
    pub iter_slot: usize,
    pub count_slot: usize,
    pub pred: SpecPred,
}

/// Private zero-sized witness token proving definite-assignment validation succeeded at parse time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CheckedDefInit;

/// Immutable, consumer-parsed & definite-assignment-checked `StoreWorld` SSA program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldSsaProgram {
    pub(crate) fn_name: String,
    pub(crate) arity: usize,
    pub(crate) num_slots: usize,
    pub(crate) frame_bytes: usize,
    pub(crate) body: StoreWorldStmt,
    pub(crate) ret_slot: usize,
    pub(crate) entry_pre: StoreWorldEntryPre,
    pub(crate) postconditions: Vec<PostAnnotation>,
    pub(crate) loop_invariants: Vec<LoopInvariant>,
    pub(crate) callees: Vec<ResolvedBuiltinCallee>,
    pub(crate) sw_callees: Vec<ResolvedSwCallee>,
    pub(crate) sw_imports: Vec<ResolvedSwImport>,
    pub(crate) ssa_blake3: Blake3Hex,
    pub(crate) _def_init_checked: CheckedDefInit,
}

impl StoreWorldSsaProgram {
    pub fn fn_name(&self) -> &str { &self.fn_name }
    pub const fn arity(&self) -> usize { self.arity }
    pub const fn num_slots(&self) -> usize { self.num_slots }
    pub const fn frame_bytes(&self) -> usize { self.frame_bytes }
    pub fn body(&self) -> &StoreWorldStmt { &self.body }
    pub const fn ret_slot(&self) -> usize { self.ret_slot }
    pub fn entry_pre(&self) -> &StoreWorldEntryPre { &self.entry_pre }
    pub fn postconditions(&self) -> &[PostAnnotation] { &self.postconditions }
    pub fn loop_invariants(&self) -> &[LoopInvariant] { &self.loop_invariants }
    pub fn callees(&self) -> &[ResolvedBuiltinCallee] { &self.callees }
    pub fn sw_callees(&self) -> &[ResolvedSwCallee] { &self.sw_callees }
    pub fn sw_imports(&self) -> &[ResolvedSwImport] { &self.sw_imports }
    pub fn ssa_blake3(&self) -> &str { self.ssa_blake3.as_str() }
    pub fn ssa_blake3_hex(&self) -> &Blake3Hex { &self.ssa_blake3 }

    pub fn static_stack_bound_bytes(&self) -> usize {
        self.frame_bytes.saturating_add(8).saturating_add(
            self.body.max_callee_call_stack(&self.callees, &self.sw_callees, &self.sw_imports),
        )
    }

    pub fn depth(&self) -> usize {
        let v1_max = self.sw_callees.iter().map(|c| c.depth).max().unwrap_or(0);
        let v2_max = self.sw_imports.iter().map(|c| c.depth).max().unwrap_or(0);
        v1_max.max(v2_max).saturating_add(1)
    }
}
