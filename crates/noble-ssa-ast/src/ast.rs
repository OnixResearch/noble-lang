#![forbid(unsafe_code)]
use crate::merkle::{decode_hex_bytes, encode_hex_bytes};
use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
pub const MAX_STORE_WORLD_SSA_BYTES: usize = 1024 * 1024;
pub const MAX_SW_NESTING_DEPTH: usize = 64;
pub const MAX_SW_SLOTS: usize = 16_384;
pub const MAX_SW_FRAME_BYTES: usize = 1024 * 1024;
pub const MAX_SW_STATIC_STACK_BYTES: usize = (1 << 20) - 1;
pub const MAX_SW_CALL_DEPTH: usize = 64;
macro_rules! ensure {
    ($cond:expr, $err:expr) => {
        if !($cond) {
            return Err($err);
        }
    };
}
macro_rules! impl_err_display {
    ($t:ty, |$s:ident| ($c:expr, $m:expr)) => {
        impl fmt::Display for $t {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let $s = self;
                write!(f, "{}: {}", $c, $m)
            }
        }
        impl core::error::Error for $t {}
    };
}
macro_rules! impl_str_display {
    ($t:ty, |$s:ident| $e:expr) => {
        impl fmt::Display for $t {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let $s = self;
                f.write_str($e)
            }
        }
    };
}
pub(crate) use {ensure, impl_err_display, impl_str_display};
pub(crate) trait FromAstErr {
    fn from_ast(e: AstError) -> Self;
}
impl FromAstErr for AstError {
    fn from_ast(e: AstError) -> Self {
        e
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstError {
    pub code: String,
    pub message: String,
}
impl AstError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}
impl_err_display!(AstError, |s| (&s.code, &s.message));
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex(String);
impl Blake3Hex {
    pub fn parse(raw: &str) -> Result<Self, AstError> {
        ensure!(
            raw.len() == 64 && raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            AstError::new(
                "E_INVALID_BLAKE3_HEX",
                format!("invalid 64-hex BLAKE3 (len={})", raw.len())
            )
        );
        Ok(Self(raw.to_string()))
    }
    pub fn from_digest_bytes(bytes: &[u8; 32]) -> Self {
        Self(encode_hex_bytes(bytes))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
    pub fn to_bytes_32(&self) -> Result<[u8; 32], AstError> {
        decode_hex_bytes(&self.0)?.try_into().map_err(|_| {
            AstError::new(
                "E_INVALID_BLAKE3_HEX",
                format!("expected 32-byte BLAKE3 `{}`", self.0),
            )
        })
    }
}
impl_str_display!(Blake3Hex, |s| &s.0);
impl AsRef<str> for Blake3Hex {
    fn as_ref(&self) -> &str {
        &self.0
    }
}
macro_rules! eq_b3 {
    ($($t:ty),+) => {
        $(impl PartialEq<$t> for Blake3Hex {
            fn eq(&self, o: &$t) -> bool {
                self.0.as_str() == AsRef::<str>::as_ref(o)
            }
        })+
    };
}
eq_b3!(str, &str, String);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrder {
    LittleEndian,
    BigEndian,
}
#[derive(Clone, Copy)]
pub(crate) enum CallKind {
    Builtin,
    StoreWorld,
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarBinOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    Band = 4,
    Bor = 5,
    Bxor = 6,
    Shl = 7,
    Shr = 8,
    Eq = 9,
    Ne = 10,
    Ult = 11,
    Ule = 12,
    Slt = 13,
    Sle = 14,
}
impl ScalarBinOp {
    pub const fn lean_ctor(self) -> &'static str {
        [
            ".add", ".sub", ".mul", ".band", ".bor", ".bxor", ".shl", ".shr", ".eq", ".ne", ".ult",
            ".ule", ".slt", ".sle",
        ][self as usize - 1]
    }
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
macro_rules! define_mem_width {
    ($($name:ident),+) => {
        $(
            #[repr(u8)]
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum $name {
                U8 = 1,
                U16 = 2,
                U32 = 3,
                U64 = 4,
            }
            impl $name {
                pub(crate) fn parse_tok(w: &str) -> Option<Self> {
                    match w {
                        "u8" => Some(Self::U8),
                        "u16" => Some(Self::U16),
                        "u32" => Some(Self::U32),
                        "u64" => Some(Self::U64),
                        _ => None,
                    }
                }
                pub const fn lean_ctor(self) -> &'static str {
                    [".u8", ".u16", ".u32", ".u64"][self as usize - 1]
                }
                pub const fn canonical_tag(self) -> u8 {
                    self as u8
                }
                pub const fn byte_len(self) -> usize {
                    1usize << (self as u8 - 1)
                }
            }
        )+
    };
}
define_mem_width!(LoadWidth, StoreWidth);
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemRegionClass {
    Ram = 1,
    MmioVolatile = 2,
}
impl MemRegionClass {
    pub const fn lean_ctor(self) -> &'static str {
        [".ram", ".mmioVolatile"][self as usize - 1]
    }
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8 = 1,
    BytesEqAvx512 = 2,
    Rfc1071CksumU8 = 3,
    RespIndexLfAvx512 = 4,
    K1BaseScalar = 5,
    K1FastBitmask = 6,
    K1Avx2Lut = 7,
}
impl BuiltinCalleeKind {
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WritableTableExtent {
    pub ptr_arg: usize,
    pub cap_arg: usize,
    pub elem_stride: u64,
    pub max_cap: u64,
}
impl WritableTableExtent {
    pub fn stride_shift(&self) -> Result<usize, AstError> {
        let pe = |m: String| AstError::new("E_SW_PARSE", m);
        ensure!(
            self.ptr_arg < 4 && self.cap_arg < 4 && self.elem_stride.is_power_of_two(),
            pe(format!(
                "bad writable_table ({}, {}, {})",
                self.ptr_arg, self.cap_arg, self.elem_stride
            ))
        );
        let shift = usize::try_from(self.elem_stride.trailing_zeros())
            .map_err(|_| pe("strideShift overflow".into()))?;
        ensure!(
            shift < 30
                && u128::from(self.max_cap)
                    .checked_add(1)
                    .and_then(|s| s.checked_mul(u128::from(self.elem_stride)))
                    .is_some_and(|b| b < (1u128 << 62)),
            pe(format!("writable_table OOB ({shift})"))
        );
        Ok(shift)
    }
}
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreWorldStmt {
    Nop,
    SetConst {
        dst: usize,
        imm: u64,
    },
    Copy {
        dst: usize,
        src: usize,
    },
    BinOp {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    Load {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    LoadBE {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    Store {
        rc: MemRegionClass,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
    },
    StoreBE {
        rc: MemRegionClass,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
    },
    Call {
        dst: usize,
        callee_idx: usize,
        callee_hash: Blake3Hex,
        args: Vec<usize>,
    },
    CallSW {
        dst: usize,
        callee_idx: usize,
        callee_hash: Blake3Hex,
        args: Vec<usize>,
    },
    IfNz {
        cond: usize,
        then_body: Box<StoreWorldStmt>,
        else_body: Box<StoreWorldStmt>,
    },
    ForLoop {
        count_slot: usize,
        iter_slot: usize,
        body: Box<StoreWorldStmt>,
    },
    BreakIf {
        cond_slot: usize,
    },
    Pair(Box<StoreWorldStmt>, Box<StoreWorldStmt>),
}
impl StoreWorldStmt {
    fn fold_stmts(&self, f: &impl Fn(&Self) -> usize, comb: fn(usize, usize) -> usize) -> usize {
        let b = f(self);
        match self {
            Self::IfNz {
                cond: _,
                then_body: x,
                else_body: y,
            }
            | Self::Pair(x, y) => comb(b, comb(x.fold_stmts(f, comb), y.fold_stmts(f, comb))),
            Self::ForLoop {
                count_slot: _,
                iter_slot: _,
                body,
            } => comb(b, body.fold_stmts(f, comb)),
            _ => b,
        }
    }
    pub fn stmt_count(&self) -> usize {
        self.fold_stmts(
            &|s| usize::from(!matches!(s, Self::Nop | Self::Pair(_, _))),
            usize::saturating_add,
        )
    }
    pub fn call_count(&self) -> usize {
        self.fold_stmts(
            &|s| {
                usize::from(matches!(
                    s,
                    Self::Call {
                        dst: _,
                        callee_idx: _,
                        callee_hash: _,
                        args: _
                    } | Self::CallSW {
                        dst: _,
                        callee_idx: _,
                        callee_hash: _,
                        args: _
                    }
                ))
            },
            usize::saturating_add,
        )
    }
    pub fn max_callee_call_stack(
        &self,
        callees: &[ResolvedBuiltinCallee],
        sw_callees: &[ResolvedSwCallee],
        sw_imports: &[ResolvedSwImport],
    ) -> usize {
        self.fold_stmts(
            &|s| match s {
                Self::Call {
                    dst: _,
                    callee_idx: i,
                    callee_hash: _,
                    args: _,
                } => callees
                    .iter()
                    .find(|c| c.callee_idx == *i)
                    .map_or(0, |c| c.static_stack_bytes.saturating_add(8)),
                Self::CallSW {
                    dst: _,
                    callee_idx: i,
                    callee_hash: _,
                    args: _,
                } => sw_callees
                    .iter()
                    .map(|c| (c.callee_idx, c.static_stack_bytes))
                    .chain(
                        sw_imports
                            .iter()
                            .map(|c| (c.callee_idx, c.static_stack_bytes)),
                    )
                    .find(|&(j, _)| j == *i)
                    .map_or(0, |(_, b)| b.saturating_add(8)),
                _ => 0,
            },
            usize::max,
        )
    }
}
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedSwTarget {
    V1Callee(ResolvedSwCallee),
    V2Import(ResolvedSwImport),
}
pub trait CalleeLookup {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError>;
    fn resolve_sw(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        Err(AstError::new(
            "E_SW_CALLEE_UNKNOWN_HASH",
            format!("no StoreWorld callee resolver for `#{hash_selector}`"),
        ))
    }
}
#[derive(Clone, Copy, Debug, Default)]
pub struct EmptyCalleeResolver;
impl CalleeLookup for EmptyCalleeResolver {
    fn resolve_builtin(
        &self,
        h: &str,
        _: usize,
        _: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        Err(AstError::new(
            "E_CALL_UNKNOWN_HASH",
            format!("no built-in callee resolver for `#{h}`"),
        ))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CheckedDefInit;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldSsaProgram {
    pub(crate) fn_name: String,
    pub(crate) arity: usize,
    pub(crate) num_slots: usize,
    pub(crate) frame_bytes: usize,
    pub(crate) body: StoreWorldStmt,
    pub(crate) ret_slot: usize,
    pub(crate) entry_pre: StoreWorldEntryPre,
    pub(crate) callees: Vec<ResolvedBuiltinCallee>,
    pub(crate) sw_callees: Vec<ResolvedSwCallee>,
    pub(crate) sw_imports: Vec<ResolvedSwImport>,
    pub(crate) ssa_blake3: Blake3Hex,
    pub(crate) _def_init_checked: CheckedDefInit,
}
macro_rules! sw_getters {
    (copy [$($f:ident),+]; ref [$($rf:ident: $rt:ty),+]; slice [$($sf:ident: $st:ty),+];) => {
        $(pub const fn $f(&self) -> usize { self.$f })+
        $(pub fn $rf(&self) -> &$rt { &self.$rf })+
        $(pub fn $sf(&self) -> &[$st] { &self.$sf })+
    };
}
impl StoreWorldSsaProgram {
    sw_getters!(
        copy [arity, num_slots, frame_bytes, ret_slot];
        ref [fn_name: str, body: StoreWorldStmt, entry_pre: StoreWorldEntryPre];
        slice [callees: ResolvedBuiltinCallee, sw_callees: ResolvedSwCallee, sw_imports: ResolvedSwImport];
    );
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    pub fn ssa_blake3_hex(&self) -> &Blake3Hex {
        &self.ssa_blake3
    }
    pub fn static_stack_bound_bytes(&self) -> usize {
        self.frame_bytes
            .saturating_add(8)
            .saturating_add(self.body.max_callee_call_stack(
                &self.callees,
                &self.sw_callees,
                &self.sw_imports,
            ))
    }
    pub fn depth(&self) -> usize {
        self.sw_callees
            .iter()
            .map(|c| c.depth)
            .chain(self.sw_imports.iter().map(|c| c.depth))
            .max()
            .unwrap_or(0)
            .saturating_add(1)
    }
}
