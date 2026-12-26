#![forbid(unsafe_code)]
use crate::merkle::{decode_hex_bytes, encode_hex_bytes};
use alloc::{boxed::Box, string::String, vec, vec::Vec};
use core::fmt;
type U = usize;
type S = String;
type SS = &'static str;
type V<T> = Vec<T>;
type B<T> = Box<T>;
type R<T> = Result<T, AstError>;
type Bh = Blake3Hex;
type Ep = StoreWorldEntryPre;
type St = StoreWorldStmt;
type Rbc = ResolvedBuiltinCallee;
type Rsc = ResolvedSwCallee;
type Rsi = ResolvedSwImport;
type Mrc = MemRegionClass;
pub const MAX_STORE_WORLD_SSA_BYTES: U = 1024 * 1024;
pub const MAX_SW_NESTING_DEPTH: U = 64;
pub const MAX_SW_SLOTS: U = 16_384;
pub const MAX_SW_FRAME_BYTES: U = 1024 * 1024;
pub const MAX_SW_STATIC_STACK_BYTES: U = (1 << 20) - 1;
pub const MAX_SW_CALL_DEPTH: U = 64;
const E_HEX: SS = "E_INVALID_BLAKE3_HEX";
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
macro_rules! der_eq {
    ($($i:item)+) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)+ };
}
macro_rules! pstruct {
    (@eq $($fv:vis $n:ident $(<$l:lifetime>)? $([+$($d:ident),+])? { $($($f:ident),+ : $t:ty;)+ })+) => {
        $(#[derive(Clone, Debug, PartialEq, Eq $($(, $d)+)?)] pub struct $n $(<$l>)? { $($($fv $f: $t,)+)+ })+
    };
    ($($fv:vis $n:ident $(<$l:lifetime>)? { $($($f:ident),+ : $t:ty;)+ })+) => {
        $(pub struct $n $(<$l>)? { $($($fv $f: $t,)+)+ })+
    };
}
macro_rules! tag_enum {
    ($(#[$m:meta])* $n:ident { $($v:ident = $d:literal),+ $(,)? } $(ctors [$($c:literal),+])?) => {
        #[repr(u8)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $(#[$m])*
        pub enum $n { $($v = $d),+ }
        impl $n {
            pub const fn canonical_tag(self) -> u8 { self as u8 }
            $(pub const fn lean_ctor(self) -> SS { [$($c),+][self as U - 1] })?
        }
    };
}
pub(crate) use {der_eq, ensure, impl_err_display, impl_str_display, pstruct};
pub(crate) trait FromAstErr {
    fn from_ast(e: AstError) -> Self;
}
impl FromAstErr for AstError {
    fn from_ast(e: AstError) -> Self {
        e
    }
}
pstruct!(@eq pub AstError { code, message: S; });
impl AstError {
    pub fn new(code: impl Into<S>, message: impl Into<S>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}
impl_err_display!(AstError, |s| (&s.code, &s.message));
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex(S);
impl Bh {
    pub fn parse(raw: &str) -> R<Self> {
        ensure!(
            raw.len() == 64 && raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            AstError::new(E_HEX, "hex")
        );
        Ok(Self(raw.into()))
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
    pub fn to_bytes_32(&self) -> R<[u8; 32]> {
        decode_hex_bytes(&self.0)?
            .try_into()
            .map_err(|_| AstError::new(E_HEX, "32B"))
    }
}
impl_str_display!(Bh, |s| &s.0);
impl AsRef<str> for Bh {
    fn as_ref(&self) -> &str {
        &self.0
    }
}
macro_rules! eq_b3 {
    ($($t:ty),+) => {
        $(impl PartialEq<$t> for Bh {
            fn eq(&self, o: &$t) -> bool { self.0.as_str() == AsRef::<str>::as_ref(o) }
        })+
    };
}
eq_b3!(str, &str, S);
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
tag_enum!(
    ScalarBinOp {
        Add = 1, Sub = 2, Mul = 3, Band = 4, Bor = 5, Bxor = 6, Shl = 7,
        Shr = 8, Eq = 9, Ne = 10, Ult = 11, Ule = 12, Slt = 13, Sle = 14
    }
    ctors [
        ".add", ".sub", ".mul", ".band", ".bor", ".bxor", ".shl",
        ".shr", ".eq", ".ne", ".ult", ".ule", ".slt", ".sle"
    ]
);
macro_rules! define_mem_width {
    ($($name:ident),+) => {
        $(
            tag_enum!($name { U8 = 1, U16 = 2, U32 = 3, U64 = 4 } ctors [".u8", ".u16", ".u32", ".u64"]);
            impl $name {
                pub(crate) fn parse_tok(w: &str) -> Option<Self> {
                    match w { "u8" => Some(Self::U8), "u16" => Some(Self::U16), "u32" => Some(Self::U32), "u64" => Some(Self::U64), _ => None }
                }
                pub const fn byte_len(self) -> U { 1usize << (self as u8 - 1) }
            }
        )+
    };
}
define_mem_width!(LoadWidth, StoreWidth);
tag_enum!(MemRegionClass { Ram = 1, MmioVolatile = 2 } ctors [".ram", ".mmioVolatile"]);
tag_enum!(
    #[derive(PartialOrd, Ord)]
    BuiltinCalleeKind {
        Fnv1aHashU8 = 1, BytesEqAvx512 = 2, Rfc1071CksumU8 = 3, RespIndexLfAvx512 = 4,
        K1BaseScalar = 5, K1FastBitmask = 6, K1Avx2Lut = 7
    }
);
pstruct!(@eq
    pub WritableTableExtent { ptr_arg, cap_arg: U; elem_stride, max_cap: u64; }
    pub StoreWorldEntryPre {
        readable_const, writable_const: V<(U, u64)>;
        readable_slices: V<(U, U, u64)>;
        writable_tables: V<WritableTableExtent>;
        arg_bounds: V<(U, u64, u64)>;
        has_world_token: bool;
    }
    pub ResolvedBuiltinCallee {
        callee_idx, arity, static_stack_bytes: U;
        builtin_kind: BuiltinCalleeKind;
        canonical_name: S;
        ssa_blake3, raw_text_blake3: Bh;
    }
    pub ResolvedSwCallee {
        callee_idx, depth, arity, static_stack_bytes: U;
        canonical_name: S;
        ssa_blake3, raw_text_blake3: Bh;
        entry_pre: Ep;
    }
    pub ResolvedSwImport {
        callee_idx, depth, arity, static_stack_bytes: U;
        diagnostic_label: S;
        import_id_hex: Bh;
        entry_pre: Ep;
    }
    pub(crate) StoreWorldSsaProgram {
        fn_name: S;
        arity, num_slots, frame_bytes, ret_slot: U;
        body: St;
        entry_pre: Ep;
        callees: V<Rbc>;
        sw_callees: V<Rsc>;
        sw_imports: V<Rsi>;
        ssa_blake3: Bh;
        _def_init_checked: CheckedDefInit;
    }
);
der_eq!(
    pub enum StoreWorldStmt {
        Nop,
        SetConst {
            dst: U,
            imm: u64,
        },
        Copy {
            dst: U,
            src: U,
        },
        BinOp {
            op: ScalarBinOp,
            dst: U,
            lhs: U,
            rhs: U,
        },
        Load {
            rc: Mrc,
            width: LoadWidth,
            dst: U,
            base: U,
            idx: U,
        },
        LoadBE {
            rc: Mrc,
            width: LoadWidth,
            dst: U,
            base: U,
            idx: U,
        },
        Store {
            rc: Mrc,
            width: StoreWidth,
            base: U,
            idx: U,
            val: U,
        },
        StoreBE {
            rc: Mrc,
            width: StoreWidth,
            base: U,
            idx: U,
            val: U,
        },
        Call {
            dst: U,
            callee_idx: U,
            callee_hash: Bh,
            args: V<U>,
        },
        CallSW {
            dst: U,
            callee_idx: U,
            callee_hash: Bh,
            args: V<U>,
        },
        IfNz {
            cond: U,
            then_body: B<St>,
            else_body: B<St>,
        },
        ForLoop {
            count_slot: U,
            iter_slot: U,
            body: B<St>,
        },
        BreakIf {
            cond_slot: U,
        },
        Pair(B<St>, B<St>),
    }
    pub enum ResolvedSwTarget {
        V1Callee(Rsc),
        V2Import(Rsi),
    }
);
impl WritableTableExtent {
    pub fn stride_shift(&self) -> R<U> {
        let pe = || AstError::new("E_SW_PARSE", "writable_table");
        ensure!(
            self.ptr_arg < 4 && self.cap_arg < 4 && self.elem_stride.is_power_of_two(),
            pe()
        );
        let shift = U::try_from(self.elem_stride.trailing_zeros()).map_err(|_| pe())?;
        ensure!(
            shift < 30
                && u128::from(self.max_cap)
                    .checked_add(1)
                    .and_then(|s| s.checked_mul(u128::from(self.elem_stride)))
                    .is_some_and(|b| b < (1u128 << 62)),
            pe()
        );
        Ok(shift)
    }
}
impl Default for Ep {
    fn default() -> Self {
        Self {
            readable_const: vec![],
            writable_const: vec![],
            readable_slices: vec![],
            writable_tables: vec![],
            arg_bounds: vec![],
            has_world_token: true,
        }
    }
}
impl St {
    fn call_target(&self) -> Option<(CallKind, U)> {
        match self {
            Self::Call {
                dst: _,
                callee_idx: i,
                callee_hash: _,
                args: _,
            } => Some((CallKind::Builtin, *i)),
            Self::CallSW {
                dst: _,
                callee_idx: i,
                callee_hash: _,
                args: _,
            } => Some((CallKind::StoreWorld, *i)),
            _ => None,
        }
    }
    fn fold_stmts(&self, f: &impl Fn(&Self) -> U, comb: fn(U, U) -> U) -> U {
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
    pub fn stmt_count(&self) -> U {
        self.fold_stmts(
            &|s| U::from(!matches!(s, Self::Nop | Self::Pair(_, _))),
            U::saturating_add,
        )
    }
    pub fn call_count(&self) -> U {
        self.fold_stmts(&|s| U::from(s.call_target().is_some()), U::saturating_add)
    }
    pub fn max_callee_call_stack(&self, cs: &[Rbc], sc: &[Rsc], si: &[Rsi]) -> U {
        let st = |o: Option<U>| o.map_or(0, |b| b.saturating_add(8));
        self.fold_stmts(
            &|s| match s.call_target() {
                Some((CallKind::Builtin, i)) => st(cs
                    .iter()
                    .find(|c| c.callee_idx == i)
                    .map(|c| c.static_stack_bytes)),
                Some((CallKind::StoreWorld, i)) => st(sc
                    .iter()
                    .map(|c| (c.callee_idx, c.static_stack_bytes))
                    .chain(si.iter().map(|c| (c.callee_idx, c.static_stack_bytes)))
                    .find(|&(j, _)| j == i)
                    .map(|(_, b)| b)),
                None => 0,
            },
            U::max,
        )
    }
}
pub trait CalleeLookup {
    fn resolve_builtin(&self, h: &str, arity: U, idx: U) -> R<Rbc>;
    fn resolve_sw(&self, h: &str, _: U, _: U) -> R<ResolvedSwTarget> {
        Err(AstError::new(
            "E_SW_CALLEE_UNKNOWN_HASH",
            alloc::format!("sw:{h}"),
        ))
    }
}
#[derive(Clone, Copy, Debug, Default)]
pub struct EmptyCalleeResolver;
impl CalleeLookup for EmptyCalleeResolver {
    fn resolve_builtin(&self, h: &str, _: U, _: U) -> R<Rbc> {
        Err(AstError::new("E_CALL_UNKNOWN_HASH", h))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CheckedDefInit;
macro_rules! sw_getters {
    (copy [$($f:ident),+]; ref [$($rf:ident: $rt:ty),+]; slice [$($sf:ident: $st:ty),+];) => {
        $(pub const fn $f(&self) -> U { self.$f })+
        $(pub fn $rf(&self) -> &$rt { &self.$rf })+
        $(pub fn $sf(&self) -> &[$st] { &self.$sf })+
    };
}
impl StoreWorldSsaProgram {
    sw_getters!(
        copy [arity, num_slots, frame_bytes, ret_slot];
        ref [fn_name: str, body: St, entry_pre: Ep];
        slice [callees: Rbc, sw_callees: Rsc, sw_imports: Rsi];
    );
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    pub fn ssa_blake3_hex(&self) -> &Bh {
        &self.ssa_blake3
    }
    pub fn static_stack_bound_bytes(&self) -> U {
        self.frame_bytes
            .saturating_add(8)
            .saturating_add(self.body.max_callee_call_stack(
                &self.callees,
                &self.sw_callees,
                &self.sw_imports,
            ))
    }
    pub fn depth(&self) -> U {
        self.sw_callees
            .iter()
            .map(|c| c.depth)
            .chain(self.sw_imports.iter().map(|c| c.depth))
            .max()
            .unwrap_or(0)
            .saturating_add(1)
    }
}
