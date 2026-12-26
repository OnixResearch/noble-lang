#![forbid(unsafe_code)]
use crate::merkle::{decode_hex_bytes, encode_hex_bytes};
use alloc::{boxed::Box, string::String, vec, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core as smr;
pub use smr::{BuiltinCalleeKind, ByteOrder, LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth};
type U = usize;
type S = String;
type V<T> = Vec<T>;
type B<T> = Box<T>;
type R<T> = Result<T, AstError>;
type Bh = Blake3Hex;
type Ep = StoreWorldEntryPre;
type St = StoreWorldStmt;
type Rbc = ResolvedBuiltinCallee;
type Rsc = ResolvedSwCallee;
type Rsi = ResolvedSwImport;
pub const MAX_STORE_WORLD_SSA_BYTES: U = 1024 * 1024;
pub const MAX_SW_NESTING_DEPTH: U = smr::SSA_MAX_NESTING_DEPTH;
pub const MAX_SW_SLOTS: U = smr::SSA_MAX_SLOTS;
pub const MAX_SW_FRAME_BYTES: U = smr::SSA_MAX_FRAME_BYTES;
pub const MAX_SW_STATIC_STACK_BYTES: U = (1 << 20) - 1;
pub const MAX_SW_CALL_DEPTH: U = 64;
macro_rules! ensure {
    ($c:expr, $e:expr) => {
        if !($c) {
            return Err($e);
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
    pub fn new(c: impl Into<S>, m: impl Into<S>) -> Self {
        Self {
            code: c.into(),
            message: m.into(),
        }
    }
}
impl_err_display!(AstError, |s| (&s.code, &s.message));
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex(S);
impl Bh {
    pub fn parse(raw: &str) -> R<Self> {
        smr::validate_blake3_hex_lower(raw.as_bytes())
            .map_err(|e| AstError::new(e.error_code(), "hex"))?;
        Ok(Self(raw.into()))
    }
    pub fn from_digest_bytes(b: &[u8; 32]) -> Self {
        Self(encode_hex_bytes(b))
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
            .map_err(|_| AstError::new("E_INVALID_BLAKE3_HEX", "32B"))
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
#[derive(Clone, Copy)]
pub(crate) enum CallKind {
    Builtin,
    StoreWorld,
}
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
            rc: MemRegionClass,
            width: LoadWidth,
            dst: U,
            base: U,
            idx: U,
        },
        LoadBE {
            rc: MemRegionClass,
            width: LoadWidth,
            dst: U,
            base: U,
            idx: U,
        },
        Store {
            rc: MemRegionClass,
            width: StoreWidth,
            base: U,
            idx: U,
            val: U,
        },
        StoreBE {
            rc: MemRegionClass,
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
        smr::validate_writable_table_extent(
            self.ptr_arg,
            self.cap_arg,
            self.elem_stride,
            self.max_cap,
        )
        .map_err(|e| AstError::new(e.error_code(), "wt"))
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
    fn fold(&self, f: &impl Fn(&Self) -> U, c: fn(U, U) -> U) -> U {
        let b = f(self);
        match self {
            Self::IfNz {
                cond: _,
                then_body: x,
                else_body: y,
            }
            | Self::Pair(x, y) => c(b, c(x.fold(f, c), y.fold(f, c))),
            Self::ForLoop {
                count_slot: _,
                iter_slot: _,
                body,
            } => c(b, body.fold(f, c)),
            _ => b,
        }
    }
    pub fn stmt_count(&self) -> U {
        self.fold(
            &|s| U::from(!matches!(s, Self::Nop | Self::Pair(_, _))),
            U::saturating_add,
        )
    }
    pub fn call_count(&self) -> U {
        self.fold(&|s| U::from(s.call_target().is_some()), U::saturating_add)
    }
    pub fn max_callee_call_stack(&self, cs: &[Rbc], sc: &[Rsc], si: &[Rsi]) -> U {
        self.fold(
            &|s| {
                match s.call_target() {
                    Some((CallKind::Builtin, i)) => cs
                        .iter()
                        .find(|c| c.callee_idx == i)
                        .map(|c| c.static_stack_bytes),
                    Some((CallKind::StoreWorld, i)) => sc
                        .iter()
                        .map(|c| (c.callee_idx, c.static_stack_bytes))
                        .chain(si.iter().map(|c| (c.callee_idx, c.static_stack_bytes)))
                        .find(|&(j, _)| j == i)
                        .map(|(_, b)| b),
                    None => None,
                }
                .map_or(0, |b| b.saturating_add(8))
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
