#![forbid(unsafe_code)]
use crate::merkle::{decode_hex_bytes, encode_hex_bytes};
use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::{
    roles_ast_wc_core as rac, ssa_merkle_roles_core as smr, wc_pin_ssa_core as wps,
};
pub use rac::{
    MAX_STORE_WORLD_SSA_BYTES, MAX_SW_CALL_DEPTH, MAX_SW_FRAME_BYTES, MAX_SW_NESTING_DEPTH,
    MAX_SW_SLOTS, MAX_SW_STATIC_STACK_BYTES,
};
pub use smr::{BuiltinCalleeKind, ByteOrder, LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth};
type U = usize;
type S = String;
type V<T> = Vec<T>;
type B<T> = Box<T>;
type R<T> = Result<T, AstError>;
type Bh = Blake3Hex;
type Ep = StoreWorldEntryPre;
type St = StoreWorldStmt;
pub type ResolvedBuiltinCallee = rac::CoreResolvedBuiltinCallee<S, Bh>;
pub type ResolvedSwCallee = rac::CoreResolvedSwCallee<S, Bh, Ep>;
pub type ResolvedSwImport = rac::CoreResolvedSwImport<S, Bh, Ep>;
pub type ResolvedSwTarget = rac::CoreResolvedSwTarget<ResolvedSwCallee, ResolvedSwImport>;
type V2 = V<(U, u64)>;
pub type StoreWorldEntryPre =
    rac::CoreStoreWorldEntryPre<V2, V2, V<(U, U, u64)>, V<WritableTableExtent>, V<(U, u64, u64)>>;
type Rbc = ResolvedBuiltinCallee;
type Rsc = ResolvedSwCallee;
type Rsi = ResolvedSwImport;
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
macro_rules! pstruct {
    (@eq $($fv:vis $n:ident $([+$($d:ident),+])? { $($($f:ident),+ : $t:ty;)+ })+) => {
        $(#[derive(Clone, Debug, PartialEq, Eq $($(, $d)+)?)] pub struct $n { $($($fv $f: $t,)+)+ })+
    };
}
pub(crate) use {ensure, impl_err_display, impl_str_display, pstruct};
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
    pub fn parse(r: &str) -> R<Self> {
        smr::validate_blake3_hex_lower(r.as_bytes())
            .map(|()| Self(r.into()))
            .map_err(|e| AstError::new(e.error_code(), "hex"))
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
            .map_err(|_| AstError::new(rac::E_INVALID_BLAKE3_HEX, "32B"))
    }
}
impl_str_display!(Bh, |s| &s.0);
impl AsRef<str> for Bh {
    fn as_ref(&self) -> &str {
        &self.0
    }
}
macro_rules! eq_b3 {
    ($($t:ty),+) => { $(impl PartialEq<$t> for Bh { fn eq(&self, o: &$t) -> bool { self.0.as_str() == AsRef::<str>::as_ref(o) } })+ };
}
eq_b3!(str, &str, S);
pstruct!(@eq
    pub WritableTableExtent { ptr_arg, cap_arg: U; elem_stride, max_cap: u64; }
    pub(crate) StoreWorldSsaProgram {
        fn_name: S; arity, num_slots, frame_bytes, ret_slot: U; body: St; entry_pre: Ep;
        callees: V<Rbc>; sw_callees: V<Rsc>; sw_imports: V<Rsi>; ssa_blake3: Bh;
        _def_init_checked: CheckedDefInit;
    }
);
#[derive(Clone, Debug, PartialEq, Eq)]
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
impl WritableTableExtent {
    pub fn stride_shift(&self) -> R<U> {
        let s = self;
        smr::validate_writable_table_extent(s.ptr_arg, s.cap_arg, s.elem_stride, s.max_cap)
            .map_err(|e| AstError::new(e.error_code(), "wt"))
    }
}
impl St {
    fn walk(&self, sc: &mut U, c: &mut V<(bool, U)>) {
        if !matches!(self, Self::Nop | Self::Pair(_, _)) {
            *sc = sc.saturating_add(1);
        }
        match self {
            Self::Call {
                dst: _,
                callee_idx: i,
                callee_hash: _,
                args: _,
            } => c.push((false, *i)),
            Self::CallSW {
                dst: _,
                callee_idx: i,
                callee_hash: _,
                args: _,
            } => c.push((true, *i)),
            Self::IfNz {
                cond: _,
                then_body: x,
                else_body: y,
            }
            | Self::Pair(x, y) => {
                x.walk(sc, c);
                y.walk(sc, c);
            }
            Self::ForLoop {
                count_slot: _,
                iter_slot: _,
                body: x,
            } => x.walk(sc, c),
            _ => {}
        }
    }
    fn scan(&self) -> (U, V<(bool, U)>) {
        let (mut sc, mut cs) = (0, V::new());
        self.walk(&mut sc, &mut cs);
        (sc, cs)
    }
    pub fn stmt_count(&self) -> U {
        self.scan().0
    }
    pub fn call_count(&self) -> U {
        self.scan().1.len()
    }
    pub fn max_callee_call_stack(&self, cs: &[Rbc], sc: &[Rsc], si: &[Rsi]) -> U {
        wps::compute_max_callee_stack_views_core(&self.scan().1, cs, sc, si)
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
    (c [$($f:ident),+]; r [$($rf:ident: $rt:ty),+]; s [$($sf:ident: $st:ty),+];) => {
        $(pub const fn $f(&self) -> U { self.$f })+
        $(pub fn $rf(&self) -> &$rt { &self.$rf })+
        $(pub fn $sf(&self) -> &[$st] { &self.$sf })+
    };
}
impl StoreWorldSsaProgram {
    sw_getters!(
        c [arity, num_slots, frame_bytes, ret_slot];
        r [fn_name: str, body: St, entry_pre: Ep];
        s [callees: Rbc, sw_callees: Rsc, sw_imports: Rsi];
    );
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    pub const fn ssa_blake3_hex(&self) -> &Bh {
        &self.ssa_blake3
    }
    pub fn static_stack_bound_bytes(&self) -> U {
        let (s, (n, cs)) = (self, self.body.scan());
        let h = [s.arity, s.num_slots, s.frame_bytes, s.ret_slot];
        wps::eval_ssa_prog_stack_bound_direct_core(
            h,
            n,
            &cs,
            &s.callees,
            &s.sw_callees,
            &s.sw_imports,
        )
    }
    pub fn depth(&self) -> U {
        wps::eval_ssa_prog_depth_views_core(&self.sw_callees, &self.sw_imports)
    }
}
