#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::merkle::{decode_hex_bytes, encode_hex_bytes};
use alloc::{
    boxed::Box,
    string::{String, ToString},
    vec::Vec,
};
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
type Calls = V<(bool, U)>;
type Scan = (U, Calls);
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
/// Verbatim string-concatenation formatting shim (zero business logic): writes each piece in
/// order. Every caller assembles its pieces inside Verus-verified code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct StrCat<'a>(&'a [&'a str]);
impl fmt::Display for StrCat<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for p in self.0 {
            f.write_str(p)?;
        }
        Ok(())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum CallTargetKind {
    Builtin,
    Sw,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn concat_strs(parts: &[&str]) -> S {
    StrCat(parts).to_string()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstError {
    pub code: S,
    pub message: S,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AstError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(c: impl Into<S>, m: impl Into<S>) -> Self {
        Self {
            code: c.into(),
            message: m.into(),
        }
    }
}
impl fmt::Display for AstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}
impl core::error::Error for AstError {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex(S);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bh {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse(r: &str) -> R<Self> {
        match smr::validate_blake3_hex_lower(r.as_bytes()) {
            Ok(()) => Ok(Self(r.to_string())),
            Err(e) => Err(AstError::new(e.error_code(), "hex")),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_digest_bytes(b: &[u8; 32]) -> Self {
        Self(encode_hex_bytes(b))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_str().as_bytes()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes_32(&self) -> R<[u8; 32]> {
        let v = decode_hex_bytes(self.0.as_str())?;
        if v.len() != 32 {
            return Err(AstError::new(rac::E_INVALID_BLAKE3_HEX, "32B"));
        }
        let mut o = [0u8; 32];
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= 32,
                v@.len() == 32,
            decreases 32 - i
        ))]
        while i < 32 {
            o[i] = v[i];
            i += 1;
        }
        Ok(o)
    }
}
impl fmt::Display for Bh {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl AsRef<str> for Bh {
    fn as_ref(&self) -> &str {
        &self.0
    }
}
impl PartialEq<str> for Bh {
    fn eq(&self, o: &str) -> bool {
        self.0.as_str() == o
    }
}
impl PartialEq<&str> for Bh {
    fn eq(&self, o: &&str) -> bool {
        self.0.as_str() == *o
    }
}
impl PartialEq<S> for Bh {
    fn eq(&self, o: &S) -> bool {
        self.0.as_str() == o.as_str()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WritableTableExtent {
    pub ptr_arg: U,
    pub cap_arg: U,
    pub elem_stride: u64,
    pub max_cap: u64,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldSsaProgram {
    pub(crate) fn_name: S,
    pub(crate) arity: U,
    pub(crate) num_slots: U,
    pub(crate) frame_bytes: U,
    pub(crate) ret_slot: U,
    pub(crate) body: St,
    pub(crate) entry_pre: Ep,
    pub(crate) callees: V<Rbc>,
    pub(crate) sw_callees: V<Rsc>,
    pub(crate) sw_imports: V<Rsi>,
    pub(crate) ssa_blake3: Bh,
    pub(crate) _def_init_checked: CheckedDefInit,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Clone for StoreWorldStmt {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    fn clone(&self) -> Self {
        match self {
            Self::Nop => Self::Nop,
            Self::SetConst { dst, imm } => Self::SetConst {
                dst: *dst,
                imm: *imm,
            },
            Self::Copy { dst, src } => Self::Copy {
                dst: *dst,
                src: *src,
            },
            Self::BinOp { op, dst, lhs, rhs } => Self::BinOp {
                op: *op,
                dst: *dst,
                lhs: *lhs,
                rhs: *rhs,
            },
            Self::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => Self::Load {
                rc: *rc,
                width: *width,
                dst: *dst,
                base: *base,
                idx: *idx,
            },
            Self::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => Self::LoadBE {
                rc: *rc,
                width: *width,
                dst: *dst,
                base: *base,
                idx: *idx,
            },
            Self::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => Self::Store {
                rc: *rc,
                width: *width,
                base: *base,
                idx: *idx,
                val: *val,
            },
            Self::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => Self::StoreBE {
                rc: *rc,
                width: *width,
                base: *base,
                idx: *idx,
                val: *val,
            },
            Self::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => Self::Call {
                dst: *dst,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.clone(),
                args: args.clone(),
            },
            Self::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => Self::CallSW {
                dst: *dst,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.clone(),
                args: args.clone(),
            },
            Self::IfNz {
                cond,
                then_body,
                else_body,
            } => Self::IfNz {
                cond: *cond,
                then_body: Box::new((**then_body).clone()),
                else_body: Box::new((**else_body).clone()),
            },
            Self::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => Self::ForLoop {
                count_slot: *count_slot,
                iter_slot: *iter_slot,
                body: Box::new((**body).clone()),
            },
            Self::BreakIf { cond_slot } => Self::BreakIf {
                cond_slot: *cond_slot,
            },
            Self::Pair(a, b) => Self::Pair(Box::new((**a).clone()), Box::new((**b).clone())),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WritableTableExtent {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn stride_shift(&self) -> R<U> {
        let s = self;
        match smr::validate_writable_table_extent(s.ptr_arg, s.cap_arg, s.elem_stride, s.max_cap) {
            Ok(shift) => Ok(shift),
            Err(e) => Err(AstError::new(e.error_code(), "wt")),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl St {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    fn walk(&self, sc: &mut U, c: &mut Calls) {
        match self {
            Self::Nop | Self::Pair(_, _) => {}
            _ => {
                *sc = sc.saturating_add(1);
            }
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn scan(&self) -> Scan {
        let mut sc: U = 0;
        let mut cs: Calls = V::new();
        self.walk(&mut sc, &mut cs);
        (sc, cs)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn stmt_count(&self) -> U {
        self.scan().0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn call_count(&self) -> U {
        self.scan().1.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn max_callee_call_stack(&self, cs: &[Rbc], sc: &[Rsc], si: &[Rsi]) -> U {
        let calls = self.scan().1;
        wps::compute_max_callee_stack_views_core(calls.as_slice(), cs, sc, si)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CalleeLookup {
    fn resolve_builtin(&self, h: &str, arity: U, idx: U) -> R<Rbc>;
    fn resolve_sw(&self, h: &str, _arity: U, _idx: U) -> R<ResolvedSwTarget> {
        Err(AstError::new(
            "E_SW_CALLEE_UNKNOWN_HASH",
            concat_strs(&["sw:", h]),
        ))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default)]
pub struct EmptyCalleeResolver;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CalleeLookup for EmptyCalleeResolver {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn resolve_builtin(&self, h: &str, _arity: U, _idx: U) -> R<Rbc> {
        Err(AstError::new("E_CALL_UNKNOWN_HASH", h))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CheckedDefInit;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreWorldSsaProgram {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn arity(&self) -> U {
        self.arity
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn num_slots(&self) -> U {
        self.num_slots
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn frame_bytes(&self) -> U {
        self.frame_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ret_slot(&self) -> U {
        self.ret_slot
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn body(&self) -> &St {
        &self.body
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn entry_pre(&self) -> &Ep {
        &self.entry_pre
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn callees(&self) -> &[Rbc] {
        self.callees.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sw_callees(&self) -> &[Rsc] {
        self.sw_callees.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sw_imports(&self) -> &[Rsi] {
        self.sw_imports.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ssa_blake3_hex(&self) -> &Bh {
        &self.ssa_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn static_stack_bound_bytes(&self) -> U {
        let s = self;
        let (n, cs) = s.body.scan();
        let h = [s.arity, s.num_slots, s.frame_bytes, s.ret_slot];
        wps::eval_ssa_prog_stack_bound_direct_core(
            h,
            n,
            cs.as_slice(),
            s.callees.as_slice(),
            s.sw_callees.as_slice(),
            s.sw_imports.as_slice(),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn depth(&self) -> U {
        wps::eval_ssa_prog_depth_views_core(self.sw_callees.as_slice(), self.sw_imports.as_slice())
    }
}
