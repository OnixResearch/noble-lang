#![forbid(unsafe_code)]
use crate::{ast::*, merkle::*};
use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::fmt;
pub const SW_IMPORT_ID_DOMAIN: &str = "noble-sw-import/v2";
pub const SW_PORTABLE_CONTRACT_DOMAIN: &str = "noble-sw-portable-contract/v2";
pub const SW_OWNED_EFFECTS_DOMAIN: &str = "noble-sw-owned-effects/v2";
pub const E_OS_INVALID_ROLE_RULE: &str = "E_OS_INVALID_ROLE_RULE";
type S = String;
type U = usize;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type VB = V<u8>;
type B3 = [u8; 32];
type E = OsTypeError;
type R<T = ()> = Result<T, E>;
type K = ParamContractKind;
type Prs = ProtectedRegionSpec;
type Mwi = MailboxWordInvariant;
type Pk = PermitKind;
type Pcs = PermitConsumptionSpec;
type Sp = SuccessPredicate;
type Ep = StoreWorldEntryPre;
type Pr = StoreWorldSsaProgram;
macro_rules! der_ord {
    ($($i:item)+) => { $(#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] $i)+ };
}
der_eq!(
    pub enum OsTypeError {
        InvalidRoleRule(S),
    }
);
impl E {
    pub const fn code(&self) -> &'static str {
        E_OS_INVALID_ROLE_RULE
    }
    pub fn message(&self) -> &str {
        let Self::InvalidRoleRule(m) = self;
        m
    }
}
impl_err_display!(E, |s| (s.code(), s.message()));
impl FromAstErr for E {
    fn from_ast(e: AstError) -> Self {
        Self::InvalidRoleRule(e.message)
    }
}
fn invalid(msg: impl Into<S>) -> E {
    E::InvalidRoleRule(msg.into())
}
macro_rules! rk {
    ($c:expr) => {
        ensure!($c, invalid("role"))
    };
}
fn req_ne(s: &str) -> R {
    rk!(!s.trim().is_empty());
    Ok(())
}
fn chk_arg(i: U, a: U) -> R {
    rk!(i < a);
    Ok(())
}
fn chk_len(l: u64) -> R {
    rk!(l != 0 && l < (1u64 << 62));
    Ok(())
}
fn pu(v: U, o: &mut VB) -> R {
    push_u32_e(&[v], o)
}
fn ps(s: &str, o: &mut VB) -> R {
    pu(s.len(), o)?;
    push_cstr(s.as_bytes(), o);
    Ok(())
}
fn tf<T>(xs: &[T], f: impl Fn(&T) -> R) -> R {
    xs.iter().try_for_each(f)
}
fn enc_opt<T>(opt: O<&T>, o: &mut VB, f: impl FnOnce(&T, &mut VB) -> R) -> R {
    match opt {
        None => {
            o.push(0);
            Ok(())
        }
        Some(v) => {
            o.push(1);
            f(v, o)
        }
    }
}
fn enc_uniq<T: Ord>(xs: &[T], o: &mut VB, f: impl Fn(&T, &mut VB) -> R) -> R {
    let u: V<_> = xs.iter().collect::<BTreeSet<_>>().into_iter().collect();
    push_list(&u, o, |x, o| f(x, o))
}
#[derive(Clone, Copy)]
enum EA {
    Read,
    Write,
}
fn pre_backs(pre: &Ep, i: U, l: u64, acc: EA) -> bool {
    let has = |xs: &[(U, u64)]| xs.iter().any(|&(a, n)| a == i && n >= l);
    match acc {
        EA::Write => has(&pre.writable_const),
        EA::Read => has(&pre.writable_const) || has(&pre.readable_const),
    }
}
fn chk_word(pk: &[K], i: U, off: u64, acc: EA) -> R {
    rk!(match (acc, pk.get(i)) {
        (EA::Read, Some(K::ReadableBuffer { byte_len } | K::WritableBuffer { byte_len }))
        | (EA::Write, Some(K::WritableBuffer { byte_len })) =>
            u128::from(off).saturating_add(8) <= u128::from(*byte_len),
        _ => false,
    });
    Ok(())
}
der_ord!(
    #[derive(Copy)]
    pub struct SwImportId(B3);
    pub enum PermitKind {
        DrawPermit,
        SealedRecord,
        CreditToken,
        CapabilityGrant,
        Custom(S),
    }
    #[repr(u8)]
    #[derive(Copy)]
    pub enum SuccessPredicate {
        ReturnEqZero = 1,
        ReturnNonZero = 2,
        ReturnSignedNonNegative = 3,
        ReturnSignedPositive = 4,
    }
);
pstruct!(@eq
    pub ProtectedRegionSpec [+PartialOrd, Ord, Hash] { region_id, authority_id: S; byte_len: u64; writable: bool; }
    pub MailboxWordInvariant [+Copy, PartialOrd, Ord, Hash] { arg_idx: U; byte_offset, min_val, max_val: u64; }
    pub PermitConsumptionSpec {
        permit_arg_idx: U; required_kind: Pk; required_authority_id: S;
        required_authority_import_id: O<SwImportId>; bound_request_arg_indices: V<U>;
    }
    pub PortableSwContract {
        spec_id: Blake3Hex; contract_name: S; arity: U; param_kinds: V<K>;
        entry_pre: Ep; produces_permit: PermitProductionSpec; consumes_permit: O<Pcs>;
    }
    pub OwnedEffectSet [+Default] {
        owned_regions: V<Prs>; allows_mmio_volatile: bool;
        exported_permits, consumed_permits: V<Pk>; required_authorities: V<S>;
    }
);
der_eq!(
    pub enum PermitProductionSpec {
        None,
        ReturnValue {
            authority_id: S,
            permit_kind: Pk,
            success_pred: Sp,
            required_op_const: O<(U, i64)>,
            required_mailbox_consts: V<Mwi>,
            bound_request_arg_indices: V<U>,
        },
        ReturnAndMailboxWord {
            authority_id: S,
            permit_kind: Pk,
            success_pred: Sp,
            io_arg_idx: U,
            byte_offset: u64,
            required_op_const: O<(U, i64)>,
            required_mailbox_consts: V<Mwi>,
            bound_request_arg_indices: V<U>,
        },
    }
    pub enum ParamContractKind {
        Scalar,
        ReadableBuffer { byte_len: u64 },
        WritableBuffer { byte_len: u64 },
        ProtectedRegion(Prs),
        AffinePermit { kind: Pk },
    }
);
impl SwImportId {
    pub fn derive(
        child_prog: &Pr,
        contract: &PortableSwContract,
        owned_effects: &OwnedEffectSet,
    ) -> R<Self> {
        contract.validate_against_program(child_prog)?;
        owned_effects.validate()?;
        let ds = [
            compute_portable_store_world_prog_blake3(child_prog).map_err(E::from_ast)?,
            contract.canonical_blake3()?,
            owned_effects.canonical_blake3()?,
        ];
        let mut p = V::with_capacity(99);
        for d in &ds {
            push_cstr(d, &mut p);
        }
        Ok(Self(blake3_domain_raw(SW_IMPORT_ID_DOMAIN, &p)))
    }
    pub fn as_bytes(&self) -> &B3 {
        &self.0
    }
    pub fn to_hex(&self) -> S {
        encode_hex_bytes(&self.0)
    }
    pub fn to_blake3_hex(&self) -> Blake3Hex {
        Blake3Hex::from_digest_bytes(&self.0)
    }
}
impl_str_display!(SwImportId, |s| &s.to_hex());
impl Pk {
    fn validate(&self) -> R {
        if let Self::Custom(n) = self {
            req_ne(n)?;
        }
        Ok(())
    }
    fn enc(&self, o: &mut VB) -> R {
        match self {
            Self::DrawPermit => o.push(1),
            Self::SealedRecord => o.push(2),
            Self::CreditToken => o.push(3),
            Self::CapabilityGrant => o.push(4),
            Self::Custom(n) => {
                self.validate()?;
                o.push(5);
                ps(n, o)?;
            }
        }
        Ok(())
    }
}
impl Prs {
    fn validate(&self) -> R {
        req_ne(&self.region_id)?;
        req_ne(&self.authority_id)?;
        chk_len(self.byte_len)
    }
    fn enc(&self, o: &mut VB) -> R {
        let Self {
            region_id: r,
            authority_id: a,
            byte_len: l,
            writable: w,
        } = self;
        ps(r, o)?;
        ps(a, o)?;
        push_u64s(&[*l], o);
        o.push(u8::from(*w));
        Ok(())
    }
}
impl Mwi {
    pub const fn exact(arg_idx: U, byte_offset: u64, expected_val: u64) -> Self {
        Self::in_range(arg_idx, byte_offset, expected_val, expected_val)
    }
    pub const fn in_range(arg_idx: U, byte_offset: u64, min_val: u64, max_val: u64) -> Self {
        Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        }
    }
    fn validate(&self, a: U, pk: &[K]) -> R {
        let Self {
            arg_idx: i,
            byte_offset: off,
            min_val: lo,
            max_val: hi,
        } = *self;
        chk_arg(i, a)?;
        rk!(lo <= hi);
        chk_word(pk, i, off, EA::Read)
    }
    fn enc(&self, o: &mut VB) -> R {
        let Self {
            arg_idx: i,
            byte_offset: off,
            min_val: lo,
            max_val: hi,
        } = *self;
        pu(i, o)?;
        push_u64s(&[off, lo, hi], o);
        Ok(())
    }
}
type ProdFields<'a> = (
    u8,
    &'a str,
    &'a Pk,
    Sp,
    O<(U, u64)>,
    O<(U, i64)>,
    &'a [Mwi],
    &'a [U],
);
impl PermitProductionSpec {
    fn fields(&self) -> O<ProdFields<'_>> {
        match self {
            Self::None => None,
            Self::ReturnValue {
                authority_id: a,
                permit_kind: k,
                success_pred: p,
                required_op_const: op,
                required_mailbox_consts: mb,
                bound_request_arg_indices: br,
            } => Some((1, a, k, *p, None, *op, mb, br)),
            Self::ReturnAndMailboxWord {
                authority_id: a,
                permit_kind: k,
                success_pred: p,
                io_arg_idx: io,
                byte_offset: bo,
                required_op_const: op,
                required_mailbox_consts: mb,
                bound_request_arg_indices: br,
            } => Some((2, a, k, *p, Some((*io, *bo)), *op, mb, br)),
        }
    }
    fn validate(&self, arity: U, pk: &[K]) -> R {
        let Some((_, auth, kind, _, io, op_c, mb_c, bound)) = self.fields() else {
            return Ok(());
        };
        if let Some((i, off)) = io {
            chk_arg(i, arity)?;
            chk_word(pk, i, off, EA::Write)?;
        }
        req_ne(auth)?;
        kind.validate()?;
        if let Some((a, _)) = op_c {
            chk_arg(a, arity)?;
            rk!(matches!(pk.get(a), Some(K::Scalar)));
        }
        tf(mb_c, |x| x.validate(arity, pk))?;
        tf(bound, |&i| chk_arg(i, arity))
    }
    fn enc(&self, o: &mut VB) -> R {
        let Some((tag, auth, kind, pred, io, op_c, mb_c, bound)) = self.fields() else {
            o.push(0);
            return Ok(());
        };
        o.push(tag);
        ps(auth, o)?;
        kind.enc(o)?;
        o.push(pred as u8);
        if let Some((i, off)) = io {
            pu(i, o)?;
            push_u64s(&[off], o);
        }
        enc_opt(op_c.as_ref(), o, |&(a, v), o| {
            pu(a, o)?;
            o.extend_from_slice(&v.to_le_bytes());
            Ok(())
        })?;
        push_list(mb_c, o, Mwi::enc)?;
        push_u32_list(bound, o)
    }
}
impl Pcs {
    fn validate(&self, arity: U, pk: &[K]) -> R {
        let Self {
            permit_arg_idx: i,
            required_kind: rk,
            required_authority_id: ra,
            required_authority_import_id: _,
            bound_request_arg_indices: br,
        } = self;
        req_ne(ra)?;
        chk_arg(*i, arity)?;
        rk!(matches!(pk.get(*i), Some(K::AffinePermit { kind }) if kind == rk));
        tf(br, |&j| {
            rk!(j < arity && j != *i);
            Ok(())
        })
    }
    fn enc(&self, o: &mut VB) -> R {
        let Self {
            permit_arg_idx: i,
            required_kind: rk,
            required_authority_id: ra,
            required_authority_import_id: ri,
            bound_request_arg_indices: br,
        } = self;
        pu(*i, o)?;
        rk.enc(o)?;
        ps(ra, o)?;
        enc_opt(ri.as_ref(), o, |id, o| {
            o.extend_from_slice(id.as_bytes());
            Ok(())
        })?;
        push_u32_list(br, o)
    }
}
impl K {
    fn validate(&self) -> R {
        match self {
            Self::Scalar => Ok(()),
            Self::ReadableBuffer { byte_len } | Self::WritableBuffer { byte_len } => {
                chk_len(*byte_len)
            }
            Self::ProtectedRegion(s) => s.validate(),
            Self::AffinePermit { kind } => kind.validate(),
        }
    }
    fn enc(&self, o: &mut VB) -> R {
        match self {
            Self::Scalar => o.push(1),
            Self::ReadableBuffer { byte_len } => {
                o.push(2);
                push_u64s(&[*byte_len], o);
            }
            Self::WritableBuffer { byte_len } => {
                o.push(3);
                push_u64s(&[*byte_len], o);
            }
            Self::ProtectedRegion(s) => {
                o.push(4);
                s.enc(o)?;
            }
            Self::AffinePermit { kind } => {
                o.push(5);
                kind.enc(o)?;
            }
        }
        Ok(())
    }
}
impl PortableSwContract {
    pub fn validate_against_program(&self, child_prog: &Pr) -> R {
        let Self {
            spec_id: _,
            contract_name: cn,
            arity: a,
            param_kinds: pk,
            entry_pre: pre,
            produces_permit: pp,
            consumes_permit: cp,
        } = self;
        req_ne(cn)?;
        rk!(*a != 0
            && *a <= 4
            && *a == child_prog.arity()
            && pk.len() == *a
            && pre == child_prog.entry_pre());
        for (i, k) in pk.iter().enumerate() {
            k.validate()?;
            if let Some((acc, len)) = match k {
                K::ReadableBuffer { byte_len } => Some((EA::Read, *byte_len)),
                K::WritableBuffer { byte_len } => Some((EA::Write, *byte_len)),
                K::ProtectedRegion(s) => {
                    Some((if s.writable { EA::Write } else { EA::Read }, s.byte_len))
                }
                K::Scalar | K::AffinePermit { kind: _ } => None,
            } {
                rk!(pre_backs(pre, i, len, acc));
            }
        }
        pp.validate(*a, pk)?;
        cp.as_ref().map_or(Ok(()), |c| c.validate(*a, pk))
    }
    pub fn canonical_blake3(&self) -> R<B3> {
        let Self {
            spec_id: s,
            contract_name: cn,
            arity: a,
            param_kinds: pk,
            entry_pre: pre,
            produces_permit: pp,
            consumes_permit: cp,
        } = self;
        let mut b = V::with_capacity(256);
        push_cstr(s.as_bytes(), &mut b);
        ps(cn, &mut b)?;
        pu(*a, &mut b)?;
        push_list(pk, &mut b, K::enc)?;
        encode_entry_pre_canonical(pre, &mut b).map_err(E::from_ast)?;
        pp.enc(&mut b)?;
        enc_opt(cp.as_ref(), &mut b, Pcs::enc)?;
        Ok(blake3_domain_raw(SW_PORTABLE_CONTRACT_DOMAIN, &b))
    }
}
impl OwnedEffectSet {
    pub fn validate(&self) -> R {
        let Self {
            owned_regions: r,
            allows_mmio_volatile: _,
            exported_permits: ep,
            consumed_permits: cp,
            required_authorities: ra,
        } = self;
        tf(r, Prs::validate)?;
        tf(ep, Pk::validate)?;
        tf(cp, Pk::validate)?;
        tf(ra, |a| req_ne(a))
    }
    pub fn canonical_blake3(&self) -> R<B3> {
        self.validate()?;
        let Self {
            owned_regions: r,
            allows_mmio_volatile: mm,
            exported_permits: ep,
            consumed_permits: cp,
            required_authorities: ra,
        } = self;
        let mut b = V::with_capacity(128);
        b.push(u8::from(*mm));
        enc_uniq(r, &mut b, Prs::enc)?;
        for xs in [ep, cp] {
            enc_uniq(xs, &mut b, Pk::enc)?;
        }
        enc_uniq(ra, &mut b, |a, o| ps(a, o))?;
        Ok(blake3_domain_raw(SW_OWNED_EFFECTS_DOMAIN, &b))
    }
}
