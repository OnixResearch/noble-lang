#![forbid(unsafe_code)]
use crate::{ast::*, merkle::*};
use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core as smr;
pub use smr::{
    MailboxWordInvariant, SuccessPredicate, E_OS_INVALID_ROLE_RULE, SW_IMPORT_ID_DOMAIN,
    SW_OWNED_EFFECTS_DOMAIN, SW_PORTABLE_CONTRACT_DOMAIN,
};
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
fn rerr(_: smr::SsaMerkleRolesCoreError) -> E {
    E::InvalidRoleRule("role".into())
}
fn req_ne(s: &str) -> R {
    smr::validate_nonempty_role_label(s.as_bytes()).map_err(rerr)
}
fn pu(v: U, o: &mut VB) -> R {
    push_u32_e(&[v], o)
}
fn ps(s: &str, o: &mut VB) -> R {
    pu(s.len(), o)?;
    push_cstr(s.as_bytes(), o);
    Ok(())
}
fn enc_mwi(m: &Mwi, o: &mut VB) -> R {
    pu(m.arg_idx, o)?;
    push_u64s(&[m.byte_offset, m.min_val, m.max_val], o);
    Ok(())
}
fn enc_opt<T>(opt: O<&T>, o: &mut VB, f: impl FnOnce(&T, &mut VB) -> R) -> R {
    o.push(u8::from(opt.is_some()));
    if let Some(v) = opt {
        f(v, o)?;
    }
    Ok(())
}
fn enc_uniq<T: Ord>(xs: &[T], o: &mut VB, f: impl Fn(&T, &mut VB) -> R) -> R {
    let u: V<_> = xs.iter().collect::<BTreeSet<_>>().into_iter().collect();
    push_list(&u, o, |x, o| f(x, o))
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
);
pstruct!(@eq
    pub ProtectedRegionSpec [+PartialOrd, Ord, Hash] { region_id, authority_id: S; byte_len: u64; writable: bool; }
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
    pub fn derive(p: &Pr, c: &PortableSwContract, e: &OwnedEffectSet) -> R<Self> {
        c.validate_against_program(p)?;
        e.validate()?;
        let pb = compute_portable_store_world_prog_blake3(p).map_err(E::from_ast)?;
        Ok(Self(smr::derive_sw_import_id_digest(
            &pb,
            &c.canonical_blake3()?,
            &e.canonical_blake3()?,
        )))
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
    fn val(&self) -> R {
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
                self.val()?;
                o.push(5);
                ps(n, o)?;
            }
        }
        Ok(())
    }
}
impl Prs {
    fn val(&self) -> R {
        req_ne(&self.region_id)?;
        req_ne(&self.authority_id)?;
        smr::validate_role_buffer_len(self.byte_len).map_err(rerr)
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
type PF<'a> = (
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
    fn fields(&self) -> O<PF<'_>> {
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
    fn val(&self, cps: &[smr::CoreParamRoleSpec]) -> R {
        let Some((tag, auth, kind, pred, io, op_c, mb_c, bound)) = self.fields() else {
            return Ok(());
        };
        req_ne(auth)?;
        kind.val()?;
        let ((ia, ioff), (ho, oa)) = (
            io.unwrap_or((0, 0)),
            op_c.map_or((false, 0), |(a, _)| (true, a)),
        );
        smr::validate_role_permit_production(cps, tag, pred as u8, ia, ioff, ho, oa, mb_c, bound)
            .map_err(rerr)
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
        push_list(mb_c, o, enc_mwi)?;
        push_u32_list(bound, o)
    }
}
impl Pcs {
    fn val(&self, pk: &[K], cps: &[smr::CoreParamRoleSpec]) -> R {
        let Self {
            permit_arg_idx: i,
            required_kind: rk,
            required_authority_id: ra,
            required_authority_import_id: _,
            bound_request_arg_indices: br,
        } = self;
        req_ne(ra)?;
        let km = matches!(pk.get(*i), Some(K::AffinePermit { kind }) if kind == rk);
        smr::validate_role_permit_consumption(cps, *i, km, br).map_err(rerr)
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
    fn to_core(&self) -> R<smr::CoreParamRoleSpec> {
        let (kind_tag, byte_len, writable) = match self {
            Self::Scalar => (1, 0, false),
            Self::ReadableBuffer { byte_len: l } => (2, *l, false),
            Self::WritableBuffer { byte_len: l } => (3, *l, true),
            Self::ProtectedRegion(s) => {
                s.val()?;
                (4, s.byte_len, s.writable)
            }
            Self::AffinePermit { kind } => {
                kind.val()?;
                (5, 0, false)
            }
        };
        Ok(smr::CoreParamRoleSpec {
            kind_tag,
            byte_len,
            writable,
        })
    }
    fn enc(&self, o: &mut VB) -> R {
        match self {
            Self::Scalar => o.push(1),
            Self::ReadableBuffer { byte_len: l } => {
                o.push(2);
                push_u64s(&[*l], o);
            }
            Self::WritableBuffer { byte_len: l } => {
                o.push(3);
                push_u64s(&[*l], o);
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
    pub fn validate_against_program(&self, p: &Pr) -> R {
        let Self {
            spec_id: _,
            contract_name: cn,
            arity: a,
            param_kinds: pk,
            entry_pre: pre,
            produces_permit: pp,
            consumes_permit: cp,
        } = self;
        let cps: V<_> = pk.iter().map(K::to_core).collect::<R<_>>()?;
        let _w = smr::verify_sw_import_role_contract(
            smr::SW_ROLE_VERSION_V2,
            cn.as_bytes(),
            *a,
            p.arity(),
            pre == p.entry_pre(),
            &cps,
            &pre.readable_const,
            &pre.writable_const,
            pp.fields().map_or(0, |f| f.0),
            cp.is_some(),
        )
        .map_err(rerr)?;
        pp.val(&cps)?;
        cp.as_ref().map_or(Ok(()), |c| c.val(pk, &cps))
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
        r.iter().try_for_each(Prs::val)?;
        ep.iter().chain(cp).try_for_each(Pk::val)?;
        ra.iter().try_for_each(|a| req_ne(a))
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
