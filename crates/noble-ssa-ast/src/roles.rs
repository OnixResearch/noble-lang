#![forbid(unsafe_code)]
use crate::{ast::*, merkle::*};
use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::{roles_ast_wc_core as rac, ssa_merkle_roles_core as smr};
pub use smr::{
    MailboxWordInvariant, SuccessPredicate, E_OS_INVALID_ROLE_RULE, SW_IMPORT_ID_DOMAIN,
    SW_OWNED_EFFECTS_DOMAIN, SW_PORTABLE_CONTRACT_DOMAIN,
};
type S = String;
type U = usize;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type B3 = [u8; 32];
type E = OsTypeError;
type R<T = ()> = Result<T, E>;
type K = ParamContractKind;
type Prs = ProtectedRegionSpec;
type Pk = PermitKind;
type Pr = StoreWorldSsaProgram;
pub type PermitKind = rac::CorePermitKind<S>;
pub type ProtectedRegionSpec = rac::CoreProtectedRegionSpec<S>;
pub type PermitConsumptionSpec = rac::CorePermitConsumptionSpec<S, V<U>, SwImportId>;
pub type PermitProductionSpec = rac::CorePermitProductionSpec<S, V<MailboxWordInvariant>, V<U>>;
pub type ParamContractKind = rac::CoreParamContractKind<S>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsTypeError {
    InvalidRoleRule(S),
}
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
fn re(_: rac::RolesAstWcCoreError) -> E {
    E::InvalidRoleRule("role".into())
}
fn ae(e: AstError) -> E {
    E::InvalidRoleRule(e.message)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportId(B3);
pstruct!(@eq
    pub PortableSwContract {
        spec_id: Blake3Hex; contract_name: S; arity: U; param_kinds: V<K>;
        entry_pre: StoreWorldEntryPre; produces_permit: PermitProductionSpec; consumes_permit: O<PermitConsumptionSpec>;
    }
    pub OwnedEffectSet [+Default] {
        owned_regions: V<Prs>; allows_mmio_volatile: bool;
        exported_permits, consumed_permits: V<Pk>; required_authorities: V<S>;
    }
);
impl SwImportId {
    pub fn derive(p: &Pr, c: &PortableSwContract, e: &OwnedEffectSet) -> R<Self> {
        let (cw, ew) = (c.val_w(p)?, e.val_w()?);
        let pb = compute_portable_store_world_prog_blake3(p).map_err(ae)?;
        let (cb, eb) = (c.canonical_blake3()?, e.canonical_blake3()?);
        Ok(Self(rac::derive_sw_import_id_with_witness(
            &cw, &ew, &pb, &cb, &eb,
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
fn pkp(k: &Pk) -> (u8, O<&[u8]>) {
    (k.tag(), k.custom().map(S::as_bytes))
}
fn raw_ps(ks: &[K]) -> V<rac::CoreRawParamTuple<'_>> {
    ks.iter()
        .map(|k| {
            let (t, l, w, rg, pm) = k.split();
            (
                t,
                l,
                w,
                rg.map(|(r, a)| (r.as_bytes(), a.as_bytes())),
                pm.map(pkp),
            )
        })
        .collect()
}
fn raw_prod(p: &PermitProductionSpec) -> rac::CoreRawProdTuple<'_> {
    let (pt, pa, ppk, psp, pio, pop, pmb, pbr) = p.split();
    let (kt, kc) = ppk.map_or((1, None), pkp);
    (
        pt,
        pa.map_or(&[], S::as_bytes),
        kt,
        kc,
        psp,
        pio,
        pop,
        pmb.map_or(&[], V::as_slice),
        pbr.map_or(&[], V::as_slice),
    )
}
fn uniq<'a, T: Ord, Y>(xs: &'a [T], f: impl Fn(&'a T) -> Y) -> V<Y> {
    xs.iter()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(f)
        .collect()
}
impl PortableSwContract {
    fn val_w(&self, p: &Pr) -> R<rac::VerifiedOsRolesWitness> {
        let (ps, pk, pre) = (
            raw_ps(&self.param_kinds),
            &self.param_kinds,
            &self.entry_pre,
        );
        let co = self.consumes_permit.as_ref().map(|c| {
            let ok = matches!(pk.get(c.permit_arg_idx), Some(K::AffinePermit { kind }) if kind == &c.required_kind);
            (c.permit_arg_idx, ok, c.required_authority_id.as_bytes(), c.bound_request_arg_indices.as_slice())
        });
        rac::verify_os_roles_contract_from_raw_params_core(
            self.contract_name.as_bytes(),
            self.arity,
            p.arity(),
            pre == p.entry_pre(),
            &ps,
            &pre.readable_const,
            &pre.writable_const,
            raw_prod(&self.produces_permit),
            co,
        )
        .map_err(re)
    }
    pub fn validate_against_program(&self, p: &Pr) -> R {
        self.val_w(p).map(|_| ())
    }
    pub fn canonical_blake3(&self) -> R<B3> {
        let (ps, mut ep) = (raw_ps(&self.param_kinds), V::new());
        encode_entry_pre_canonical(&self.entry_pre, &mut ep).map_err(ae)?;
        let co = self.consumes_permit.as_ref().map(|c| {
            let (kt, kc) = pkp(&c.required_kind);
            let aid = c
                .required_authority_import_id
                .as_ref()
                .map(SwImportId::as_bytes);
            (
                c.permit_arg_idx,
                kt,
                kc,
                c.required_authority_id.as_bytes(),
                aid,
                c.bound_request_arg_indices.as_slice(),
            )
        });
        rac::hash_portable_contract_core(
            self.spec_id.as_bytes(),
            self.contract_name.as_bytes(),
            self.arity,
            &ps,
            &ep,
            raw_prod(&self.produces_permit),
            co,
        )
        .map_err(re)
    }
}
fn reg_b(x: &Prs) -> (&[u8], &[u8], u64) {
    (
        x.region_id.as_bytes(),
        x.authority_id.as_bytes(),
        x.byte_len,
    )
}
impl OwnedEffectSet {
    fn val_w(&self) -> R<rac::VerifiedOsRolesWitness> {
        let rs: V<_> = self.owned_regions.iter().map(reg_b).collect();
        let ps: V<_> = self
            .exported_permits
            .iter()
            .chain(&self.consumed_permits)
            .map(pkp)
            .collect();
        let av: V<_> = self.required_authorities.iter().map(S::as_bytes).collect();
        rac::verify_os_roles_effects_core(&rs, &ps, &av).map_err(re)
    }
    pub fn validate(&self) -> R {
        self.val_w().map(|_| ())
    }
    pub fn canonical_blake3(&self) -> R<B3> {
        let _w = self.val_w()?;
        let rs = uniq(&self.owned_regions, |x| {
            let (r, a, l) = reg_b(x);
            (r, a, l, x.writable)
        });
        rac::hash_owned_effects_core(
            self.allows_mmio_volatile,
            &rs,
            &uniq(&self.exported_permits, pkp),
            &uniq(&self.consumed_permits, pkp),
            &uniq(&self.required_authorities, S::as_bytes),
        )
        .map_err(re)
    }
}
