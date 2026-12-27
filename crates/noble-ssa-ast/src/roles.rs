#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::{ast::*, merkle::*};
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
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
type RegTuple<'a> = (&'a [u8], &'a [u8], u64, bool);
type PermitTuple<'a> = (u8, O<&'a [u8]>);
pub type PermitKind = rac::CorePermitKind<S>;
pub type ProtectedRegionSpec = rac::CoreProtectedRegionSpec<S>;
pub type PermitConsumptionSpec = rac::CorePermitConsumptionSpec<S, V<U>, SwImportId>;
pub type PermitProductionSpec = rac::CorePermitProductionSpec<S, V<MailboxWordInvariant>, V<U>>;
pub type ParamContractKind = rac::CoreParamContractKind<S>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsTypeError {
    InvalidRoleRule(S),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code(&self) -> &'static str {
        "E_OS_INVALID_ROLE_RULE"
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn message(&self) -> &str {
        match self {
            Self::InvalidRoleRule(m) => m.as_str(),
        }
    }
}
impl fmt::Display for E {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code(), self.message())
    }
}
impl core::error::Error for E {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn re(_e: rac::RolesAstWcCoreError) -> E {
    E::InvalidRoleRule("role".to_string())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ae(e: AstError) -> E {
    E::InvalidRoleRule(e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportId(B3);

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortableSwContract {
    pub spec_id: Blake3Hex,
    pub contract_name: S,
    pub arity: U,
    pub param_kinds: V<K>,
    pub entry_pre: StoreWorldEntryPre,
    pub produces_permit: PermitProductionSpec,
    pub consumes_permit: O<PermitConsumptionSpec>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct OwnedEffectSet {
    pub owned_regions: V<Prs>,
    pub allows_mmio_volatile: bool,
    pub exported_permits: V<Pk>,
    pub consumed_permits: V<Pk>,
    pub required_authorities: V<S>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SwImportId {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn derive(p: &Pr, c: &PortableSwContract, e: &OwnedEffectSet) -> R<Self> {
        let cw = c.val_w(p)?;
        let ew = e.val_w()?;
        let pb = match compute_portable_store_world_prog_blake3(p) {
            Ok(pb) => pb,
            Err(err) => return Err(ae(err)),
        };
        let cb = c.canonical_blake3()?;
        let eb = e.canonical_blake3()?;
        Ok(Self(rac::derive_sw_import_id_with_witness(
            &cw, &ew, &pb, &cb, &eb,
        )))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_bytes(&self) -> &B3 {
        &self.0
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_hex(&self) -> S {
        encode_hex_bytes(&self.0)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_blake3_hex(&self) -> Blake3Hex {
        Blake3Hex::from_digest_bytes(&self.0)
    }
}
impl fmt::Display for SwImportId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pkp(k: &Pk) -> PermitTuple<'_> {
    let custom = match k.custom() {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    };
    (k.tag(), custom)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn raw_ps(ks: &[K]) -> V<rac::CoreRawParamTuple<'_>> {
    let mut out: V<rac::CoreRawParamTuple<'_>> = V::with_capacity(ks.len());
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= ks@.len(), decreases ks@.len() - i)
    )]
    while i < ks.len() {
        let (t, l, w, rg, pm) = ks[i].split();
        let rg_b = match rg {
            Some((r, a)) => Some((r.as_str().as_bytes(), a.as_str().as_bytes())),
            None => None,
        };
        let pm_b = match pm {
            Some(p) => Some(pkp(p)),
            None => None,
        };
        out.push((t, l, w, rg_b, pm_b));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn raw_prod(p: &PermitProductionSpec) -> rac::CoreRawProdTuple<'_> {
    let (pt, pa, ppk, psp, pio, pop, pmb, pbr) = p.split();
    let (kt, kc) = match ppk {
        Some(k) => pkp(k),
        None => (1u8, None),
    };
    let pa_b: &[u8] = match pa {
        Some(s) => s.as_str().as_bytes(),
        None => &[],
    };
    let pmb_s: &[MailboxWordInvariant] = match pmb {
        Some(v) => v.as_slice(),
        None => &[],
    };
    let pbr_s: &[U] = match pbr {
        Some(v) => v.as_slice(),
        None => &[],
    };
    (pt, pa_b, kt, kc, psp, pio, pop, pmb_s, pbr_s)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
enum CmpOrd {
    Lt,
    Eq,
    Gt,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn cmp_bytes(a: &[u8], b: &[u8]) -> CmpOrd {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= min_len,
                min_len <= a@.len(),
                min_len <= b@.len(),
            decreases min_len - i
        )
    )]
    while i < min_len {
        if a[i] < b[i] {
            return CmpOrd::Lt;
        }
        if a[i] > b[i] {
            return CmpOrd::Gt;
        }
        i += 1;
    }
    if a.len() < b.len() {
        CmpOrd::Lt
    } else if a.len() > b.len() {
        CmpOrd::Gt
    } else {
        CmpOrd::Eq
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
trait CanonOrd {
    fn cmp_canon(&self, other: &Self) -> CmpOrd;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CanonOrd for &[u8] {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cmp_canon(&self, other: &Self) -> CmpOrd {
        cmp_bytes(self, other)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CanonOrd for PermitTuple<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cmp_canon(&self, other: &Self) -> CmpOrd {
        if self.0 < other.0 {
            return CmpOrd::Lt;
        }
        if self.0 > other.0 {
            return CmpOrd::Gt;
        }
        match (self.1, other.1) {
            (None, None) => CmpOrd::Eq,
            (None, Some(_)) => CmpOrd::Lt,
            (Some(_), None) => CmpOrd::Gt,
            (Some(a), Some(b)) => cmp_bytes(a, b),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CanonOrd for RegTuple<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cmp_canon(&self, other: &Self) -> CmpOrd {
        match cmp_bytes(self.0, other.0) {
            CmpOrd::Eq => {}
            ord => return ord,
        }
        match cmp_bytes(self.1, other.1) {
            CmpOrd::Eq => {}
            ord => return ord,
        }
        if self.2 < other.2 {
            return CmpOrd::Lt;
        }
        if self.2 > other.2 {
            return CmpOrd::Gt;
        }
        if !self.3 && other.3 {
            CmpOrd::Lt
        } else if self.3 && !other.3 {
            CmpOrd::Gt
        } else {
            CmpOrd::Eq
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn insert_sorted_unique<T: CanonOrd>(out: &mut V<T>, item: T) {
    let mut pos: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant pos <= out@.len(), decreases out@.len() - pos)
    )]
    while pos < out.len() {
        match out[pos].cmp_canon(&item) {
            CmpOrd::Lt => {
                pos += 1;
            }
            CmpOrd::Eq => return,
            CmpOrd::Gt => break,
        }
    }
    out.insert(pos, item);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn unique_permits(xs: &[Pk]) -> V<PermitTuple<'_>> {
    let mut out: V<PermitTuple<'_>> = V::new();
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i)
    )]
    while i < xs.len() {
        insert_sorted_unique(&mut out, pkp(&xs[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PortableSwContract {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                match res {
                    Ok(w) => rac::spec_roles_witness_wf(w),
                    Err(_) => true,
                }
        )
    )]
    fn val_w(&self, p: &Pr) -> R<rac::VerifiedOsRolesWitness> {
        let ps = raw_ps(self.param_kinds.as_slice());
        let pk = self.param_kinds.as_slice();
        let pre = &self.entry_pre;
        let co = match &self.consumes_permit {
            Some(c) => {
                let ok = if c.permit_arg_idx < pk.len() {
                    match &pk[c.permit_arg_idx] {
                        K::AffinePermit { kind } => kind == &c.required_kind,
                        K::Scalar
                        | K::ReadableBuffer { byte_len: _ }
                        | K::WritableBuffer { byte_len: _ }
                        | K::ProtectedRegion(_) => false,
                    }
                } else {
                    false
                };
                Some((
                    c.permit_arg_idx,
                    ok,
                    c.required_authority_id.as_str().as_bytes(),
                    c.bound_request_arg_indices.as_slice(),
                ))
            }
            None => None,
        };
        match rac::verify_os_roles_contract_from_raw_params_core(
            self.contract_name.as_str().as_bytes(),
            self.arity,
            p.arity(),
            pre == p.entry_pre(),
            ps.as_slice(),
            pre.readable_const.as_slice(),
            pre.writable_const.as_slice(),
            raw_prod(&self.produces_permit),
            co,
        ) {
            Ok(w) => Ok(w),
            Err(e) => Err(re(e)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_against_program(&self, p: &Pr) -> R {
        match self.val_w(p) {
            Ok(_w) => Ok(()),
            Err(e) => Err(e),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_blake3(&self) -> R<B3> {
        let ps = raw_ps(self.param_kinds.as_slice());
        let mut ep: V<u8> = V::new();
        match encode_entry_pre_canonical(&self.entry_pre, &mut ep) {
            Ok(()) => {}
            Err(e) => return Err(ae(e)),
        }
        let co = match &self.consumes_permit {
            Some(c) => {
                let (kt, kc) = pkp(&c.required_kind);
                let aid = match &c.required_authority_import_id {
                    Some(id) => Some(id.as_bytes()),
                    None => None,
                };
                Some((
                    c.permit_arg_idx,
                    kt,
                    kc,
                    c.required_authority_id.as_str().as_bytes(),
                    aid,
                    c.bound_request_arg_indices.as_slice(),
                ))
            }
            None => None,
        };
        match rac::hash_portable_contract_core(
            self.spec_id.as_bytes(),
            self.contract_name.as_str().as_bytes(),
            self.arity,
            ps.as_slice(),
            ep.as_slice(),
            raw_prod(&self.produces_permit),
            co,
        ) {
            Ok(h) => Ok(h),
            Err(e) => Err(re(e)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn reg_b(x: &Prs) -> (&[u8], &[u8], u64) {
    (
        x.region_id.as_str().as_bytes(),
        x.authority_id.as_str().as_bytes(),
        x.byte_len,
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OwnedEffectSet {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                match res {
                    Ok(w) => rac::spec_roles_witness_wf(w),
                    Err(_) => true,
                }
        )
    )]
    fn val_w(&self) -> R<rac::VerifiedOsRolesWitness> {
        let mut rs: V<(&[u8], &[u8], u64)> = V::with_capacity(self.owned_regions.len());
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant i <= self.owned_regions@.len(), decreases self.owned_regions@.len() - i)
        )]
        while i < self.owned_regions.len() {
            rs.push(reg_b(&self.owned_regions[i]));
            i += 1;
        }
        let mut ps: V<PermitTuple<'_>> = V::new();
        let mut j: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant j <= self.exported_permits@.len(), decreases self.exported_permits@.len() - j)
        )]
        while j < self.exported_permits.len() {
            ps.push(pkp(&self.exported_permits[j]));
            j += 1;
        }
        let mut k: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant k <= self.consumed_permits@.len(), decreases self.consumed_permits@.len() - k)
        )]
        while k < self.consumed_permits.len() {
            ps.push(pkp(&self.consumed_permits[k]));
            k += 1;
        }
        let mut av: V<&[u8]> = V::with_capacity(self.required_authorities.len());
        let mut m: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant m <= self.required_authorities@.len(), decreases self.required_authorities@.len() - m)
        )]
        while m < self.required_authorities.len() {
            av.push(self.required_authorities[m].as_str().as_bytes());
            m += 1;
        }
        match rac::verify_os_roles_effects_core(rs.as_slice(), ps.as_slice(), av.as_slice()) {
            Ok(w) => Ok(w),
            Err(e) => Err(re(e)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self) -> R {
        match self.val_w() {
            Ok(_w) => Ok(()),
            Err(e) => Err(e),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_blake3(&self) -> R<B3> {
        let _w = self.val_w()?;
        let mut rs: V<RegTuple<'_>> = V::new();
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant i <= self.owned_regions@.len(), decreases self.owned_regions@.len() - i)
        )]
        while i < self.owned_regions.len() {
            let x = &self.owned_regions[i];
            let (r, a, l) = reg_b(x);
            insert_sorted_unique(&mut rs, (r, a, l, x.writable));
            i += 1;
        }
        let exp = unique_permits(self.exported_permits.as_slice());
        let cons = unique_permits(self.consumed_permits.as_slice());
        let mut auths: V<&[u8]> = V::new();
        let mut j: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant j <= self.required_authorities@.len(), decreases self.required_authorities@.len() - j)
        )]
        while j < self.required_authorities.len() {
            insert_sorted_unique(&mut auths, self.required_authorities[j].as_str().as_bytes());
            j += 1;
        }
        match rac::hash_owned_effects_core(
            self.allows_mmio_volatile,
            rs.as_slice(),
            exp.as_slice(),
            cons.as_slice(),
            auths.as_slice(),
        ) {
            Ok(h) => Ok(h),
            Err(e) => Err(re(e)),
        }
    }
}
