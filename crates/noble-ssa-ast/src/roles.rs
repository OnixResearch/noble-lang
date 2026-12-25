#![forbid(unsafe_code)]
use crate::{ast::*, merkle::*};
use alloc::{collections::BTreeSet, format, string::String, vec::Vec};
use core::fmt;
pub const SW_IMPORT_ID_DOMAIN: &str = "noble-sw-import/v2";
pub const SW_PORTABLE_CONTRACT_DOMAIN: &str = "noble-sw-portable-contract/v2";
pub const SW_OWNED_EFFECTS_DOMAIN: &str = "noble-sw-owned-effects/v2";
pub const E_OS_INVALID_ROLE_RULE: &str = "E_OS_INVALID_ROLE_RULE";
type R<T = ()> = Result<T, OsTypeError>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsTypeError {
    InvalidRoleRule(String),
}
impl OsTypeError {
    pub const fn code(&self) -> &'static str {
        E_OS_INVALID_ROLE_RULE
    }
    pub fn message(&self) -> &str {
        let Self::InvalidRoleRule(m) = self;
        m
    }
}
impl_err_display!(OsTypeError, |s| (s.code(), s.message()));
impl FromAstErr for OsTypeError {
    fn from_ast(e: AstError) -> Self {
        Self::InvalidRoleRule(e.message)
    }
}
fn invalid(msg: impl Into<String>) -> OsTypeError {
    OsTypeError::InvalidRoleRule(msg.into())
}
fn req_ne(s: &str, what: &str) -> R {
    ensure!(!s.trim().is_empty(), invalid(format!("{what} empty")));
    Ok(())
}
fn chk_arg(idx: usize, arity: usize, what: &str) -> R {
    ensure!(idx < arity, invalid(format!("{what} {idx} >= {arity}")));
    Ok(())
}
fn chk_len(len: u64, what: &str) -> R {
    ensure!(
        len != 0 && len < (1u64 << 62),
        invalid(format!("{what} len {len} OOB"))
    );
    Ok(())
}
fn push_str(s: &str, lbl: &str, out: &mut Vec<u8>) -> R {
    push_u32_e(&[s.len()], lbl, out)?;
    push_cstr(s.as_bytes(), out);
    Ok(())
}
fn enc_opt<T>(opt: Option<&T>, out: &mut Vec<u8>, f: impl FnOnce(&T, &mut Vec<u8>) -> R) -> R {
    match opt {
        None => {
            out.push(0);
            Ok(())
        }
        Some(v) => {
            out.push(1);
            f(v, out)
        }
    }
}
fn enc_unique<T: Ord>(
    items: &[T],
    lbl: &str,
    out: &mut Vec<u8>,
    f: impl Fn(&T, &mut Vec<u8>) -> R,
) -> R {
    let uniq: Vec<_> = items.iter().collect::<BTreeSet<_>>().into_iter().collect();
    push_list(&uniq, lbl, out, |x, o| f(x, o))
}
#[derive(Clone, Copy)]
enum EA {
    Read,
    Write,
}
fn pre_backs(pre: &StoreWorldEntryPre, idx: usize, len: u64, acc: EA) -> bool {
    let has = |xs: &[(usize, u64)]| xs.iter().any(|&(a, n)| a == idx && n >= len);
    match acc {
        EA::Write => has(&pre.writable_const),
        EA::Read => has(&pre.writable_const) || has(&pre.readable_const),
    }
}
fn chk_word(pk: &[ParamContractKind], idx: usize, off: u64, acc: EA, what: &str) -> R {
    use ParamContractKind as K;
    ensure!(
        match (acc, pk.get(idx)) {
            (EA::Read, Some(K::ReadableBuffer { byte_len } | K::WritableBuffer { byte_len }))
            | (EA::Write, Some(K::WritableBuffer { byte_len })) =>
                u128::from(off).saturating_add(8) <= u128::from(*byte_len),
            _ => false,
        },
        invalid(what)
    );
    Ok(())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportId([u8; 32]);
impl SwImportId {
    pub fn derive(
        child_prog: &StoreWorldSsaProgram,
        contract: &PortableSwContract,
        owned_effects: &OwnedEffectSet,
    ) -> Result<Self, OsTypeError> {
        contract.validate_against_program(child_prog)?;
        owned_effects.validate()?;
        let (pb, cb, eb) = (
            compute_portable_store_world_prog_blake3(child_prog).map_err(OsTypeError::from_ast)?,
            contract.canonical_blake3()?,
            owned_effects.canonical_blake3()?,
        );
        let mut p = Vec::with_capacity(99);
        for d in [&pb, &cb, &eb] {
            push_cstr(d, &mut p);
        }
        Ok(Self(blake3_domain_raw(SW_IMPORT_ID_DOMAIN, &p)))
    }
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
    pub fn to_hex(&self) -> String {
        encode_hex_bytes(&self.0)
    }
    pub fn to_blake3_hex(&self) -> Blake3Hex {
        Blake3Hex::from_digest_bytes(&self.0)
    }
}
impl_str_display!(SwImportId, |s| &s.to_hex());
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PermitKind {
    DrawPermit,
    SealedRecord,
    CreditToken,
    CapabilityGrant,
    Custom(String),
}
impl PermitKind {
    fn validate(&self) -> R {
        if let Self::Custom(n) = self {
            req_ne(n, "Custom PermitKind")?;
        }
        Ok(())
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        match self {
            Self::DrawPermit => out.push(1),
            Self::SealedRecord => out.push(2),
            Self::CreditToken => out.push(3),
            Self::CapabilityGrant => out.push(4),
            Self::Custom(n) => {
                self.validate()?;
                out.push(5);
                push_str(n, "permit_kind", out)?;
            }
        }
        Ok(())
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuccessPredicate {
    ReturnEqZero = 1,
    ReturnNonZero = 2,
    ReturnSignedNonNegative = 3,
    ReturnSignedPositive = 4,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProtectedRegionSpec {
    pub region_id: String,
    pub authority_id: String,
    pub byte_len: u64,
    pub writable: bool,
}
impl ProtectedRegionSpec {
    fn validate(&self) -> R {
        req_ne(&self.region_id, "region_id")?;
        req_ne(&self.authority_id, "authority_id")?;
        chk_len(self.byte_len, &self.region_id)
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        let Self {
            region_id,
            authority_id,
            byte_len,
            writable,
        } = self;
        push_str(region_id, "region_id", out)?;
        push_str(authority_id, "authority_id", out)?;
        push_u64s(&[*byte_len], out);
        out.push(u8::from(*writable));
        Ok(())
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MailboxWordInvariant {
    pub arg_idx: usize,
    pub byte_offset: u64,
    pub min_val: u64,
    pub max_val: u64,
}
impl MailboxWordInvariant {
    pub const fn exact(arg_idx: usize, byte_offset: u64, expected_val: u64) -> Self {
        Self::in_range(arg_idx, byte_offset, expected_val, expected_val)
    }
    pub const fn in_range(arg_idx: usize, byte_offset: u64, min_val: u64, max_val: u64) -> Self {
        Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        }
    }
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> R {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        chk_arg(arg_idx, arity, "MailboxWordInvariant arg_idx")?;
        ensure!(min_val <= max_val, invalid("min_val > max_val"));
        chk_word(
            pk,
            arg_idx,
            byte_offset,
            EA::Read,
            "MailboxWordInvariant OOB",
        )
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        push_u32_e(&[arg_idx], "mailbox_const.arg_idx", out)?;
        push_u64s(&[byte_offset, min_val, max_val], out);
        Ok(())
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PermitProductionSpec {
    None,
    ReturnValue {
        authority_id: String,
        permit_kind: PermitKind,
        success_pred: SuccessPredicate,
        required_op_const: Option<(usize, i64)>,
        required_mailbox_consts: Vec<MailboxWordInvariant>,
        bound_request_arg_indices: Vec<usize>,
    },
    ReturnAndMailboxWord {
        authority_id: String,
        permit_kind: PermitKind,
        success_pred: SuccessPredicate,
        io_arg_idx: usize,
        byte_offset: u64,
        required_op_const: Option<(usize, i64)>,
        required_mailbox_consts: Vec<MailboxWordInvariant>,
        bound_request_arg_indices: Vec<usize>,
    },
}
impl PermitProductionSpec {
    fn fields(
        &self,
    ) -> Option<(
        u8,
        &str,
        &PermitKind,
        SuccessPredicate,
        Option<(usize, u64)>,
        Option<(usize, i64)>,
        &[MailboxWordInvariant],
        &[usize],
    )> {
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
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> R {
        let Some((_, auth, kind, _, io, op_c, mb_c, bound)) = self.fields() else {
            return Ok(());
        };
        if let Some((io_idx, off)) = io {
            chk_arg(io_idx, arity, "io_arg_idx")?;
            chk_word(pk, io_idx, off, EA::Write, "mailbox io_arg_idx OOB")?;
        }
        req_ne(auth, "authority_id")?;
        kind.validate()?;
        if let Some((a, _)) = op_c {
            chk_arg(a, arity, "required_op_const")?;
            ensure!(
                matches!(pk.get(a), Some(ParamContractKind::Scalar)),
                invalid("required_op_const must be Scalar")
            );
        }
        mb_c.iter().try_for_each(|inv| inv.validate(arity, pk))?;
        bound
            .iter()
            .try_for_each(|&i| chk_arg(i, arity, "bound_request_arg_idx"))
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        let Some((tag, auth, kind, pred, io, op_c, mb_c, bound)) = self.fields() else {
            out.push(0);
            return Ok(());
        };
        out.push(tag);
        push_str(auth, "authority_id", out)?;
        kind.enc(out)?;
        out.push(pred as u8);
        if let Some((io_idx, off)) = io {
            push_u32_e(&[io_idx], "io_arg_idx", out)?;
            push_u64s(&[off], out);
        }
        enc_opt(op_c.as_ref(), out, |&(a, v), o| {
            push_u32_e(&[a], "required_op_const", o)?;
            o.extend_from_slice(&v.to_le_bytes());
            Ok(())
        })?;
        push_list(
            mb_c,
            "required_mailbox_consts",
            out,
            MailboxWordInvariant::enc,
        )?;
        push_u32_list(bound, "bound_req", out)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermitConsumptionSpec {
    pub permit_arg_idx: usize,
    pub required_kind: PermitKind,
    pub required_authority_id: String,
    pub required_authority_import_id: Option<SwImportId>,
    pub bound_request_arg_indices: Vec<usize>,
}
impl PermitConsumptionSpec {
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> R {
        let Self {
            permit_arg_idx: idx,
            required_kind: rk,
            required_authority_id: ra,
            required_authority_import_id: _,
            bound_request_arg_indices: br,
        } = self;
        req_ne(ra, "required_authority_id")?;
        chk_arg(*idx, arity, "permit_arg_idx")?;
        ensure!(
            matches!(pk.get(*idx), Some(ParamContractKind::AffinePermit { kind }) if kind == rk),
            invalid("param must declare matching AffinePermit")
        );
        br.iter().try_for_each(|&i| {
            ensure!(
                i < arity && i != *idx,
                invalid("invalid bound_request_arg_idx")
            );
            Ok(())
        })
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        let Self {
            permit_arg_idx: idx,
            required_kind: rk,
            required_authority_id: ra,
            required_authority_import_id: ri,
            bound_request_arg_indices: br,
        } = self;
        push_u32_e(&[*idx], "permit_arg_idx", out)?;
        rk.enc(out)?;
        push_str(ra, "required_authority_id", out)?;
        enc_opt(ri.as_ref(), out, |id, o| {
            o.extend_from_slice(id.as_bytes());
            Ok(())
        })?;
        push_u32_list(br, "sink_bound_req", out)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamContractKind {
    Scalar,
    ReadableBuffer { byte_len: u64 },
    WritableBuffer { byte_len: u64 },
    ProtectedRegion(ProtectedRegionSpec),
    AffinePermit { kind: PermitKind },
}
impl ParamContractKind {
    fn validate(&self) -> R {
        match self {
            Self::Scalar => Ok(()),
            Self::ReadableBuffer { byte_len } | Self::WritableBuffer { byte_len } => {
                chk_len(*byte_len, "buffer")
            }
            Self::ProtectedRegion(s) => s.validate(),
            Self::AffinePermit { kind } => kind.validate(),
        }
    }
    fn enc(&self, out: &mut Vec<u8>) -> R {
        match self {
            Self::Scalar => out.push(1),
            Self::ReadableBuffer { byte_len } => {
                out.push(2);
                push_u64s(&[*byte_len], out);
            }
            Self::WritableBuffer { byte_len } => {
                out.push(3);
                push_u64s(&[*byte_len], out);
            }
            Self::ProtectedRegion(s) => {
                out.push(4);
                s.enc(out)?;
            }
            Self::AffinePermit { kind } => {
                out.push(5);
                kind.enc(out)?;
            }
        }
        Ok(())
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortableSwContract {
    pub spec_id: Blake3Hex,
    pub contract_name: String,
    pub arity: usize,
    pub param_kinds: Vec<ParamContractKind>,
    pub entry_pre: StoreWorldEntryPre,
    pub produces_permit: PermitProductionSpec,
    pub consumes_permit: Option<PermitConsumptionSpec>,
}
impl PortableSwContract {
    pub fn validate_against_program(
        &self,
        child_prog: &StoreWorldSsaProgram,
    ) -> Result<(), OsTypeError> {
        use ParamContractKind as K;
        let Self {
            spec_id: _,
            contract_name: cn,
            arity,
            param_kinds: pk,
            entry_pre: pre,
            produces_permit: pp,
            consumes_permit: cp,
        } = self;
        req_ne(cn, "contract_name")?;
        ensure!(
            *arity != 0
                && *arity <= 4
                && *arity == child_prog.arity()
                && pk.len() == *arity
                && pre == child_prog.entry_pre(),
            invalid(format!("`{cn}` header/entry_pre mismatch"))
        );
        for (idx, k) in pk.iter().enumerate() {
            k.validate()?;
            if let Some((acc, len)) = match k {
                K::ReadableBuffer { byte_len } => Some((EA::Read, *byte_len)),
                K::WritableBuffer { byte_len } => Some((EA::Write, *byte_len)),
                K::ProtectedRegion(s) => {
                    Some((if s.writable { EA::Write } else { EA::Read }, s.byte_len))
                }
                K::Scalar | K::AffinePermit { kind: _ } => None,
            } {
                ensure!(
                    pre_backs(pre, idx, len, acc),
                    invalid(format!("`{cn}` param {idx} unbacked"))
                );
            }
        }
        pp.validate(*arity, pk)?;
        cp.as_ref().map_or(Ok(()), |c| c.validate(*arity, pk))
    }
    pub fn canonical_blake3(&self) -> Result<[u8; 32], OsTypeError> {
        let Self {
            spec_id,
            contract_name,
            arity,
            param_kinds,
            entry_pre,
            produces_permit,
            consumes_permit,
        } = self;
        let mut buf = Vec::with_capacity(256);
        push_cstr(spec_id.as_bytes(), &mut buf);
        push_str(contract_name, "contract_name", &mut buf)?;
        push_u32_e(&[*arity], "arity", &mut buf)?;
        push_list(param_kinds, "param_kinds", &mut buf, ParamContractKind::enc)?;
        encode_entry_pre_canonical(entry_pre, &mut buf).map_err(OsTypeError::from_ast)?;
        produces_permit.enc(&mut buf)?;
        enc_opt(
            consumes_permit.as_ref(),
            &mut buf,
            PermitConsumptionSpec::enc,
        )?;
        Ok(blake3_domain_raw(SW_PORTABLE_CONTRACT_DOMAIN, &buf))
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OwnedEffectSet {
    pub owned_regions: Vec<ProtectedRegionSpec>,
    pub allows_mmio_volatile: bool,
    pub exported_permits: Vec<PermitKind>,
    pub consumed_permits: Vec<PermitKind>,
    pub required_authorities: Vec<String>,
}
impl OwnedEffectSet {
    pub fn validate(&self) -> Result<(), OsTypeError> {
        let Self {
            owned_regions,
            allows_mmio_volatile: _,
            exported_permits,
            consumed_permits,
            required_authorities,
        } = self;
        owned_regions
            .iter()
            .try_for_each(ProtectedRegionSpec::validate)?;
        exported_permits
            .iter()
            .chain(consumed_permits)
            .try_for_each(PermitKind::validate)?;
        required_authorities
            .iter()
            .try_for_each(|a| req_ne(a, "required_authorities"))
    }
    pub fn canonical_blake3(&self) -> Result<[u8; 32], OsTypeError> {
        self.validate()?;
        let Self {
            owned_regions,
            allows_mmio_volatile,
            exported_permits,
            consumed_permits,
            required_authorities,
        } = self;
        let mut buf = Vec::with_capacity(128);
        buf.push(u8::from(*allows_mmio_volatile));
        enc_unique(
            owned_regions,
            "owned_regions",
            &mut buf,
            ProtectedRegionSpec::enc,
        )?;
        for (xs, lbl) in [
            (exported_permits, "exported_permits"),
            (consumed_permits, "consumed_permits"),
        ] {
            enc_unique(xs, lbl, &mut buf, PermitKind::enc)?;
        }
        enc_unique(
            required_authorities,
            "required_authorities",
            &mut buf,
            |a, o| push_str(a, "required_authority", o),
        )?;
        Ok(blake3_domain_raw(SW_OWNED_EFFECTS_DOMAIN, &buf))
    }
}
