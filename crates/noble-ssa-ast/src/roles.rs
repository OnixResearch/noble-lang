#![forbid(unsafe_code)]
use crate::{
    ast::{ensure, Blake3Hex, StoreWorldEntryPre, StoreWorldSsaProgram},
    merkle::{
        blake3_domain_raw, checked_u32, compute_portable_store_world_prog_blake3,
        encode_entry_pre_canonical, encode_hex_bytes, push_cstr, push_list_with, push_u64s,
    },
};
use alloc::{collections::BTreeSet, format, string::String, vec::Vec};
use core::fmt;
pub const SW_IMPORT_ID_DOMAIN: &str = "noble-sw-import/v2";
pub const SW_PORTABLE_CONTRACT_DOMAIN: &str = "noble-sw-portable-contract/v2";
pub const SW_OWNED_EFFECTS_DOMAIN: &str = "noble-sw-owned-effects/v2";
pub const E_OS_INVALID_ROLE_RULE: &str = "E_OS_INVALID_ROLE_RULE";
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
impl fmt::Display for OsTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code(), self.message())
    }
}
impl core::error::Error for OsTypeError {}
fn invalid(msg: impl Into<String>) -> OsTypeError {
    OsTypeError::InvalidRoleRule(msg.into())
}
fn req_non_empty(s: &str, what: &str) -> Result<(), OsTypeError> {
    ensure!(!s.trim().is_empty(), invalid(format!("{what} empty")));
    Ok(())
}
fn check_arg_idx(idx: usize, arity: usize, what: &str) -> Result<(), OsTypeError> {
    ensure!(idx < arity, invalid(format!("{what} {idx} >= {arity}")));
    Ok(())
}
fn check_byte_len(len: u64, what: &str) -> Result<(), OsTypeError> {
    ensure!(
        len != 0 && len < (1u64 << 62),
        invalid(format!("{what} len {len} OOB"))
    );
    Ok(())
}
fn push_len_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    out.extend_from_slice(
        &checked_u32(val, label)
            .map_err(|e| invalid(e.message))?
            .to_le_bytes(),
    );
    Ok(())
}
fn push_str_canonical(s: &str, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    push_len_u32(s.len(), label, out)?;
    push_cstr(s.as_bytes(), out);
    Ok(())
}
fn enc_list<T>(
    items: &[T],
    label: &str,
    out: &mut Vec<u8>,
    f: impl Fn(&T, &mut Vec<u8>) -> Result<(), OsTypeError>,
) -> Result<(), OsTypeError> {
    push_list_with(items, label, out, |e| invalid(e.message), f)
}
fn enc_opt<T>(
    opt: Option<&T>,
    out: &mut Vec<u8>,
    f: impl FnOnce(&T, &mut Vec<u8>) -> Result<(), OsTypeError>,
) -> Result<(), OsTypeError> {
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
    label: &str,
    out: &mut Vec<u8>,
    f: impl Fn(&T, &mut Vec<u8>) -> Result<(), OsTypeError>,
) -> Result<(), OsTypeError> {
    let uniq: Vec<_> = items.iter().collect::<BTreeSet<_>>().into_iter().collect();
    enc_list(&uniq, label, out, |x, o| f(x, o))
}
#[derive(Clone, Copy)]
enum ExtentAccess {
    Read,
    Write,
}
fn entry_pre_backs(
    pre: &StoreWorldEntryPre,
    arg_idx: usize,
    byte_len: u64,
    access: ExtentAccess,
) -> bool {
    let w = pre
        .writable_const
        .iter()
        .any(|&(a, n)| a == arg_idx && n >= byte_len);
    match access {
        ExtentAccess::Write => w,
        ExtentAccess::Read => {
            w || pre
                .readable_const
                .iter()
                .any(|&(a, n)| a == arg_idx && n >= byte_len)
        }
    }
}
fn check_buf_word(
    pk: &[ParamContractKind],
    idx: usize,
    off: u64,
    access: ExtentAccess,
    what: &str,
) -> Result<(), OsTypeError> {
    ensure!(
        match (access, pk.get(idx)) {
            (
                ExtentAccess::Read,
                Some(
                    ParamContractKind::ReadableBuffer { byte_len }
                    | ParamContractKind::WritableBuffer { byte_len },
                ),
            )
            | (ExtentAccess::Write, Some(ParamContractKind::WritableBuffer { byte_len })) =>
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
            compute_portable_store_world_prog_blake3(child_prog)
                .map_err(|e| invalid(format!("portable hash: {e}")))?,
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
impl fmt::Display for SwImportId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PermitKind {
    DrawPermit,
    SealedRecord,
    CreditToken,
    CapabilityGrant,
    Custom(String),
}
impl PermitKind {
    fn validate(&self) -> Result<(), OsTypeError> {
        if let Self::Custom(n) = self {
            req_non_empty(n, "Custom PermitKind")?;
        }
        Ok(())
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::DrawPermit => out.push(1),
            Self::SealedRecord => out.push(2),
            Self::CreditToken => out.push(3),
            Self::CapabilityGrant => out.push(4),
            Self::Custom(n) => {
                self.validate()?;
                out.push(5);
                push_str_canonical(n, "permit_kind", out)?;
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
    fn validate(&self) -> Result<(), OsTypeError> {
        req_non_empty(&self.region_id, "region_id")?;
        req_non_empty(&self.authority_id, "authority_id")?;
        check_byte_len(self.byte_len, &self.region_id)
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self {
            region_id,
            authority_id,
            byte_len,
            writable,
        } = self;
        push_str_canonical(region_id, "region_id", out)?;
        push_str_canonical(authority_id, "authority_id", out)?;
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
        Self {
            arg_idx,
            byte_offset,
            min_val: expected_val,
            max_val: expected_val,
        }
    }
    pub const fn in_range(arg_idx: usize, byte_offset: u64, min_val: u64, max_val: u64) -> Self {
        Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        }
    }
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        check_arg_idx(arg_idx, arity, "MailboxWordInvariant arg_idx")?;
        ensure!(min_val <= max_val, invalid("min_val > max_val"));
        check_buf_word(
            pk,
            arg_idx,
            byte_offset,
            ExtentAccess::Read,
            "MailboxWordInvariant OOB",
        )
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        push_len_u32(arg_idx, "mailbox_const.arg_idx", out)?;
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
                authority_id,
                permit_kind,
                success_pred,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => Some((
                1,
                authority_id,
                permit_kind,
                *success_pred,
                None,
                *required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            )),
            Self::ReturnAndMailboxWord {
                authority_id,
                permit_kind,
                success_pred,
                io_arg_idx,
                byte_offset,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => Some((
                2,
                authority_id,
                permit_kind,
                *success_pred,
                Some((*io_arg_idx, *byte_offset)),
                *required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            )),
        }
    }
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Some((_, auth, kind, _, io, op_c, mb_c, bound)) = self.fields() else {
            return Ok(());
        };
        if let Some((io_idx, off)) = io {
            check_arg_idx(io_idx, arity, "io_arg_idx")?;
            check_buf_word(
                pk,
                io_idx,
                off,
                ExtentAccess::Write,
                "mailbox io_arg_idx OOB",
            )?;
        }
        req_non_empty(auth, "authority_id")?;
        kind.validate()?;
        if let Some((a, _)) = op_c {
            check_arg_idx(a, arity, "required_op_const")?;
            ensure!(
                matches!(pk.get(a), Some(ParamContractKind::Scalar)),
                invalid("required_op_const must be Scalar")
            );
        }
        mb_c.iter().try_for_each(|inv| inv.validate(arity, pk))?;
        bound
            .iter()
            .try_for_each(|&idx| check_arg_idx(idx, arity, "bound_request_arg_idx"))
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Some((tag, auth, kind, pred, io, op_c, mb_c, bound)) = self.fields() else {
            out.push(0);
            return Ok(());
        };
        out.push(tag);
        push_str_canonical(auth, "authority_id", out)?;
        kind.encode_canonical(out)?;
        out.push(pred as u8);
        if let Some((io_idx, off)) = io {
            push_len_u32(io_idx, "io_arg_idx", out)?;
            push_u64s(&[off], out);
        }
        enc_opt(op_c.as_ref(), out, |&(a, v), o| {
            push_len_u32(a, "required_op_const", o)?;
            o.extend_from_slice(&v.to_le_bytes());
            Ok(())
        })?;
        enc_list(
            mb_c,
            "required_mailbox_consts",
            out,
            MailboxWordInvariant::encode_canonical,
        )?;
        enc_list(bound, "bound_req", out, |&i, o| {
            push_len_u32(i, "bound_req", o)
        })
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
    fn validate(&self, arity: usize, pk: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self {
            permit_arg_idx,
            required_kind,
            required_authority_id,
            required_authority_import_id: _,
            bound_request_arg_indices,
        } = self;
        req_non_empty(required_authority_id, "required_authority_id")?;
        check_arg_idx(*permit_arg_idx, arity, "permit_arg_idx")?;
        ensure!(
            matches!(pk.get(*permit_arg_idx), Some(ParamContractKind::AffinePermit { kind }) if kind == required_kind),
            invalid("param must declare matching AffinePermit")
        );
        bound_request_arg_indices.iter().try_for_each(|&idx| {
            ensure!(
                idx < arity && idx != *permit_arg_idx,
                invalid("invalid bound_request_arg_idx")
            );
            Ok(())
        })
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self {
            permit_arg_idx,
            required_kind,
            required_authority_id,
            required_authority_import_id,
            bound_request_arg_indices,
        } = self;
        push_len_u32(*permit_arg_idx, "permit_arg_idx", out)?;
        required_kind.encode_canonical(out)?;
        push_str_canonical(required_authority_id, "required_authority_id", out)?;
        enc_opt(required_authority_import_id.as_ref(), out, |id, o| {
            o.extend_from_slice(id.as_bytes());
            Ok(())
        })?;
        enc_list(bound_request_arg_indices, "sink_bound_req", out, |&i, o| {
            push_len_u32(i, "sink_bound_req", o)
        })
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
    fn validate(&self) -> Result<(), OsTypeError> {
        match self {
            Self::Scalar => Ok(()),
            Self::ReadableBuffer { byte_len } | Self::WritableBuffer { byte_len } => {
                check_byte_len(*byte_len, "buffer")
            }
            Self::ProtectedRegion(s) => s.validate(),
            Self::AffinePermit { kind } => kind.validate(),
        }
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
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
                s.encode_canonical(out)?;
            }
            Self::AffinePermit { kind } => {
                out.push(5);
                kind.encode_canonical(out)?;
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
        let Self {
            spec_id: _,
            contract_name,
            arity,
            param_kinds,
            entry_pre,
            produces_permit,
            consumes_permit,
        } = self;
        req_non_empty(contract_name, "contract_name")?;
        ensure!(
            *arity != 0
                && *arity <= 4
                && *arity == child_prog.arity()
                && param_kinds.len() == *arity
                && entry_pre == child_prog.entry_pre(),
            invalid(format!("`{contract_name}` header/entry_pre mismatch"))
        );
        for (idx, pk) in param_kinds.iter().enumerate() {
            pk.validate()?;
            if let Some((acc, len)) = match pk {
                ParamContractKind::ReadableBuffer { byte_len } => {
                    Some((ExtentAccess::Read, *byte_len))
                }
                ParamContractKind::WritableBuffer { byte_len } => {
                    Some((ExtentAccess::Write, *byte_len))
                }
                ParamContractKind::ProtectedRegion(s) => Some((
                    if s.writable {
                        ExtentAccess::Write
                    } else {
                        ExtentAccess::Read
                    },
                    s.byte_len,
                )),
                ParamContractKind::Scalar | ParamContractKind::AffinePermit { kind: _ } => None,
            } {
                ensure!(
                    entry_pre_backs(entry_pre, idx, len, acc),
                    invalid(format!("`{contract_name}` param {idx} unbacked"))
                );
            }
        }
        produces_permit.validate(*arity, param_kinds)?;
        consumes_permit
            .as_ref()
            .map_or(Ok(()), |c| c.validate(*arity, param_kinds))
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
        push_str_canonical(contract_name, "contract_name", &mut buf)?;
        push_len_u32(*arity, "arity", &mut buf)?;
        enc_list(
            param_kinds,
            "param_kinds",
            &mut buf,
            ParamContractKind::encode_canonical,
        )?;
        encode_entry_pre_canonical(entry_pre, &mut buf)
            .map_err(|e| invalid(format!("entry_pre: {e}")))?;
        produces_permit.encode_canonical(&mut buf)?;
        enc_opt(
            consumes_permit.as_ref(),
            &mut buf,
            PermitConsumptionSpec::encode_canonical,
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
            .try_for_each(|a| req_non_empty(a, "required_authorities"))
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
            ProtectedRegionSpec::encode_canonical,
        )?;
        enc_unique(
            exported_permits,
            "exported_permits",
            &mut buf,
            PermitKind::encode_canonical,
        )?;
        enc_unique(
            consumed_permits,
            "consumed_permits",
            &mut buf,
            PermitKind::encode_canonical,
        )?;
        enc_unique(
            required_authorities,
            "required_authorities",
            &mut buf,
            |a, o| push_str_canonical(a, "required_authority", o),
        )?;
        Ok(blake3_domain_raw(SW_OWNED_EFFECTS_DOMAIN, &buf))
    }
}
