#![forbid(unsafe_code)]
//! Minimal portable OS import identity (`SwImportId`, `noble-sw-import/v2`) and contract/effect
//! descriptor hashing for the Option B PCC TCB.

use alloc::{collections::BTreeSet, format, string::String, vec::Vec};
use core::fmt;
use crate::ast::{Blake3Hex, StoreWorldEntryPre, StoreWorldSsaProgram};
use crate::merkle::{
    blake3_domain_raw, compute_portable_store_world_prog_blake3, encode_entry_pre_canonical,
    encode_hex_bytes,
};

pub const SW_IMPORT_ID_DOMAIN: &str = "noble-sw-import/v2";
pub const SW_PORTABLE_CONTRACT_DOMAIN: &str = "noble-sw-portable-contract/v2";
pub const SW_OWNED_EFFECTS_DOMAIN: &str = "noble-sw-owned-effects/v2";
pub const E_OS_INVALID_ROLE_RULE: &str = "E_OS_INVALID_ROLE_RULE";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsTypeError { InvalidRoleRule(String) }

impl OsTypeError {
    pub const fn code(&self) -> &'static str { match self { Self::InvalidRoleRule(_) => E_OS_INVALID_ROLE_RULE } }
    pub fn message(&self) -> &str { match self { Self::InvalidRoleRule(m) => m } }
}
impl fmt::Display for OsTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code(), self.message()) }
}
impl core::error::Error for OsTypeError {}

fn invalid(msg: impl Into<String>) -> OsTypeError { OsTypeError::InvalidRoleRule(msg.into()) }
fn require_non_empty(s: &str, what: &str) -> Result<(), OsTypeError> {
    if s.trim().is_empty() { Err(invalid(format!("{what} must be non-empty"))) } else { Ok(()) }
}
fn check_arg_idx(idx: usize, arity: usize, what: &str) -> Result<(), OsTypeError> {
    if idx >= arity { Err(invalid(format!("{what} {idx} >= arity {arity}"))) } else { Ok(()) }
}
fn check_byte_len(len: u64, what: &str) -> Result<(), OsTypeError> {
    if len == 0 || len >= (1u64 << 62) { Err(invalid(format!("{what} byte_len {len} must be in 1..2^62"))) } else { Ok(()) }
}
fn push_len_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    let narrow = u32::try_from(val).map_err(|_| invalid(format!("canonical encoding length {label}={val} exceeds u32")))?;
    out.extend_from_slice(&narrow.to_le_bytes()); Ok(())
}
fn push_str_canonical(s: &str, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    push_len_u32(s.len(), label, out)?; out.extend_from_slice(s.as_bytes()); out.push(0); Ok(())
}
fn encode_entry_pre_os(pre: &StoreWorldEntryPre, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    encode_entry_pre_canonical(pre, out).map_err(|e| invalid(format!("canonical entry_pre encoding failed: {e}")))
}

#[derive(Clone, Copy)]
enum ExtentAccess { Read, Write }
fn entry_pre_backs(pre: &StoreWorldEntryPre, arg_idx: usize, byte_len: u64, access: ExtentAccess) -> bool {
    let writable = pre.writable_const.iter().any(|&(a, n)| a == arg_idx && n >= byte_len);
    match access {
        ExtentAccess::Write => writable,
        ExtentAccess::Read => writable || pre.readable_const.iter().any(|&(a, n)| a == arg_idx && n >= byte_len),
    }
}

/// Single-domain versioned portable OS import identity (`noble-sw-import/v2`).
/// Private inner `[u8; 32]`, NO `Deserialize`, NO public constructor from raw bytes or hex.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportId([u8; 32]);

impl SwImportId {
    pub fn derive(child_prog: &StoreWorldSsaProgram, contract: &PortableSwContract, owned_effects: &OwnedEffectSet) -> Result<Self, OsTypeError> {
        contract.validate_against_program(child_prog)?;
        owned_effects.validate()?;
        let prog_b3 = compute_portable_store_world_prog_blake3(child_prog)
            .map_err(|e| invalid(format!("failed computing portable StoreWorld program hash: {e}")))?;
        let (contract_b3, effects_b3) = (contract.canonical_blake3()?, owned_effects.canonical_blake3()?);
        let mut payload = Vec::with_capacity(99);
        for d in [&prog_b3, &contract_b3, &effects_b3] { payload.extend_from_slice(d); payload.push(0); }
        Ok(Self(blake3_domain_raw(SW_IMPORT_ID_DOMAIN, &payload)))
    }
    pub fn as_bytes(&self) -> &[u8; 32] { &self.0 }
    pub fn to_hex(&self) -> String { encode_hex_bytes(&self.0) }
    pub fn to_blake3_hex(&self) -> Blake3Hex { Blake3Hex::from_digest_bytes(&self.0) }
}
impl fmt::Display for SwImportId { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.to_hex()) } }

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PermitKind { DrawPermit, SealedRecord, CreditToken, CapabilityGrant, Custom(String) }

impl PermitKind {
    fn validate(&self) -> Result<(), OsTypeError> {
        match self { Self::Custom(name) => require_non_empty(name, "Custom PermitKind name"), _ => Ok(()) }
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::DrawPermit => out.push(1), Self::SealedRecord => out.push(2),
            Self::CreditToken => out.push(3), Self::CapabilityGrant => out.push(4),
            Self::Custom(name) => { self.validate()?; out.push(5); push_str_canonical(name, "permit_kind.custom", out)?; }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuccessPredicate { ReturnEqZero, ReturnNonZero, ReturnSignedNonNegative, ReturnSignedPositive }
impl SuccessPredicate {
    const fn canonical_tag(self) -> u8 {
        match self { Self::ReturnEqZero => 1, Self::ReturnNonZero => 2, Self::ReturnSignedNonNegative => 3, Self::ReturnSignedPositive => 4 }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProtectedRegionSpec { pub region_id: String, pub authority_id: String, pub byte_len: u64, pub writable: bool }

impl ProtectedRegionSpec {
    fn validate(&self) -> Result<(), OsTypeError> {
        require_non_empty(&self.region_id, "ProtectedRegionSpec.region_id")?;
        require_non_empty(&self.authority_id, "ProtectedRegionSpec.authority_id")?;
        check_byte_len(self.byte_len, &format!("ProtectedRegionSpec `{}`", self.region_id))
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self { region_id, authority_id, byte_len, writable } = self;
        push_str_canonical(region_id, "region_id", out)?;
        push_str_canonical(authority_id, "authority_id", out)?;
        out.extend_from_slice(&byte_len.to_le_bytes()); out.push(u8::from(*writable)); Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MailboxWordInvariant { pub arg_idx: usize, pub byte_offset: u64, pub min_val: u64, pub max_val: u64 }

impl MailboxWordInvariant {
    pub const fn exact(arg_idx: usize, byte_offset: u64, expected_val: u64) -> Self {
        Self { arg_idx, byte_offset, min_val: expected_val, max_val: expected_val }
    }
    pub const fn in_range(arg_idx: usize, byte_offset: u64, min_val: u64, max_val: u64) -> Self {
        Self { arg_idx, byte_offset, min_val, max_val }
    }
    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self { arg_idx, byte_offset, min_val, max_val } = *self;
        check_arg_idx(arg_idx, arity, "MailboxWordInvariant arg_idx")?;
        if min_val > max_val { return Err(invalid(format!("MailboxWordInvariant min_val {min_val} > max_val {max_val}"))); }
        let end = u128::from(byte_offset).saturating_add(8u128);
        match param_kinds.get(arg_idx) {
            Some(ParamContractKind::ReadableBuffer { byte_len } | ParamContractKind::WritableBuffer { byte_len }) if end <= u128::from(*byte_len) => Ok(()),
            Some(_) | None => Err(invalid(format!("MailboxWordInvariant arg_idx {arg_idx} must be a Readable/WritableBuffer covering [{byte_offset}..{end})"))),
        }
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self { arg_idx, byte_offset, min_val, max_val } = *self;
        push_len_u32(arg_idx, "mailbox_const.arg_idx", out)?;
        for v in [byte_offset, min_val, max_val] { out.extend_from_slice(&v.to_le_bytes()); }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PermitProductionSpec {
    None,
    ReturnValue {
        authority_id: String, permit_kind: PermitKind, success_pred: SuccessPredicate,
        required_op_const: Option<(usize, i64)>, required_mailbox_consts: Vec<MailboxWordInvariant>, bound_request_arg_indices: Vec<usize>,
    },
    ReturnAndMailboxWord {
        authority_id: String, permit_kind: PermitKind, success_pred: SuccessPredicate,
        io_arg_idx: usize, byte_offset: u64,
        required_op_const: Option<(usize, i64)>, required_mailbox_consts: Vec<MailboxWordInvariant>, bound_request_arg_indices: Vec<usize>,
    },
}

impl PermitProductionSpec {
    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let (auth, kind, op_c, mb_c, bound, io) = match self {
            Self::None => return Ok(()),
            Self::ReturnValue { authority_id, permit_kind, success_pred: _, required_op_const, required_mailbox_consts, bound_request_arg_indices } =>
                (authority_id, permit_kind, required_op_const, required_mailbox_consts, bound_request_arg_indices, None),
            Self::ReturnAndMailboxWord { authority_id, permit_kind, success_pred: _, io_arg_idx, byte_offset, required_op_const, required_mailbox_consts, bound_request_arg_indices } =>
                (authority_id, permit_kind, required_op_const, required_mailbox_consts, bound_request_arg_indices, Some((*io_arg_idx, *byte_offset))),
        };
        if let Some((io_arg_idx, byte_offset)) = io {
            check_arg_idx(io_arg_idx, arity, "mailbox io_arg_idx")?;
            let end = u128::from(byte_offset).saturating_add(8u128);
            match param_kinds.get(io_arg_idx) {
                Some(ParamContractKind::WritableBuffer { byte_len }) if end <= u128::from(*byte_len) => {}
                Some(_) | None => return Err(invalid(format!("mailbox io_arg_idx {io_arg_idx} must be a WritableBuffer covering [{byte_offset}..{end})"))),
            }
        }
        require_non_empty(auth, "PermitProductionSpec authority_id")?;
        kind.validate()?;
        if let Some((op_arg_idx, _)) = op_c {
            check_arg_idx(*op_arg_idx, arity, "PermitProductionSpec required_op_const arg_idx")?;
            if !matches!(param_kinds.get(*op_arg_idx), Some(ParamContractKind::Scalar)) {
                return Err(invalid(format!("PermitProductionSpec required_op_const arg_idx {op_arg_idx} must be Scalar")));
            }
        }
        for inv in mb_c { inv.validate(arity, param_kinds)?; }
        for &idx in bound { check_arg_idx(idx, arity, "bound_request_arg_idx")?; }
        Ok(())
    }

    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let (tag, auth, kind, pred, io, op_c, mb_c, bound) = match self {
            Self::None => { out.push(0); return Ok(()); }
            Self::ReturnValue { authority_id, permit_kind, success_pred, required_op_const, required_mailbox_consts, bound_request_arg_indices } =>
                (1u8, authority_id, permit_kind, *success_pred, None, required_op_const, required_mailbox_consts, bound_request_arg_indices),
            Self::ReturnAndMailboxWord { authority_id, permit_kind, success_pred, io_arg_idx, byte_offset, required_op_const, required_mailbox_consts, bound_request_arg_indices } =>
                (2u8, authority_id, permit_kind, *success_pred, Some((*io_arg_idx, *byte_offset)), required_op_const, required_mailbox_consts, bound_request_arg_indices),
        };
        out.push(tag);
        push_str_canonical(auth, "authority_id", out)?;
        kind.encode_canonical(out)?;
        out.push(pred.canonical_tag());
        if let Some((io_idx, off)) = io { push_len_u32(io_idx, "io_arg_idx", out)?; out.extend_from_slice(&off.to_le_bytes()); }
        match op_c {
            None => out.push(0),
            Some((a, v)) => { out.push(1); push_len_u32(*a, "required_op_const.arg_idx", out)?; out.extend_from_slice(&v.to_le_bytes()); }
        }
        push_len_u32(mb_c.len(), "required_mailbox_consts", out)?;
        for inv in mb_c { inv.encode_canonical(out)?; }
        push_len_u32(bound.len(), "bound_req", out)?;
        for &idx in bound { push_len_u32(idx, "bound_req.idx", out)?; }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermitConsumptionSpec {
    pub permit_arg_idx: usize, pub required_kind: PermitKind, pub required_authority_id: String,
    pub required_authority_import_id: Option<SwImportId>, pub bound_request_arg_indices: Vec<usize>,
}

impl PermitConsumptionSpec {
    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self { permit_arg_idx, required_kind, required_authority_id, required_authority_import_id: _, bound_request_arg_indices } = self;
        require_non_empty(required_authority_id, "PermitConsumptionSpec.required_authority_id")?;
        check_arg_idx(*permit_arg_idx, arity, "PermitConsumptionSpec.permit_arg_idx")?;
        match param_kinds.get(*permit_arg_idx) {
            Some(ParamContractKind::AffinePermit { kind }) if kind == required_kind => {}
            Some(_) | None => return Err(invalid(format!("param_kinds[{permit_arg_idx}] must declare AffinePermit({required_kind:?})"))),
        }
        for &idx in bound_request_arg_indices {
            if idx >= arity || idx == *permit_arg_idx {
                return Err(invalid(format!("PermitConsumptionSpec bound_request_arg_idx {idx} invalid for arity {arity}")));
            }
        }
        Ok(())
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self { permit_arg_idx, required_kind, required_authority_id, required_authority_import_id, bound_request_arg_indices } = self;
        push_len_u32(*permit_arg_idx, "permit_arg_idx", out)?;
        required_kind.encode_canonical(out)?;
        push_str_canonical(required_authority_id, "required_authority_id", out)?;
        match required_authority_import_id { None => out.push(0), Some(id) => { out.push(1); out.extend_from_slice(id.as_bytes()); } }
        push_len_u32(bound_request_arg_indices.len(), "sink_bound_req", out)?;
        for &idx in bound_request_arg_indices { push_len_u32(idx, "sink_bound_req.idx", out)?; }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamContractKind {
    Scalar, ReadableBuffer { byte_len: u64 }, WritableBuffer { byte_len: u64 },
    ProtectedRegion(ProtectedRegionSpec), AffinePermit { kind: PermitKind },
}

impl ParamContractKind {
    fn validate(&self) -> Result<(), OsTypeError> {
        match self {
            Self::Scalar => Ok(()),
            Self::ReadableBuffer { byte_len } | Self::WritableBuffer { byte_len } => check_byte_len(*byte_len, "ParamContractKind buffer"),
            Self::ProtectedRegion(spec) => spec.validate(),
            Self::AffinePermit { kind } => kind.validate(),
        }
    }
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::Scalar => out.push(1),
            Self::ReadableBuffer { byte_len } => { out.push(2); out.extend_from_slice(&byte_len.to_le_bytes()); }
            Self::WritableBuffer { byte_len } => { out.push(3); out.extend_from_slice(&byte_len.to_le_bytes()); }
            Self::ProtectedRegion(spec) => { out.push(4); spec.encode_canonical(out)?; }
            Self::AffinePermit { kind } => { out.push(5); kind.encode_canonical(out)?; }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortableSwContract {
    pub spec_id: Blake3Hex, pub contract_name: String, pub arity: usize, pub param_kinds: Vec<ParamContractKind>,
    pub entry_pre: StoreWorldEntryPre, pub produces_permit: PermitProductionSpec, pub consumes_permit: Option<PermitConsumptionSpec>,
}

impl PortableSwContract {
    pub fn validate_against_program(&self, child_prog: &StoreWorldSsaProgram) -> Result<(), OsTypeError> {
        let Self { spec_id: _, contract_name, arity, param_kinds, entry_pre, produces_permit, consumes_permit } = self;
        require_non_empty(contract_name, "PortableSwContract.contract_name")?;
        if *arity == 0 || *arity > 4 || *arity != child_prog.arity() {
            return Err(invalid(format!("PortableSwContract `{contract_name}` arity {arity} != program arity {}", child_prog.arity())));
        }
        if param_kinds.len() != *arity {
            return Err(invalid(format!("PortableSwContract `{contract_name}` param_kinds len {} != arity {arity}", param_kinds.len())));
        }
        if entry_pre != child_prog.entry_pre() {
            return Err(invalid(format!("PortableSwContract `{contract_name}` entry_pre disagrees with parsed child program")));
        }
        for (idx, pk) in param_kinds.iter().enumerate() {
            pk.validate()?;
            let req = match pk {
                ParamContractKind::ReadableBuffer { byte_len } => Some((ExtentAccess::Read, *byte_len, "ReadableBuffer")),
                ParamContractKind::WritableBuffer { byte_len } => Some((ExtentAccess::Write, *byte_len, "WritableBuffer")),
                ParamContractKind::ProtectedRegion(s) => Some((if s.writable { ExtentAccess::Write } else { ExtentAccess::Read }, s.byte_len, "ProtectedRegion")),
                ParamContractKind::Scalar | ParamContractKind::AffinePermit { kind: _ } => None,
            };
            if let Some((acc, len, label)) = req {
                if !entry_pre_backs(entry_pre, idx, len, acc) {
                    return Err(invalid(format!("PortableSwContract `{contract_name}` param {idx} {label}({len}) not backed by entry_pre")));
                }
            }
        }
        produces_permit.validate(*arity, param_kinds)?;
        if let Some(cons) = consumes_permit { cons.validate(*arity, param_kinds)?; }
        Ok(())
    }

    pub fn canonical_blake3(&self) -> Result<[u8; 32], OsTypeError> {
        let Self { spec_id, contract_name, arity, param_kinds, entry_pre, produces_permit, consumes_permit } = self;
        let mut buf = Vec::with_capacity(256);
        buf.extend_from_slice(spec_id.as_bytes()); buf.push(0);
        push_str_canonical(contract_name, "contract_name", &mut buf)?;
        push_len_u32(*arity, "arity", &mut buf)?;
        push_len_u32(param_kinds.len(), "param_kinds", &mut buf)?;
        for pk in param_kinds { pk.encode_canonical(&mut buf)?; }
        encode_entry_pre_os(entry_pre, &mut buf)?;
        produces_permit.encode_canonical(&mut buf)?;
        match consumes_permit { None => buf.push(0), Some(c) => { buf.push(1); c.encode_canonical(&mut buf)?; } }
        Ok(blake3_domain_raw(SW_PORTABLE_CONTRACT_DOMAIN, &buf))
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OwnedEffectSet {
    pub owned_regions: Vec<ProtectedRegionSpec>, pub allows_mmio_volatile: bool,
    pub exported_permits: Vec<PermitKind>, pub consumed_permits: Vec<PermitKind>, pub required_authorities: Vec<String>,
}

impl OwnedEffectSet {
    pub fn validate(&self) -> Result<(), OsTypeError> {
        let Self { owned_regions, allows_mmio_volatile: _, exported_permits, consumed_permits, required_authorities } = self;
        for r in owned_regions { r.validate()?; }
        for p in exported_permits.iter().chain(consumed_permits.iter()) { p.validate()?; }
        for a in required_authorities { require_non_empty(a, "OwnedEffectSet.required_authorities")?; }
        Ok(())
    }

    pub fn canonical_blake3(&self) -> Result<[u8; 32], OsTypeError> {
        self.validate()?;
        let Self { owned_regions, allows_mmio_volatile, exported_permits, consumed_permits, required_authorities } = self;
        let (regs, exp, cons, auths): (BTreeSet<_>, BTreeSet<_>, BTreeSet<_>, BTreeSet<&str>) = (
            owned_regions.iter().collect(), exported_permits.iter().collect(),
            consumed_permits.iter().collect(), required_authorities.iter().map(String::as_str).collect(),
        );
        let mut buf = Vec::with_capacity(128);
        buf.push(u8::from(*allows_mmio_volatile));
        push_len_u32(regs.len(), "owned_regions", &mut buf)?; for r in regs { r.encode_canonical(&mut buf)?; }
        push_len_u32(exp.len(), "exported_permits", &mut buf)?; for p in exp { p.encode_canonical(&mut buf)?; }
        push_len_u32(cons.len(), "consumed_permits", &mut buf)?; for p in cons { p.encode_canonical(&mut buf)?; }
        push_len_u32(auths.len(), "required_authorities", &mut buf)?; for a in auths { push_str_canonical(a, "required_authority", &mut buf)?; }
        Ok(blake3_domain_raw(SW_OWNED_EFFECTS_DOMAIN, &buf))
    }
}
