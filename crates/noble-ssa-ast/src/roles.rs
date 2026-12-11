#![forbid(unsafe_code)]
//! Minimal portable OS import identity (`SwImportId`, `noble-sw-import/v2`) and contract/effect
//! descriptor hashing for the Option B PCC TCB.
//!
//! Bit-for-bit identical canonical BLAKE3 derivation to `noble_ssa::os_roles::SwImportId`:
//! - `SwImportId` has a private `[u8; 32]` inner value, ZERO `Deserialize`, and ZERO public
//!   constructor from raw bytes or hex strings.
//! - Obtainable ONLY via [`SwImportId::derive`] from an actual parsed [`StoreWorldSsaProgram`] +
//!   [`PortableSwContract`] + [`OwnedEffectSet`].
//! - Zero `serde` / `serde_json` / codegen dependencies (single external dependency: `blake3`).

use alloc::{collections::BTreeSet, format, string::{String, ToString}, vec::Vec};
use core::fmt;

use crate::ast::{Blake3Hex, StoreWorldEntryPre, StoreWorldSsaProgram, WritableTableExtent};
use crate::merkle::{
    blake3_domain_raw, compute_portable_store_world_prog_blake3, encode_hex_bytes,
};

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
        match self {
            Self::InvalidRoleRule(_) => E_OS_INVALID_ROLE_RULE,
        }
    }

    pub fn message(&self) -> &str {
        match self {
            Self::InvalidRoleRule(m) => m,
        }
    }
}

impl fmt::Display for OsTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code(), self.message())
    }
}

impl core::error::Error for OsTypeError {}

fn push_len_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    let narrow = u32::try_from(val).map_err(|_| {
        OsTypeError::InvalidRoleRule(format!("canonical encoding length {label}={val} exceeds u32"))
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn push_str_canonical(s: &str, label: &str, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    push_len_u32(s.len(), label, out)?;
    out.extend_from_slice(s.as_bytes());
    out.push(0);
    Ok(())
}

fn encode_entry_pre_os(pre: &StoreWorldEntryPre, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    out.push(u8::from(*has_world_token));
    push_len_u32(readable_const.len(), "readable_const", out)?;
    for &(arg, len) in readable_const {
        push_len_u32(arg, "readable_const.arg", out)?;
        out.extend_from_slice(&len.to_le_bytes());
    }
    push_len_u32(writable_const.len(), "writable_const", out)?;
    for &(arg, len) in writable_const {
        push_len_u32(arg, "writable_const.arg", out)?;
        out.extend_from_slice(&len.to_le_bytes());
    }
    push_len_u32(readable_slices.len(), "readable_slices", out)?;
    for &(ptr_arg, len_arg, max_len) in readable_slices {
        push_len_u32(ptr_arg, "readable_slices.ptr", out)?;
        push_len_u32(len_arg, "readable_slices.len", out)?;
        out.extend_from_slice(&max_len.to_le_bytes());
    }
    push_len_u32(writable_tables.len(), "writable_tables", out)?;
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        push_len_u32(*ptr_arg, "writable_tables.ptr_arg", out)?;
        push_len_u32(*cap_arg, "writable_tables.cap_arg", out)?;
        out.extend_from_slice(&elem_stride.to_le_bytes());
        out.extend_from_slice(&max_cap.to_le_bytes());
    }
    push_len_u32(arg_bounds.len(), "arg_bounds", out)?;
    for &(arg, lo, hi) in arg_bounds {
        push_len_u32(arg, "arg_bounds.arg", out)?;
        out.extend_from_slice(&lo.to_le_bytes());
        out.extend_from_slice(&hi.to_le_bytes());
    }
    Ok(())
}

fn entry_pre_has_writable(pre: &StoreWorldEntryPre, arg_idx: usize, byte_len: u64) -> bool {
    pre.writable_const
        .iter()
        .any(|&(a, n)| a == arg_idx && n >= byte_len)
}

fn entry_pre_has_readable(pre: &StoreWorldEntryPre, arg_idx: usize, byte_len: u64) -> bool {
    entry_pre_has_writable(pre, arg_idx, byte_len)
        || pre
            .readable_const
            .iter()
            .any(|&(a, n)| a == arg_idx && n >= byte_len)
}

/// Single-domain versioned portable OS import identity (`noble-sw-import/v2`).
///
/// Private inner `[u8; 32]`, NO `Deserialize`, and NO public constructor from raw bytes or hex.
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
        let canonical_child_prog_blake3 =
            compute_portable_store_world_prog_blake3(child_prog).map_err(|e| {
                OsTypeError::InvalidRoleRule(format!(
                    "failed computing portable StoreWorld program hash: {e}"
                ))
            })?;
        let portable_contract_blake3 = contract.canonical_blake3()?;
        let owned_effects_blake3 = owned_effects.canonical_blake3()?;

        let mut payload = Vec::with_capacity(99);
        payload.extend_from_slice(&canonical_child_prog_blake3);
        payload.push(0);
        payload.extend_from_slice(&portable_contract_blake3);
        payload.push(0);
        payload.extend_from_slice(&owned_effects_blake3);
        payload.push(0);

        Ok(Self(blake3_domain_raw(SW_IMPORT_ID_DOMAIN, &payload)))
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
    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::DrawPermit => out.push(1),
            Self::SealedRecord => out.push(2),
            Self::CreditToken => out.push(3),
            Self::CapabilityGrant => out.push(4),
            Self::Custom(name) => {
                if name.trim().is_empty() {
                    return Err(OsTypeError::InvalidRoleRule(
                        "Custom PermitKind name must be non-empty".to_string(),
                    ));
                }
                out.push(5);
                push_str_canonical(name, "permit_kind.custom", out)?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuccessPredicate {
    ReturnEqZero,
    ReturnNonZero,
    ReturnSignedNonNegative,
    ReturnSignedPositive,
}

impl SuccessPredicate {
    const fn canonical_tag(self) -> u8 {
        match self {
            Self::ReturnEqZero => 1,
            Self::ReturnNonZero => 2,
            Self::ReturnSignedNonNegative => 3,
            Self::ReturnSignedPositive => 4,
        }
    }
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
        if self.region_id.trim().is_empty() {
            return Err(OsTypeError::InvalidRoleRule(
                "ProtectedRegionSpec.region_id must be non-empty".to_string(),
            ));
        }
        if self.authority_id.trim().is_empty() {
            return Err(OsTypeError::InvalidRoleRule(
                "ProtectedRegionSpec.authority_id must be non-empty".to_string(),
            ));
        }
        if self.byte_len == 0 || self.byte_len >= (1u64 << 62) {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "ProtectedRegionSpec `{}` byte_len {} must be in 1..2^62",
                self.region_id, self.byte_len
            )));
        }
        Ok(())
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
        out.extend_from_slice(&byte_len.to_le_bytes());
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

    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        if arg_idx >= arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "MailboxWordInvariant arg_idx {arg_idx} >= arity {arity}"
            )));
        }
        if min_val > max_val {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "MailboxWordInvariant min_val {min_val} > max_val {max_val}"
            )));
        }
        let end = u128::from(byte_offset).saturating_add(8u128);
        match param_kinds.get(arg_idx) {
            Some(
                ParamContractKind::ReadableBuffer { byte_len }
                | ParamContractKind::WritableBuffer { byte_len },
            ) if end <= u128::from(*byte_len) => Ok(()),
            Some(_) | None => Err(OsTypeError::InvalidRoleRule(format!(
                "MailboxWordInvariant arg_idx {arg_idx} must be a Readable/WritableBuffer covering [{byte_offset}..{end})"
            ))),
        }
    }

    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        let Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *self;
        push_len_u32(arg_idx, "mailbox_const.arg_idx", out)?;
        out.extend_from_slice(&byte_offset.to_le_bytes());
        out.extend_from_slice(&min_val.to_le_bytes());
        out.extend_from_slice(&max_val.to_le_bytes());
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
    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        match self {
            Self::None => Ok(()),
            Self::ReturnValue {
                authority_id,
                permit_kind,
                success_pred: _,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => {
                validate_permit_common(
                    authority_id,
                    permit_kind,
                    required_op_const,
                    required_mailbox_consts,
                    bound_request_arg_indices,
                    arity,
                    param_kinds,
                )
            }
            Self::ReturnAndMailboxWord {
                authority_id,
                permit_kind,
                success_pred: _,
                io_arg_idx,
                byte_offset,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => {
                if *io_arg_idx >= arity {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "mailbox io_arg_idx {io_arg_idx} >= arity {arity}"
                    )));
                }
                let end = u128::from(*byte_offset).saturating_add(8u128);
                match param_kinds.get(*io_arg_idx) {
                    Some(ParamContractKind::WritableBuffer { byte_len })
                        if end <= u128::from(*byte_len) => {}
                    Some(_) | None => {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "mailbox io_arg_idx {io_arg_idx} must be a WritableBuffer covering [{byte_offset}..{end})"
                        )));
                    }
                }
                validate_permit_common(
                    authority_id,
                    permit_kind,
                    required_op_const,
                    required_mailbox_consts,
                    bound_request_arg_indices,
                    arity,
                    param_kinds,
                )
            }
        }
    }

    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::None => out.push(0),
            Self::ReturnValue {
                authority_id,
                permit_kind,
                success_pred,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => {
                out.push(1);
                push_str_canonical(authority_id, "authority_id", out)?;
                permit_kind.encode_canonical(out)?;
                out.push(success_pred.canonical_tag());
                encode_permit_tail(
                    required_op_const,
                    required_mailbox_consts,
                    bound_request_arg_indices,
                    out,
                )?;
            }
            Self::ReturnAndMailboxWord {
                authority_id,
                permit_kind,
                success_pred,
                io_arg_idx,
                byte_offset,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices,
            } => {
                out.push(2);
                push_str_canonical(authority_id, "authority_id", out)?;
                permit_kind.encode_canonical(out)?;
                out.push(success_pred.canonical_tag());
                push_len_u32(*io_arg_idx, "io_arg_idx", out)?;
                out.extend_from_slice(&byte_offset.to_le_bytes());
                encode_permit_tail(
                    required_op_const,
                    required_mailbox_consts,
                    bound_request_arg_indices,
                    out,
                )?;
            }
        }
        Ok(())
    }
}

fn validate_permit_common(
    authority_id: &str,
    permit_kind: &PermitKind,
    required_op_const: &Option<(usize, i64)>,
    required_mailbox_consts: &[MailboxWordInvariant],
    bound_request_arg_indices: &[usize],
    arity: usize,
    param_kinds: &[ParamContractKind],
) -> Result<(), OsTypeError> {
    if authority_id.trim().is_empty() {
        return Err(OsTypeError::InvalidRoleRule(
            "PermitProductionSpec authority_id must be non-empty".to_string(),
        ));
    }
    let mut sink_buf = Vec::new();
    permit_kind.encode_canonical(&mut sink_buf)?;
    if let Some((op_arg_idx, _)) = required_op_const {
        if *op_arg_idx >= arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PermitProductionSpec required_op_const arg_idx {op_arg_idx} >= arity {arity}"
            )));
        }
        if !matches!(param_kinds.get(*op_arg_idx), Some(ParamContractKind::Scalar)) {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PermitProductionSpec required_op_const arg_idx {op_arg_idx} must be Scalar"
            )));
        }
    }
    for inv in required_mailbox_consts {
        inv.validate(arity, param_kinds)?;
    }
    for &idx in bound_request_arg_indices {
        if idx >= arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "bound_request_arg_idx {idx} >= arity {arity}"
            )));
        }
    }
    Ok(())
}

fn encode_permit_tail(
    required_op_const: &Option<(usize, i64)>,
    required_mailbox_consts: &[MailboxWordInvariant],
    bound_request_arg_indices: &[usize],
    out: &mut Vec<u8>,
) -> Result<(), OsTypeError> {
    match required_op_const {
        None => out.push(0),
        Some((arg_idx, expected_val)) => {
            out.push(1);
            push_len_u32(*arg_idx, "required_op_const.arg_idx", out)?;
            out.extend_from_slice(&expected_val.to_le_bytes());
        }
    }
    push_len_u32(
        required_mailbox_consts.len(),
        "required_mailbox_consts",
        out,
    )?;
    for inv in required_mailbox_consts {
        inv.encode_canonical(out)?;
    }
    push_len_u32(bound_request_arg_indices.len(), "bound_req", out)?;
    for &idx in bound_request_arg_indices {
        push_len_u32(idx, "bound_req.idx", out)?;
    }
    Ok(())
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
    fn validate(&self, arity: usize, param_kinds: &[ParamContractKind]) -> Result<(), OsTypeError> {
        let Self {
            permit_arg_idx,
            required_kind,
            required_authority_id,
            required_authority_import_id: _,
            bound_request_arg_indices,
        } = self;
        if required_authority_id.trim().is_empty() {
            return Err(OsTypeError::InvalidRoleRule(
                "PermitConsumptionSpec.required_authority_id must be non-empty".to_string(),
            ));
        }
        if *permit_arg_idx >= arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PermitConsumptionSpec.permit_arg_idx {permit_arg_idx} >= arity {arity}"
            )));
        }
        match param_kinds.get(*permit_arg_idx) {
            Some(ParamContractKind::AffinePermit { kind }) if kind == required_kind => {}
            Some(_) | None => {
                return Err(OsTypeError::InvalidRoleRule(format!(
                    "param_kinds[{permit_arg_idx}] must declare AffinePermit({required_kind:?})"
                )));
            }
        }
        for &idx in bound_request_arg_indices {
            if idx >= arity || idx == *permit_arg_idx {
                return Err(OsTypeError::InvalidRoleRule(format!(
                    "PermitConsumptionSpec bound_request_arg_idx {idx} invalid for arity {arity}"
                )));
            }
        }
        Ok(())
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
        match required_authority_import_id {
            None => out.push(0),
            Some(id) => {
                out.push(1);
                out.extend_from_slice(id.as_bytes());
            }
        }
        push_len_u32(bound_request_arg_indices.len(), "sink_bound_req", out)?;
        for &idx in bound_request_arg_indices {
            push_len_u32(idx, "sink_bound_req.idx", out)?;
        }
        Ok(())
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
                if *byte_len == 0 || *byte_len >= (1u64 << 62) {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "ParamContractKind buffer byte_len {byte_len} must be in 1..2^62"
                    )));
                }
                Ok(())
            }
            Self::ProtectedRegion(spec) => spec.validate(),
            Self::AffinePermit { kind } => {
                let mut tmp = Vec::new();
                kind.encode_canonical(&mut tmp)
            }
        }
    }

    fn encode_canonical(&self, out: &mut Vec<u8>) -> Result<(), OsTypeError> {
        match self {
            Self::Scalar => out.push(1),
            Self::ReadableBuffer { byte_len } => {
                out.push(2);
                out.extend_from_slice(&byte_len.to_le_bytes());
            }
            Self::WritableBuffer { byte_len } => {
                out.push(3);
                out.extend_from_slice(&byte_len.to_le_bytes());
            }
            Self::ProtectedRegion(spec) => {
                out.push(4);
                spec.encode_canonical(out)?;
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
        if contract_name.trim().is_empty() {
            return Err(OsTypeError::InvalidRoleRule(
                "PortableSwContract.contract_name must be non-empty".to_string(),
            ));
        }
        if *arity == 0 || *arity > 4 || *arity != child_prog.arity() {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PortableSwContract `{contract_name}` arity {arity} != program arity {}",
                child_prog.arity()
            )));
        }
        if param_kinds.len() != *arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PortableSwContract `{contract_name}` param_kinds len {} != arity {arity}",
                param_kinds.len()
            )));
        }
        if entry_pre != child_prog.entry_pre() {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "PortableSwContract `{contract_name}` entry_pre disagrees with parsed child program"
            )));
        }
        for (idx, pk) in param_kinds.iter().enumerate() {
            pk.validate()?;
            match pk {
                ParamContractKind::ReadableBuffer { byte_len } => {
                    if !entry_pre_has_readable(entry_pre, idx, *byte_len) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "PortableSwContract `{contract_name}` param {idx} ReadableBuffer({byte_len}) not backed by entry_pre"
                        )));
                    }
                }
                ParamContractKind::WritableBuffer { byte_len } => {
                    if !entry_pre_has_writable(entry_pre, idx, *byte_len) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "PortableSwContract `{contract_name}` param {idx} WritableBuffer({byte_len}) not backed by entry_pre"
                        )));
                    }
                }
                ParamContractKind::ProtectedRegion(spec) => {
                    let ok = if spec.writable {
                        entry_pre_has_writable(entry_pre, idx, spec.byte_len)
                    } else {
                        entry_pre_has_readable(entry_pre, idx, spec.byte_len)
                    };
                    if !ok {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "PortableSwContract `{contract_name}` param {idx} ProtectedRegion `{}` ({} B) not backed by entry_pre",
                            spec.region_id, spec.byte_len
                        )));
                    }
                }
                ParamContractKind::Scalar | ParamContractKind::AffinePermit { kind: _ } => {}
            }
        }
        produces_permit.validate(*arity, param_kinds)?;
        if let Some(cons) = consumes_permit {
            cons.validate(*arity, param_kinds)?;
        }
        Ok(())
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
        buf.extend_from_slice(spec_id.as_bytes());
        buf.push(0);
        push_str_canonical(contract_name, "contract_name", &mut buf)?;
        push_len_u32(*arity, "arity", &mut buf)?;
        push_len_u32(param_kinds.len(), "param_kinds", &mut buf)?;
        for pk in param_kinds {
            pk.encode_canonical(&mut buf)?;
        }
        encode_entry_pre_os(entry_pre, &mut buf)?;
        produces_permit.encode_canonical(&mut buf)?;
        match consumes_permit {
            None => buf.push(0),
            Some(c) => {
                buf.push(1);
                c.encode_canonical(&mut buf)?;
            }
        }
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
        for r in owned_regions {
            r.validate()?;
        }
        let mut tmp = Vec::new();
        for p in exported_permits {
            p.encode_canonical(&mut tmp)?;
        }
        for p in consumed_permits {
            p.encode_canonical(&mut tmp)?;
        }
        for a in required_authorities {
            if a.trim().is_empty() {
                return Err(OsTypeError::InvalidRoleRule(
                    "OwnedEffectSet.required_authorities contains empty authority ID".to_string(),
                ));
            }
        }
        Ok(())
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

        let sorted_regions: BTreeSet<&ProtectedRegionSpec> = owned_regions.iter().collect();
        let sorted_exported: BTreeSet<&PermitKind> = exported_permits.iter().collect();
        let sorted_consumed: BTreeSet<&PermitKind> = consumed_permits.iter().collect();
        let sorted_auths: BTreeSet<&str> = required_authorities.iter().map(String::as_str).collect();

        let mut buf = Vec::with_capacity(128);
        buf.push(u8::from(*allows_mmio_volatile));
        push_len_u32(sorted_regions.len(), "owned_regions", &mut buf)?;
        for r in sorted_regions {
            r.encode_canonical(&mut buf)?;
        }
        push_len_u32(sorted_exported.len(), "exported_permits", &mut buf)?;
        for p in sorted_exported {
            p.encode_canonical(&mut buf)?;
        }
        push_len_u32(sorted_consumed.len(), "consumed_permits", &mut buf)?;
        for p in sorted_consumed {
            p.encode_canonical(&mut buf)?;
        }
        push_len_u32(sorted_auths.len(), "required_authorities", &mut buf)?;
        for a in sorted_auths {
            push_str_canonical(a, "required_authority", &mut buf)?;
        }
        Ok(blake3_domain_raw(SW_OWNED_EFFECTS_DOMAIN, &buf))
    }
}
