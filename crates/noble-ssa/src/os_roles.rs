#![forbid(unsafe_code)]
//! OS Composition Roles, Single-Domain Versioned `SwImportId` (`noble-sw-import/v2`),
//! Exact Import Catalog, Pointer/Region Provenance, Disjoint Writable Borrow Checking,
//! and Affine Protected-Sink Permit Flow Analysis (`Astra Track 1A`).
//!
//! **TCB Boundary (`AGENTS.md §3` + Astra Composition Plan §1):**
//! - Produces checked syntax, role, provenance, and exact import-identity witnesses
//!   ([`CheckedOsNode`], [`SwImportId`], [`PermitToken`], [`ProtectedRegionCapability`]).
//! - Authority-bearing types have **private fields**, **NO `Deserialize`**, and **NO public
//!   constructor from raw digests or booleans**.
//! - Carries **ZERO** proof authority (proof binding & Lean/nanoda replay live strictly in
//!   `noble-pcc`).
//! - Enforces **ZERO `#[allow(...)]`** attributes and **ZERO `..` struct wildcards** in TCB
//!   digest, binding, and admission paths.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::nssa_call_ir::{
    Blake3Hex, BuiltinCalleeKind, CalleeOrigin, IsaRequirement, LoadWidth, ResolvedCallee,
    ScalarBinOp,
};
use crate::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, MemRegionClass, StoreWidth, StoreWorldEntryPre,
    StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent,
};
use crate::pcc_ssa::bytes_to_hex;

/// Single-domain versioned OS import identity tag (`noble-sw-import/v2`).
pub const SW_IMPORT_ID_DOMAIN: &str = "noble-sw-import/v2";

/// Portable StoreWorld contract digest domain (`noble-sw-portable-contract/v2`).
pub const SW_PORTABLE_CONTRACT_DOMAIN: &str = "noble-sw-portable-contract/v2";

/// Owned effect-set digest domain (`noble-sw-owned-effects/v2`).
pub const SW_OWNED_EFFECTS_DOMAIN: &str = "noble-sw-owned-effects/v2";

/// Checked OS node witness digest domain (`noble-os-checked-node/v2`).
pub const OS_CHECKED_NODE_DOMAIN: &str = "noble-os-checked-node/v2";

/// Protected region capability witness digest domain (`noble-os-region-cap/v2`).
const OS_REGION_CAP_DOMAIN: &str = "noble-os-region-cap/v2";

/// Affine permit consumption token digest domain (`noble-os-permit-token/v2`).
const OS_PERMIT_TOKEN_DOMAIN: &str = "noble-os-permit-token/v2";

pub const E_OS_INVALID_IMPORT_SELECTOR: &str = "E_OS_INVALID_IMPORT_SELECTOR";
pub const E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN: &str = "E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN";
pub const E_OS_PROVENANCE_VIOLATION: &str = "E_OS_PROVENANCE_VIOLATION";
pub const E_OS_OVERLAPPING_WRITABLE_BORROW: &str = "E_OS_OVERLAPPING_WRITABLE_BORROW";
pub const E_OS_FORGED_PERMIT: &str = "E_OS_FORGED_PERMIT";
pub const E_OS_UNCHECKED_PERMIT_USE: &str = "E_OS_UNCHECKED_PERMIT_USE";
pub const E_OS_AFFINE_PERMIT_REUSED: &str = "E_OS_AFFINE_PERMIT_REUSED";
pub const E_OS_OFFSET_WRAP_OR_OOB: &str = "E_OS_OFFSET_WRAP_OR_OOB";
pub const E_OS_UNAUTHORIZED_IMPORT: &str = "E_OS_UNAUTHORIZED_IMPORT";
pub const E_OS_MISSING_REQUIRED_SINK: &str = "E_OS_MISSING_REQUIRED_SINK";
pub const E_OS_MISSING_REQUIRED_SERVICE: &str = "E_OS_MISSING_REQUIRED_SERVICE";
pub const E_OS_PERMIT_REQUEST_MISMATCH: &str = "E_OS_PERMIT_REQUEST_MISMATCH";
pub const E_OS_INVALID_ROLE_RULE: &str = "E_OS_INVALID_ROLE_RULE";
pub const E_OS_UNSUPPORTED_BUILTIN_ESCAPE: &str = "E_OS_UNSUPPORTED_BUILTIN_ESCAPE";

fn blake3_domain_bytes(domain: &str, data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    *h.finalize().as_bytes()
}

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

// ============================================================================
// Structured Fail-Closed OS Role & Effect Type Errors
// ============================================================================

/// Structured fail-closed error returned by [`ExactImportCatalog`] and [`check_os_node`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsTypeError {
    AmbiguousOrInvalidImportSelector(String),
    ProtectedRegionAccessForbidden(String),
    ProvenanceViolation(String),
    OverlappingWritableBorrow(String),
    ForgedPermit(String),
    UncheckedPermitUse(String),
    AffinePermitReused(String),
    OffsetWrapOrOob(String),
    UnauthorizedImport(String),
    MissingRequiredProtectedSink(String),
    MissingRequiredService(String),
    PermitRequestMismatch(String),
    InvalidRoleRule(String),
    UnsupportedBuiltinEscape(String),
}

impl OsTypeError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::AmbiguousOrInvalidImportSelector(_) => E_OS_INVALID_IMPORT_SELECTOR,
            Self::ProtectedRegionAccessForbidden(_) => E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN,
            Self::ProvenanceViolation(_) => E_OS_PROVENANCE_VIOLATION,
            Self::OverlappingWritableBorrow(_) => E_OS_OVERLAPPING_WRITABLE_BORROW,
            Self::ForgedPermit(_) => E_OS_FORGED_PERMIT,
            Self::UncheckedPermitUse(_) => E_OS_UNCHECKED_PERMIT_USE,
            Self::AffinePermitReused(_) => E_OS_AFFINE_PERMIT_REUSED,
            Self::OffsetWrapOrOob(_) => E_OS_OFFSET_WRAP_OR_OOB,
            Self::UnauthorizedImport(_) => E_OS_UNAUTHORIZED_IMPORT,
            Self::MissingRequiredProtectedSink(_) => E_OS_MISSING_REQUIRED_SINK,
            Self::MissingRequiredService(_) => E_OS_MISSING_REQUIRED_SERVICE,
            Self::PermitRequestMismatch(_) => E_OS_PERMIT_REQUEST_MISMATCH,
            Self::InvalidRoleRule(_) => E_OS_INVALID_ROLE_RULE,
            Self::UnsupportedBuiltinEscape(_) => E_OS_UNSUPPORTED_BUILTIN_ESCAPE,
        }
    }

    pub fn message(&self) -> &str {
        match self {
            Self::AmbiguousOrInvalidImportSelector(m)
            | Self::ProtectedRegionAccessForbidden(m)
            | Self::ProvenanceViolation(m)
            | Self::OverlappingWritableBorrow(m)
            | Self::ForgedPermit(m)
            | Self::UncheckedPermitUse(m)
            | Self::AffinePermitReused(m)
            | Self::OffsetWrapOrOob(m)
            | Self::UnauthorizedImport(m)
            | Self::MissingRequiredProtectedSink(m)
            | Self::MissingRequiredService(m)
            | Self::PermitRequestMismatch(m)
            | Self::InvalidRoleRule(m)
            | Self::UnsupportedBuiltinEscape(m) => m,
        }
    }
}

impl fmt::Display for OsTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code(), self.message())
    }
}

impl std::error::Error for OsTypeError {}

// ============================================================================
// Single-Domain Versioned `SwImportId` (`noble-sw-import/v2`)
// ============================================================================

/// Single-domain versioned portable OS import identity (`noble-sw-import/v2`).
///
/// Commits strictly to:
/// `BLAKE3("noble-sw-import/v2", canonical_child_prog_blake3 || portable_contract_blake3 || owned_effects_blake3)`.
///
/// **TCB Invariant:** Private inner `[u8; 32]`, NO `Deserialize`, and NO public constructor from
/// raw bytes or hex strings. Obtainable ONLY via [`SwImportId::derive`] from an actual parsed
/// [`StoreWorldSsaProgram`] + [`PortableSwContract`] + [`OwnedEffectSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportId([u8; 32]);

impl SwImportId {
    /// Derive the single-domain `noble-sw-import/v2` identity from a parsed child
    /// [`StoreWorldSsaProgram`], its [`PortableSwContract`], and its [`OwnedEffectSet`].
    pub fn derive(
        child_prog: &StoreWorldSsaProgram,
        contract: &PortableSwContract,
        owned_effects: &OwnedEffectSet,
    ) -> Result<Self, OsTypeError> {
        let derived = Self::derive_with_parts(child_prog, contract, owned_effects)?;
        Ok(derived.import_id)
    }

    fn derive_with_parts(
        child_prog: &StoreWorldSsaProgram,
        contract: &PortableSwContract,
        owned_effects: &OwnedEffectSet,
    ) -> Result<DerivedImportParts, OsTypeError> {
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

        let raw = blake3_domain_bytes(SW_IMPORT_ID_DOMAIN, &payload);
        Ok(DerivedImportParts {
            import_id: Self(raw),
            canonical_child_prog_blake3,
            portable_contract_blake3,
            owned_effects_blake3,
        })
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        bytes_to_hex(&self.0)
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

impl Serialize for SwImportId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(&self.to_hex())
    }
}

struct DerivedImportParts {
    import_id: SwImportId,
    canonical_child_prog_blake3: [u8; 32],
    portable_contract_blake3: [u8; 32],
    owned_effects_blake3: [u8; 32],
}

// ============================================================================
// Portable Contracts, Protected Regions, Permits, and Owned Effects
// ============================================================================

/// Kind of non-forgeable affine permit produced by an authority and consumed by a protected sink.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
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

/// Predicate establishing when an authority `call_sw` return value denotes success vs denial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SuccessPredicate {
    /// Return value `rc == 0` denotes success; any nonzero value is denial/error.
    ReturnEqZero,
    /// Return value `rc != 0` denotes success; `0` is denial/error.
    ReturnNonZero,
    /// Signed return value `(rc as i64) >= 0` denotes success; negative is denial/error.
    ReturnSignedNonNegative,
    /// Signed return value `(rc as i64) > 0` denotes success; `<= 0` is denial/error.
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

/// Specification of a protected authority state region (e.g. capability table, key material,
/// nonce reservation journal, ring ownership words).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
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

/// Static invariant required on an 8-byte little-endian mailbox word in a buffer argument
/// at an authority `call_sw` site in order for that call to produce an affine permit.
///
/// For example, binding `io_buf[16] == 5` (BLK scheme) and `io_buf[24] in [1..=2]` (non-zero
/// BLK read/write rights mask) at `os_cap_arena_exec(..., op=2 CHECK, ...)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MailboxWordInvariant {
    /// Buffer argument index passed to the authority `call_sw`.
    pub arg_idx: usize,
    /// Byte offset inside that buffer argument (must cover `[byte_offset..byte_offset+8)`).
    pub byte_offset: u64,
    /// Inclusive minimum allowed unsigned 64-bit value of the stored u64 word.
    pub min_val: u64,
    /// Inclusive maximum allowed unsigned 64-bit value of the stored u64 word.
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
        let end = (u128::from(byte_offset)).saturating_add(8u128);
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

/// How an authority `call_sw` delivers an affine permit and its success status.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PermitProductionSpec {
    /// Ordinary callee that does not mint an affine permit.
    None,
    /// Return value carries both the success indicator (checked by `success_pred`) and the
    /// affine permit token once dominated by the success branch.
    ReturnValue {
        authority_id: String,
        permit_kind: PermitKind,
        success_pred: SuccessPredicate,
        /// Optional `(arg_idx, expected_const)` operation-selector guard: when `Some`, this
        /// authority call produces a permit ONLY when argument `arg_idx` at the call site is
        /// statically proven equal to `expected_const` (e.g. `(2, 2)` for `OP_CAP_CHECK`).
        required_op_const: Option<(usize, i64)>,
        /// Static invariants required on 8-byte little-endian mailbox words in buffer arguments
        /// at the call site in order to mint a permit (e.g. `scheme == 5`, `rights in 1..=2`).
        required_mailbox_consts: Vec<MailboxWordInvariant>,
        bound_request_arg_indices: Vec<usize>,
    },
    /// Return value carries status checked by `success_pred`, while the affine permit word is
    /// written into mailbox argument `io_arg_idx` at `byte_offset`.
    ReturnAndMailboxWord {
        authority_id: String,
        permit_kind: PermitKind,
        success_pred: SuccessPredicate,
        io_arg_idx: usize,
        byte_offset: u64,
        /// Optional `(arg_idx, expected_const)` operation-selector guard: when `Some`, this
        /// authority call produces a permit ONLY when argument `arg_idx` at the call site is
        /// statically proven equal to `expected_const`.
        required_op_const: Option<(usize, i64)>,
        /// Static invariants required on 8-byte little-endian mailbox words in buffer arguments
        /// at the call site in order to mint a permit.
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
                if authority_id.trim().is_empty() {
                    return Err(OsTypeError::InvalidRoleRule(
                        "PermitProductionSpec authority_id must be non-empty".to_string(),
                    ));
                }
                let mut sink_buf = Vec::new();
                permit_kind.encode_canonical(&mut sink_buf)?;
                if *io_arg_idx >= arity {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "mailbox io_arg_idx {io_arg_idx} >= arity {arity}"
                    )));
                }
                let end = (u128::from(*byte_offset)).saturating_add(8u128);
                match param_kinds.get(*io_arg_idx) {
                    Some(ParamContractKind::WritableBuffer { byte_len })
                        if end <= u128::from(*byte_len) => {}
                    Some(_) | None => {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "mailbox io_arg_idx {io_arg_idx} must be a WritableBuffer covering [{byte_offset}..{end})"
                        )));
                    }
                }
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
            }
        }
        Ok(())
    }
}

/// Requirement on a protected sink `call_sw` specifying which affine permit it consumes and
/// which request arguments must match the originating authority check.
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

/// Parameter contract kind in a [`PortableSwContract`].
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

/// Target-agnostic portable contract committed inside [`SwImportId`].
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
        Ok(blake3_domain_bytes(SW_PORTABLE_CONTRACT_DOMAIN, &buf))
    }
}

/// Owned effects & authority footprint committed inside [`SwImportId`].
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
        Ok(blake3_domain_bytes(SW_OWNED_EFFECTS_DOMAIN, &buf))
    }
}

// ============================================================================
// Exact Single-Domain Import Catalog (`ExactImportCatalog`)
// ============================================================================

/// Immutable catalog entry bound strictly by derived [`SwImportId`] (`noble-sw-import/v2`).
///
/// Private fields + NO `Deserialize` ensure entries can ONLY be constructed via
/// [`ExactImportCatalog::register`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwImportEntry {
    import_id: SwImportId,
    diagnostic_label: String,
    canonical_child_prog_blake3: [u8; 32],
    portable_contract_blake3: [u8; 32],
    owned_effects_blake3: [u8; 32],
    legacy_v1_ssa_blake3: Blake3Hex,
    depth: usize,
    static_stack_bytes: usize,
    isa_required: IsaRequirement,
    contract: PortableSwContract,
    owned_effects: OwnedEffectSet,
}

impl SwImportEntry {
    pub fn import_id(&self) -> SwImportId {
        self.import_id
    }

    pub fn diagnostic_label(&self) -> &str {
        &self.diagnostic_label
    }

    pub fn canonical_child_prog_blake3(&self) -> &[u8; 32] {
        &self.canonical_child_prog_blake3
    }

    pub fn portable_contract_blake3(&self) -> &[u8; 32] {
        &self.portable_contract_blake3
    }

    pub fn owned_effects_blake3(&self) -> &[u8; 32] {
        &self.owned_effects_blake3
    }

    pub fn legacy_v1_ssa_blake3(&self) -> &Blake3Hex {
        &self.legacy_v1_ssa_blake3
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn static_stack_bytes(&self) -> usize {
        self.static_stack_bytes
    }

    pub fn isa_required(&self) -> IsaRequirement {
        self.isa_required
    }

    pub fn contract(&self) -> &PortableSwContract {
        &self.contract
    }

    pub fn owned_effects(&self) -> &OwnedEffectSet {
        &self.owned_effects
    }
}

/// Exact single-domain (`noble-sw-import/v2`) import catalog.
///
/// Resolves ONLY exact 64-character lowercase hexadecimal [`SwImportId`] selectors:
/// - **ZERO** 8-char or partial prefix matching,
/// - **ZERO** cross-domain fallback (rejects v1 `ssa_blake3`, `raw_text_blake3`, `text_blake3`,
///   and component sub-digests with [`OsTypeError::AmbiguousOrInvalidImportSelector`]),
/// - **ZERO** name fallback,
/// - **ZERO** implicit `"latest"`.
#[derive(Clone, Debug, Default)]
pub struct ExactImportCatalog {
    entries: BTreeMap<SwImportId, SwImportEntry>,
    by_hex: BTreeMap<String, SwImportId>,
    wrong_domain_digests: BTreeMap<String, &'static str>,
}

impl ExactImportCatalog {
    pub fn new() -> Self {
        Self::default()
    }

    /// Derive and register a single-domain [`SwImportId`] entry from a parsed child program,
    /// portable contract, and owned effect set.
    pub fn register(
        &mut self,
        diagnostic_label: impl Into<String>,
        child_prog: &StoreWorldSsaProgram,
        contract: PortableSwContract,
        owned_effects: OwnedEffectSet,
    ) -> Result<SwImportId, OsTypeError> {
        let label = diagnostic_label.into();
        if label.trim().is_empty() {
            return Err(OsTypeError::InvalidRoleRule(
                "ExactImportCatalog diagnostic_label must be non-empty".to_string(),
            ));
        }
        let parts = SwImportId::derive_with_parts(child_prog, &contract, &owned_effects)?;
        let legacy_v1_ssa = Blake3Hex::parse(child_prog.ssa_blake3()).map_err(|e| {
            OsTypeError::InvalidRoleRule(format!("invalid child ssa_blake3: {e}"))
        })?;
        let entry = SwImportEntry {
            import_id: parts.import_id,
            diagnostic_label: label,
            canonical_child_prog_blake3: parts.canonical_child_prog_blake3,
            portable_contract_blake3: parts.portable_contract_blake3,
            owned_effects_blake3: parts.owned_effects_blake3,
            legacy_v1_ssa_blake3: legacy_v1_ssa.clone(),
            depth: child_prog.depth(),
            static_stack_bytes: child_prog.static_stack_bound_bytes(),
            isa_required: child_prog.derived_isa_required(),
            contract,
            owned_effects,
        };
        if let Some(existing) = self.entries.get(&parts.import_id) {
            if existing.canonical_child_prog_blake3 == entry.canonical_child_prog_blake3
                && existing.portable_contract_blake3 == entry.portable_contract_blake3
                && existing.owned_effects_blake3 == entry.owned_effects_blake3
                && existing.contract == entry.contract
                && existing.owned_effects == entry.owned_effects
            {
                return Ok(parts.import_id);
            }
            return Err(OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "conflicting SwImportEntry for derived SwImportId `{}`",
                parts.import_id
            )));
        }
        let id_hex = parts.import_id.to_hex();
        self.wrong_domain_digests.insert(
            bytes_to_hex(&parts.canonical_child_prog_blake3),
            "noble-sw-portable-prog/v2",
        );
        self.wrong_domain_digests.insert(
            bytes_to_hex(&parts.portable_contract_blake3),
            SW_PORTABLE_CONTRACT_DOMAIN,
        );
        self.wrong_domain_digests.insert(
            bytes_to_hex(&parts.owned_effects_blake3),
            SW_OWNED_EFFECTS_DOMAIN,
        );
        self.wrong_domain_digests.insert(
            legacy_v1_ssa.as_str().to_string(),
            "noble-pcc-store-world-ssa/v1",
        );
        self.by_hex.insert(id_hex, parts.import_id);
        self.entries.insert(parts.import_id, entry);
        Ok(parts.import_id)
    }

    /// Record a known legacy v1 machine-code hash (`raw_text_blake3` / `text_blake3`) strictly
    /// for explicit wrong-domain rejection diagnostics.
    pub fn record_legacy_wrong_domain_hash(&mut self, digest: Blake3Hex, domain_label: &'static str) {
        self.wrong_domain_digests
            .insert(digest.as_str().to_string(), domain_label);
    }

    /// Resolve ONLY an exact 64-character lowercase hex [`SwImportId`] selector.
    ///
    /// Rejects partial prefixes (e.g. 8-hex or 16-hex), uppercase hex, names, wrong-domain
    /// 64-hex hashes, and unknown digests fail-closed with
    /// [`OsTypeError::AmbiguousOrInvalidImportSelector`] (`E_OS_INVALID_IMPORT_SELECTOR`).
    pub fn resolve_selector(&self, selector: &str) -> Result<&SwImportEntry, OsTypeError> {
        if selector.len() != 64
            || !selector
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "import selector `{selector}` rejected: exact 64-char lowercase hex {SW_IMPORT_ID_DOMAIN} SwImportId required (prefixes/names/uppercase forbidden)"
            )));
        }
        if let Some(&wrong_domain) = self.wrong_domain_digests.get(selector) {
            return Err(OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "import selector `{selector}` belongs to forbidden domain `{wrong_domain}` (expected `{SW_IMPORT_ID_DOMAIN}`)"
            )));
        }
        let Some(id) = self.by_hex.get(selector) else {
            return Err(OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "unknown {SW_IMPORT_ID_DOMAIN} SwImportId selector `{selector}`"
            )));
        };
        self.entries.get(id).ok_or_else(|| {
            OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "missing catalog entry for SwImportId `{selector}`"
            ))
        })
    }

    pub fn resolve_exact(&self, id: &SwImportId) -> Result<&SwImportEntry, OsTypeError> {
        self.entries.get(id).ok_or_else(|| {
            OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "SwImportId `{id}` is not registered in ExactImportCatalog"
            ))
        })
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

// ============================================================================
// OS Role Policy Definitions (`ProfileNodeRule`, `NodeRole`, `ParamRole`)
// ============================================================================

/// Subregion classification inside a partitioned [`ParamRole::WorldArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArenaSubregionKind {
    Scratch { writable: bool },
    Protected(ProtectedRegionSpec),
}

/// Disjoint subregion inside a [`ParamRole::WorldArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArenaSubregion {
    pub start_offset: u64,
    pub len_bytes: u64,
    pub kind: ArenaSubregionKind,
}

/// Role of each entry parameter (`0..arity`) of an OS node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamRole {
    Scalar { min: u64, max: u64 },
    ScratchBuffer { len_bytes: u64, writable: bool },
    ProtectedRegion(ProtectedRegionSpec),
    WorldArena { len_bytes: u64, subregions: Vec<ArenaSubregion> },
}

/// Required protected sink binding for a [`NodeRole::Composite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtectedSinkSpec {
    pub sink_import_id: SwImportId,
    pub required_permit_kind: PermitKind,
    pub required_authority_import_id: SwImportId,
}

/// Required root event dispatch descriptor for [`NodeRole::Root`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EventDispatchSpec {
    pub event_arg_idx: usize,
    pub required_event_ids: Vec<u64>,
}

/// Closed OS node architectural role (Astra Composition Plan §1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeRole {
    /// Approved authority primitive: ONLY this body may directly load/store inside
    /// `exclusive_state_region`.
    Primitive {
        authority_id: String,
        exclusive_state_region: ProtectedRegionSpec,
        exported_permit_kind: Option<PermitKind>,
        allowed_imports: Vec<SwImportId>,
        allows_mmio_volatile: bool,
    },
    /// Composite subsystem: may branch, sequence calls, and touch its own bounded scratch,
    /// strictly FORBIDDEN from direct access to any protected region, integer-to-pointer casts,
    /// overlapping writable borrows, or unauthenticated protected sinks.
    Composite {
        allowed_imports: Vec<SwImportId>,
        required_protected_sinks: Vec<ProtectedSinkSpec>,
    },
    /// Single certified OS root entry node (`os_step`) dispatching events to required services.
    Root {
        entry_event_dispatch: EventDispatchSpec,
        allowed_imports: Vec<SwImportId>,
        required_services: Vec<SwImportId>,
    },
}

/// Independent profile policy rule checked against a parsed `StoreWorldSsaProgram`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProfileNodeRule {
    pub node_name: String,
    pub role: NodeRole,
    pub param_roles: Vec<ParamRole>,
    pub allow_pure_builtins: bool,
}

// ============================================================================
// Private-Field Witness Types (NO `Deserialize`, NO Public Raw Constructors!)
// ============================================================================

/// Witness proving exclusive direct-access capability over a single protected authority region.
///
/// **TCB Invariant:** Private fields, NO `Deserialize`, NO public raw constructor. Minted ONLY
/// inside [`check_os_node`] for a verified [`NodeRole::Primitive`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtectedRegionCapability {
    authority_id: String,
    region: ProtectedRegionSpec,
    holder_prog_blake3: [u8; 32],
    access_witness_blake3: [u8; 32],
}

impl ProtectedRegionCapability {
    pub fn authority_id(&self) -> &str {
        &self.authority_id
    }

    pub fn region(&self) -> &ProtectedRegionSpec {
        &self.region
    }

    pub fn holder_prog_blake3(&self) -> &[u8; 32] {
        &self.holder_prog_blake3
    }

    pub fn access_witness_blake3(&self) -> &[u8; 32] {
        &self.access_witness_blake3
    }
}

/// Record of the dominating branch check that validated an authority's success return.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuccessGuardEvidence {
    predicate: SuccessPredicate,
    branch_taken_nonzero: bool,
}

impl SuccessGuardEvidence {
    pub fn predicate(&self) -> SuccessPredicate {
        self.predicate
    }

    pub fn branch_taken_nonzero(&self) -> bool {
        self.branch_taken_nonzero
    }
}

/// Witness proving an affine permit was minted by a designated authority `call_sw`, checked on a
/// dominating success branch, bound to matching request operands, and consumed at most once by a
/// matching protected sink.
///
/// **TCB Invariant:** Private fields, NO `Deserialize`, NO public raw constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermitToken {
    kind: PermitKind,
    authority_id: String,
    authority_import_id: SwImportId,
    sink_import_id: SwImportId,
    producer_call_site: usize,
    consumer_sink_site: usize,
    checked_success_guard: SuccessGuardEvidence,
    token_digest: [u8; 32],
}

impl PermitToken {
    pub fn kind(&self) -> &PermitKind {
        &self.kind
    }

    pub fn authority_id(&self) -> &str {
        &self.authority_id
    }

    pub fn authority_import_id(&self) -> SwImportId {
        self.authority_import_id
    }

    pub fn sink_import_id(&self) -> SwImportId {
        self.sink_import_id
    }

    pub fn producer_call_site(&self) -> usize {
        self.producer_call_site
    }

    pub fn consumer_sink_site(&self) -> usize {
        self.consumer_sink_site
    }

    pub fn checked_success_guard(&self) -> &SuccessGuardEvidence {
        &self.checked_success_guard
    }

    pub fn token_digest(&self) -> &[u8; 32] {
        &self.token_digest
    }
}

/// Role classification recorded inside a [`CheckedOsNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckedNodeRoleKind {
    Primitive,
    Composite,
    Root,
}

/// Checked `call_sw` site resolved against [`ExactImportCatalog`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedImportCallSite {
    call_site_id: usize,
    callee_idx: usize,
    import_id: SwImportId,
    diagnostic_label: String,
}

impl CheckedImportCallSite {
    pub fn call_site_id(&self) -> usize {
        self.call_site_id
    }

    pub fn callee_idx(&self) -> usize {
        self.callee_idx
    }

    pub fn import_id(&self) -> SwImportId {
        self.import_id
    }

    pub fn diagnostic_label(&self) -> &str {
        &self.diagnostic_label
    }
}

/// Checked OS node produced exclusively by [`check_os_node`].
///
/// Carries checked syntax, exact `SwImportId` bindings, exclusive primitive region capability (if
/// `Primitive`), and verified affine permit consumption chains — with **ZERO proof authority**,
/// **private fields**, **NO `Deserialize`**, and **NO public raw constructor**.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedOsNode {
    node_name: String,
    fn_name: String,
    role_kind: CheckedNodeRoleKind,
    portable_prog_blake3: [u8; 32],
    ssa_blake3: Blake3Hex,
    exclusive_region_cap: Option<ProtectedRegionCapability>,
    resolved_imports: Vec<CheckedImportCallSite>,
    consumed_permits: Vec<PermitToken>,
    dispatched_events: Vec<u64>,
    reached_services: Vec<SwImportId>,
    checked_memory_accesses: usize,
    node_check_digest: [u8; 32],
}

impl CheckedOsNode {
    pub fn node_name(&self) -> &str {
        &self.node_name
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn role_kind(&self) -> CheckedNodeRoleKind {
        self.role_kind
    }

    pub fn portable_prog_blake3(&self) -> &[u8; 32] {
        &self.portable_prog_blake3
    }

    pub fn ssa_blake3(&self) -> &Blake3Hex {
        &self.ssa_blake3
    }

    pub fn exclusive_region_cap(&self) -> Option<&ProtectedRegionCapability> {
        self.exclusive_region_cap.as_ref()
    }

    pub fn resolved_imports(&self) -> &[CheckedImportCallSite] {
        &self.resolved_imports
    }

    pub fn consumed_permits(&self) -> &[PermitToken] {
        &self.consumed_permits
    }

    pub fn dispatched_events(&self) -> &[u64] {
        &self.dispatched_events
    }

    pub fn reached_services(&self) -> &[SwImportId] {
        &self.reached_services
    }

    pub fn checked_memory_accesses(&self) -> usize {
        self.checked_memory_accesses
    }

    pub fn node_check_digest(&self) -> &[u8; 32] {
        &self.node_check_digest
    }
}

// ============================================================================
// Per-SSA-Value Provenance & Abstract Interval Domain
// ============================================================================

/// Inclusive unsigned 64-bit interval `[lo, hi]` (`lo <= hi`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct U64Range {
    pub lo: u64,
    pub hi: u64,
}

impl U64Range {
    pub const TOP: Self = Self { lo: 0, hi: u64::MAX };

    pub const fn exact(v: u64) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn new(lo: u64, hi: u64) -> Result<Self, OsTypeError> {
        if lo > hi {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "invalid U64Range [{lo}, {hi}]"
            )));
        }
        Ok(Self { lo, hi })
    }

    pub const fn as_exact(self) -> Option<u64> {
        if self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    pub fn widen(prev: Self, next: Self) -> Self {
        Self {
            lo: if next.lo < prev.lo { 0 } else { prev.lo },
            hi: if next.hi > prev.hi { u64::MAX } else { prev.hi },
        }
    }

    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    fn eval_binop(op: ScalarBinOp, a: Self, b: Self) -> Self {
        if let (Some(av), Some(bv)) = (a.as_exact(), b.as_exact()) {
            return Self::exact(op.eval(av, bv));
        }
        match op {
            ScalarBinOp::Add => {
                let lo = (u128::from(a.lo)).saturating_add(u128::from(b.lo));
                let hi = (u128::from(a.hi)).saturating_add(u128::from(b.hi));
                match (u64::try_from(lo), u64::try_from(hi)) {
                    (Ok(lo), Ok(hi)) => Self { lo, hi },
                    _ => Self::TOP,
                }
            }
            ScalarBinOp::Sub => {
                if a.lo >= b.hi {
                    Self {
                        lo: a.lo.saturating_sub(b.hi),
                        hi: a.hi.saturating_sub(b.lo),
                    }
                } else {
                    Self::TOP
                }
            }
            ScalarBinOp::Mul => {
                let hi = (u128::from(a.hi)).saturating_mul(u128::from(b.hi));
                match u64::try_from(hi) {
                    Ok(hi) => Self {
                        lo: a.lo.saturating_mul(b.lo),
                        hi,
                    },
                    Err(_) => Self::TOP,
                }
            }
            ScalarBinOp::Band => Self {
                lo: 0,
                hi: a.hi.min(b.hi),
            },
            ScalarBinOp::Bor | ScalarBinOp::Bxor => {
                let mask = a.hi | b.hi;
                let hi = if mask == 0 {
                    0
                } else {
                    u64::MAX >> mask.leading_zeros()
                };
                Self { lo: 0, hi }
            }
            ScalarBinOp::Shl => {
                if b.hi < 64 {
                    let hi = u128::from(a.hi) << b.hi;
                    if let Ok(hi) = u64::try_from(hi) {
                        return Self {
                            lo: a.lo << b.lo,
                            hi,
                        };
                    }
                }
                Self::TOP
            }
            ScalarBinOp::Shr => {
                if b.hi < 64 {
                    Self {
                        lo: a.lo >> b.hi,
                        hi: a.hi >> b.lo,
                    }
                } else {
                    Self { lo: 0, hi: a.hi }
                }
            }
            ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => Self { lo: 0, hi: 1 },
        }
    }
}

/// Per-SSA-value provenance tracked through assignments, branches, loops, and calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueProvenance {
    /// Ordinary integer scalar carrying a sound unsigned interval.
    Scalar { range: U64Range },
    /// Pointer into a node's own bounded scratch or public I/O buffer slice `[slice_start..slice_end)`.
    ScratchPtr {
        base_id: u32,
        writable: bool,
        slice_start: u64,
        slice_end: u64,
        offset_range: U64Range,
    },
    /// Pointer into a partitioned world arena `[0..arena_len)`.
    WorldArenaPtr {
        base_id: u32,
        arena_len: u64,
        offset_range: U64Range,
    },
    /// Direct pointer into a protected authority region (dereferenceable ONLY by the owning
    /// [`NodeRole::Primitive`]).
    ProtectedPtr {
        base_id: u32,
        region_id: String,
        authority_id: String,
        writable: bool,
        slice_start: u64,
        slice_end: u64,
        offset_range: U64Range,
    },
    /// Opaque handle to a protected authority region held by a Composite or Root (direct loads,
    /// stores, and integer casts are strictly forbidden; may be forwarded to the owning authority).
    OpaqueHandle {
        base_id: u32,
        region_id: String,
        authority_id: String,
        writable: bool,
        slice_start: u64,
        slice_end: u64,
        offset_range: U64Range,
    },
    /// Affine permit produced by a designated authority `call_sw`.
    Permit {
        permit_id: u64,
        kind: PermitKind,
        authority_import_id: SwImportId,
        authority_id: String,
        source_call_site: usize,
        checked_success: bool,
    },
}

// ============================================================================
// Internal Abstract Execution Environment & Provenance / Affine Permit Engine
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum PermitLifecycle {
    Unchecked,
    CheckedLive(SuccessGuardEvidence),
    InvalidatedByFailure,
    Consumed,
    LockedByLoop,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RequestOperandBinding {
    value_id: u64,
    buffer_epoch: Option<(u32, u64)>,
}

#[derive(Clone, Debug)]
struct PermitMetadata {
    kind: PermitKind,
    authority_id: String,
    authority_import_id: SwImportId,
    source_call_site: usize,
    success_pred: SuccessPredicate,
    bound_requests: Vec<RequestOperandBinding>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct MailboxPermitEntry {
    permit_id: u64,
    base_id: u32,
    byte_offset: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PermitBranchEffect {
    ProvesSuccess(u64, SuccessGuardEvidence),
    ProvesFailure(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ScalarRefine {
    slot: usize,
    expected_value_id: u64,
    range: U64Range,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CondFact {
    then_permit: Vec<PermitBranchEffect>,
    else_permit: Vec<PermitBranchEffect>,
    then_scalar: Vec<ScalarRefine>,
    else_scalar: Vec<ScalarRefine>,
    then_events: Vec<u64>,
    is_bool_01: bool,
}

impl CondFact {
    fn empty() -> Self {
        Self {
            then_permit: Vec::new(),
            else_permit: Vec::new(),
            then_scalar: Vec::new(),
            else_scalar: Vec::new(),
            then_events: Vec::new(),
            is_bool_01: false,
        }
    }
}

#[derive(Clone, Debug)]
struct SlotState {
    prov: ValueProvenance,
    value_id: u64,
    status_of_permit: Option<u64>,
    cond_fact: Option<CondFact>,
}

#[derive(Clone, Debug)]
struct FlowEnv {
    slots: Vec<SlotState>,
    permit_states: BTreeMap<u64, PermitLifecycle>,
    buffer_epochs: BTreeMap<u32, u64>,
    mailbox_permits: Vec<MailboxPermitEntry>,
    /// Sound static value ranges of 8-byte little-endian mailbox words written via
    /// `buf.store.u64` at exact `(base_id, abs_byte_offset)`. Invalidated on any overlapping
    /// store or writable callee invocation.
    mailbox_word_ranges: BTreeMap<(u32, u64), U64Range>,
}

struct StoreOp {
    rc: MemRegionClass,
    width: StoreWidth,
    is_be: bool,
    base: usize,
    idx: usize,
    val: usize,
}

struct WorldArenaLayout {
    subregions: Vec<ArenaSubregion>,
}

struct CheckContext<'a> {
    ast: &'a StoreWorldSsaProgram,
    role: &'a ProfileNodeRule,
    imports: &'a ExactImportCatalog,
    allowed_imports: BTreeSet<SwImportId>,
    owned_primitive_region: Option<(String, ProtectedRegionSpec)>,
    allows_mmio_volatile: bool,
    event_dispatch: Option<(usize, BTreeSet<u64>)>,
    world_arenas: BTreeMap<u32, WorldArenaLayout>,
    next_value_id: u64,
    next_permit_id: u64,
    next_call_site_id: usize,
    next_epoch: u64,
    permit_meta: BTreeMap<u64, PermitMetadata>,
    resolved_imports: Vec<CheckedImportCallSite>,
    consumed_permits: Vec<PermitToken>,
    dispatched_events: BTreeSet<u64>,
    reached_services: BTreeSet<SwImportId>,
    checked_memory_accesses: usize,
    break_exits: Vec<Vec<FlowEnv>>,
}

impl<'a> CheckContext<'a> {
    fn fresh_value_id(&mut self) -> u64 {
        let id = self.next_value_id;
        self.next_value_id = self.next_value_id.saturating_add(1);
        id
    }

    fn fresh_permit_id(&mut self) -> u64 {
        let id = self.next_permit_id;
        self.next_permit_id = self.next_permit_id.saturating_add(1);
        id
    }

    fn fresh_call_site_id(&mut self) -> usize {
        let id = self.next_call_site_id;
        self.next_call_site_id = self.next_call_site_id.saturating_add(1);
        id
    }

    fn fresh_epoch(&mut self) -> u64 {
        let id = self.next_epoch;
        self.next_epoch = self.next_epoch.saturating_add(1);
        id
    }

    fn owns_protected_region(&self, authority_id: &str, region_id: &str) -> bool {
        match &self.owned_primitive_region {
            Some((owned_auth, owned_spec)) => {
                owned_auth == authority_id && owned_spec.region_id == region_id
            }
            None => false,
        }
    }

    fn bump_buffer_epoch(&mut self, env: &mut FlowEnv, base_id: u32) {
        let ep = self.fresh_epoch();
        env.buffer_epochs.insert(base_id, ep);
    }

    fn invalidate_mailbox_overlap(
        env: &mut FlowEnv,
        base_id: u32,
        write_lo: u128,
        write_hi: u128,
    ) {
        env.mailbox_permits.retain(|m| {
            if m.base_id != base_id {
                return true;
            }
            let m_lo = u128::from(m.byte_offset);
            let m_hi = m_lo.saturating_add(8u128);
            write_hi <= m_lo || m_hi <= write_lo
        });
        env.mailbox_word_ranges.retain(|&(b, off), _| {
            if b != base_id {
                return true;
            }
            let m_lo = u128::from(off);
            let m_hi = m_lo.saturating_add(8u128);
            write_hi <= m_lo || m_hi <= write_lo
        });
    }

    fn invalidate_all_mailbox_for_base(env: &mut FlowEnv, base_id: u32) {
        env.mailbox_permits.retain(|m| m.base_id != base_id);
        env.mailbox_word_ranges.retain(|&(b, _), _| b != base_id);
    }

    fn record_checked_access(&mut self) {
        self.checked_memory_accesses = self.checked_memory_accesses.saturating_add(1);
    }

    fn sync_permit_slot_flags(&self, env: &mut FlowEnv) {
        for slot in &mut env.slots {
            if let ValueProvenance::Permit {
                permit_id,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success,
            } = &mut slot.prov
            {
                *checked_success = matches!(
                    env.permit_states.get(permit_id),
                    Some(PermitLifecycle::CheckedLive(_))
                );
            }
        }
    }

    fn join_envs(&mut self, a: &FlowEnv, b: &FlowEnv) -> FlowEnv {
        let mut slots = Vec::with_capacity(a.slots.len());
        for (sa, sb) in a.slots.iter().zip(b.slots.iter()) {
            let prov = join_provenance(&sa.prov, &sb.prov);
            let value_id = if sa.value_id == sb.value_id {
                sa.value_id
            } else {
                self.fresh_value_id()
            };
            let status_of_permit = if sa.status_of_permit == sb.status_of_permit {
                sa.status_of_permit
            } else {
                None
            };
            let cond_fact = if sa.cond_fact == sb.cond_fact && sa.value_id == sb.value_id {
                sa.cond_fact.clone()
            } else {
                None
            };
            slots.push(SlotState {
                prov,
                value_id,
                status_of_permit,
                cond_fact,
            });
        }

        let all_pids: BTreeSet<u64> = a
            .permit_states
            .keys()
            .chain(b.permit_states.keys())
            .copied()
            .collect();
        let permit_states: BTreeMap<u64, PermitLifecycle> = all_pids
            .into_iter()
            .map(|pid| {
                let joined = match (a.permit_states.get(&pid), b.permit_states.get(&pid)) {
                    (Some(PermitLifecycle::Consumed), _) | (_, Some(PermitLifecycle::Consumed)) => {
                        PermitLifecycle::Consumed
                    }
                    (Some(PermitLifecycle::LockedByLoop), _)
                    | (_, Some(PermitLifecycle::LockedByLoop)) => PermitLifecycle::LockedByLoop,
                    (Some(PermitLifecycle::InvalidatedByFailure), _)
                    | (_, Some(PermitLifecycle::InvalidatedByFailure)) => {
                        PermitLifecycle::InvalidatedByFailure
                    }
                    (Some(PermitLifecycle::CheckedLive(ga)), Some(PermitLifecycle::CheckedLive(gb)))
                        if ga == gb =>
                    {
                        PermitLifecycle::CheckedLive(ga.clone())
                    }
                    (Some(PermitLifecycle::CheckedLive(ga)), Some(PermitLifecycle::CheckedLive(_))) => {
                        PermitLifecycle::CheckedLive(ga.clone())
                    }
                    _ => PermitLifecycle::Unchecked,
                };
                (pid, joined)
            })
            .collect();

        let all_bufs: BTreeSet<u32> = a
            .buffer_epochs
            .keys()
            .chain(b.buffer_epochs.keys())
            .copied()
            .collect();
        let buffer_epochs: BTreeMap<u32, u64> = all_bufs
            .into_iter()
            .filter_map(|bid| {
                let ea = a.buffer_epochs.get(&bid).copied();
                let eb = b.buffer_epochs.get(&bid).copied();
                if ea == eb {
                    ea.map(|ep| (bid, ep))
                } else {
                    Some((bid, self.fresh_epoch()))
                }
            })
            .collect();

        // Mailbox permit survives a join ONLY if present identically on both branches.
        let mailbox_permits: Vec<MailboxPermitEntry> = a
            .mailbox_permits
            .iter()
            .filter(|m| b.mailbox_permits.contains(m))
            .cloned()
            .collect();

        // Mailbox word static invariant survives a join ONLY if written on both branches.
        let mailbox_word_ranges: BTreeMap<(u32, u64), U64Range> = a
            .mailbox_word_ranges
            .iter()
            .filter_map(|(&key, &ra)| b.mailbox_word_ranges.get(&key).map(|&rb| (key, ra.join(rb))))
            .collect();

        let mut joined = FlowEnv {
            slots,
            permit_states,
            buffer_epochs,
            mailbox_permits,
            mailbox_word_ranges,
        };
        self.sync_permit_slot_flags(&mut joined);
        joined
    }

    fn check_stmt(&mut self, stmt: &StoreWorldStmt, env: &mut FlowEnv) -> Result<(), OsTypeError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                let vid = self.fresh_value_id();
                env.slots[*dst] = SlotState {
                    prov: ValueProvenance::Scalar {
                        range: U64Range::exact(*imm),
                    },
                    value_id: vid,
                    status_of_permit: None,
                    cond_fact: None,
                };
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                let cloned = env.slots[*src].clone();
                env.slots[*dst] = cloned;
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                self.check_binop(*op, *dst, *lhs, *rhs, env)
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            }
            | StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.check_load(*rc, *width, *dst, *base, *idx, env),
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => self.check_store(
                StoreOp {
                    rc: *rc,
                    width: *width,
                    is_be: false,
                    base: *base,
                    idx: *idx,
                    val: *val,
                },
                env,
            ),
            StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => self.check_store(
                StoreOp {
                    rc: *rc,
                    width: *width,
                    is_be: true,
                    base: *base,
                    idx: *idx,
                    val: *val,
                },
                env,
            ),
            StoreWorldStmt::Call {
                dst,
                callee_idx,
                callee_hash: _,
                args,
            } => self.check_builtin_call(*dst, *callee_idx, args, env),
            StoreWorldStmt::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => self.check_call_sw(*dst, *callee_idx, callee_hash, args, env),
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => self.check_if(*cond, then_body, else_body, env),
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => self.check_for_loop(*count_slot, *iter_slot, body, env),
            StoreWorldStmt::BreakIf { cond_slot } => {
                if is_pointer_prov(&env.slots[*cond_slot].prov) {
                    return Err(OsTypeError::ProvenanceViolation(format!(
                        "break_if condition slot {cond_slot} cannot be a pointer/opaque handle"
                    )));
                }
                let Some(top_breaks) = self.break_exits.last_mut() else {
                    return Err(OsTypeError::InvalidRoleRule(
                        "break_if encountered outside of a ForLoop".to_string(),
                    ));
                };
                top_breaks.push(env.clone());
                Ok(())
            }
            StoreWorldStmt::Pair(a, b) => {
                self.check_stmt(a, env)?;
                self.check_stmt(b, env)
            }
        }
    }

    fn check_binop(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let lhs_slot = env.slots[lhs].clone();
        let rhs_slot = env.slots[rhs].clone();

        // Check for pointer arithmetic first!
        if is_pointer_prov(&lhs_slot.prov) || is_pointer_prov(&rhs_slot.prov) {
            if op != ScalarBinOp::Add {
                return Err(OsTypeError::ProvenanceViolation(format!(
                    "non-Add binary operation {op:?} on pointer/opaque-handle provenance is forbidden"
                )));
            }
            let (ptr_prov, scalar_range) = match (&lhs_slot.prov, &rhs_slot.prov) {
                (p, ValueProvenance::Scalar { range }) if is_pointer_prov(p) => (p, *range),
                (ValueProvenance::Scalar { range }, p) if is_pointer_prov(p) => (p, *range),
                _ => {
                    return Err(OsTypeError::ProvenanceViolation(
                        "pointer-to-pointer or pointer-to-permit arithmetic is forbidden"
                            .to_string(),
                    ));
                }
            };
            let derived_prov = self.derive_ptr_add(ptr_prov, scalar_range)?;
            let vid = self.fresh_value_id();
            env.slots[dst] = SlotState {
                prov: derived_prov,
                value_id: vid,
                status_of_permit: None,
                cond_fact: None,
            };
            return Ok(());
        }

        // Non-pointer operands (Scalars and/or Permits). Any BinOp on a Permit produces a plain
        // Scalar (never forging a permit!) while recording sound branch CondFacts when comparing
        // a permit/status slot against a constant.
        let lhs_range = match &lhs_slot.prov {
            ValueProvenance::Scalar { range } => *range,
            ValueProvenance::Permit {
                permit_id: _,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => U64Range::TOP,
            ValueProvenance::ScratchPtr { .. }
            | ValueProvenance::ProtectedPtr { .. }
            | ValueProvenance::OpaqueHandle { .. }
            | ValueProvenance::WorldArenaPtr { .. } => {
                return Err(OsTypeError::ProvenanceViolation(
                    "pointer provenance cannot participate in scalar binary operation".to_string(),
                ));
            }
        };
        let rhs_range = match &rhs_slot.prov {
            ValueProvenance::Scalar { range } => *range,
            ValueProvenance::Permit {
                permit_id: _,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => U64Range::TOP,
            ValueProvenance::ScratchPtr { .. }
            | ValueProvenance::ProtectedPtr { .. }
            | ValueProvenance::OpaqueHandle { .. }
            | ValueProvenance::WorldArenaPtr { .. } => {
                return Err(OsTypeError::ProvenanceViolation(
                    "pointer provenance cannot participate in scalar binary operation".to_string(),
                ));
            }
        };

        let result_range = U64Range::eval_binop(op, lhs_range, rhs_range);
        let cond_fact = self.compute_cond_fact(op, lhs, &lhs_slot, rhs, &rhs_slot);
        let vid = self.fresh_value_id();
        env.slots[dst] = SlotState {
            prov: ValueProvenance::Scalar {
                range: result_range,
            },
            value_id: vid,
            status_of_permit: None,
            cond_fact,
        };
        Ok(())
    }

    fn derive_ptr_add(
        &self,
        ptr: &ValueProvenance,
        delta: U64Range,
    ) -> Result<ValueProvenance, OsTypeError> {
        match ptr {
            ValueProvenance::OpaqueHandle {
                base_id: _,
                region_id,
                authority_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            } => {
                Err(OsTypeError::ProvenanceViolation(format!(
                    "pointer arithmetic on opaque protected-region handle `{region_id}` is forbidden"
                )))
            }
            ValueProvenance::ScratchPtr {
                base_id,
                writable,
                slice_start,
                slice_end,
                offset_range,
            } => {
                let new_lo = (u128::from(offset_range.lo)).saturating_add(u128::from(delta.lo));
                let new_hi = (u128::from(offset_range.hi)).saturating_add(u128::from(delta.hi));
                let (Ok(lo64), Ok(hi64)) = (u64::try_from(new_lo), u64::try_from(new_hi)) else {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "ScratchPtr addition [{new_lo}..={new_hi}] wraps u64 or exceeds slice end {slice_end}"
                    )));
                };
                if hi64 > *slice_end {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "ScratchPtr addition [{new_lo}..={new_hi}] wraps u64 or exceeds slice end {slice_end}"
                    )));
                }
                Ok(ValueProvenance::ScratchPtr {
                    base_id: *base_id,
                    writable: *writable,
                    slice_start: *slice_start,
                    slice_end: *slice_end,
                    offset_range: U64Range { lo: lo64, hi: hi64 },
                })
            }
            ValueProvenance::ProtectedPtr {
                base_id,
                region_id,
                authority_id,
                writable,
                slice_start,
                slice_end,
                offset_range,
            } => {
                if !self.owns_protected_region(authority_id, region_id) {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "node is not authorized to derive offset inside protected region `{region_id}`"
                    )));
                }
                let new_lo = (u128::from(offset_range.lo)).saturating_add(u128::from(delta.lo));
                let new_hi = (u128::from(offset_range.hi)).saturating_add(u128::from(delta.hi));
                let (Ok(lo64), Ok(hi64)) = (u64::try_from(new_lo), u64::try_from(new_hi)) else {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "ProtectedPtr `{region_id}` addition [{new_lo}..={new_hi}] wraps u64 or exceeds slice end {slice_end}"
                    )));
                };
                if hi64 > *slice_end {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "ProtectedPtr `{region_id}` addition [{new_lo}..={new_hi}] wraps u64 or exceeds slice end {slice_end}"
                    )));
                }
                Ok(ValueProvenance::ProtectedPtr {
                    base_id: *base_id,
                    region_id: region_id.clone(),
                    authority_id: authority_id.clone(),
                    writable: *writable,
                    slice_start: *slice_start,
                    slice_end: *slice_end,
                    offset_range: U64Range { lo: lo64, hi: hi64 },
                })
            }
            ValueProvenance::WorldArenaPtr {
                base_id,
                arena_len,
                offset_range,
            } => {
                let new_lo = (u128::from(offset_range.lo)).saturating_add(u128::from(delta.lo));
                let new_hi = (u128::from(offset_range.hi)).saturating_add(u128::from(delta.hi));
                let (Ok(lo64), Ok(hi64)) = (u64::try_from(new_lo), u64::try_from(new_hi)) else {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "WorldArenaPtr addition [{new_lo}..={new_hi}] wraps u64 or exceeds arena length {arena_len}"
                    )));
                };
                if hi64 > *arena_len {
                    return Err(OsTypeError::OffsetWrapOrOob(format!(
                        "WorldArenaPtr addition [{new_lo}..={new_hi}] wraps u64 or exceeds arena length {arena_len}"
                    )));
                }
                if let Some(layout) = self.world_arenas.get(base_id) {
                    // Check if the derived pointer lands cleanly inside one declared subregion!
                    for sub in &layout.subregions {
                        let sub_end = sub.start_offset.saturating_add(sub.len_bytes);
                        if lo64 >= sub.start_offset && hi64 < sub_end {
                            return match &sub.kind {
                                ArenaSubregionKind::Scratch { writable } => {
                                    Ok(ValueProvenance::ScratchPtr {
                                        base_id: *base_id,
                                        writable: *writable,
                                        slice_start: sub.start_offset,
                                        slice_end: sub_end,
                                        offset_range: U64Range { lo: lo64, hi: hi64 },
                                    })
                                }
                                ArenaSubregionKind::Protected(spec) => {
                                    if self.owns_protected_region(&spec.authority_id, &spec.region_id) {
                                        Ok(ValueProvenance::ProtectedPtr {
                                            base_id: *base_id,
                                            region_id: spec.region_id.clone(),
                                            authority_id: spec.authority_id.clone(),
                                            writable: spec.writable,
                                            slice_start: sub.start_offset,
                                            slice_end: sub_end,
                                            offset_range: U64Range { lo: lo64, hi: hi64 },
                                        })
                                    } else {
                                        // Composites/Roots slicing a protected arena subregion MUST
                                        // slice at the exact subregion base (`lo64 == hi64 == start_offset`)
                                        // and receive an OpaqueHandle (cannot offset inside it!).
                                        if lo64 != sub.start_offset || hi64 != sub.start_offset {
                                            return Err(OsTypeError::ProvenanceViolation(format!(
                                                "non-owning node cannot form interior pointer [{lo64}..={hi64}] into protected subregion `{}` (base={})",
                                                spec.region_id, sub.start_offset
                                            )));
                                        }
                                        Ok(ValueProvenance::OpaqueHandle {
                                            base_id: *base_id,
                                            region_id: spec.region_id.clone(),
                                            authority_id: spec.authority_id.clone(),
                                            writable: spec.writable,
                                            slice_start: sub.start_offset,
                                            slice_end: sub_end,
                                            offset_range: U64Range::exact(sub.start_offset),
                                        })
                                    }
                                }
                            };
                        }
                    }
                }
                Ok(ValueProvenance::WorldArenaPtr {
                    base_id: *base_id,
                    arena_len: *arena_len,
                    offset_range: U64Range { lo: lo64, hi: hi64 },
                })
            }
            ValueProvenance::Scalar { range: _ }
            | ValueProvenance::Permit {
                permit_id: _,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => Err(OsTypeError::ProvenanceViolation(
                "expected pointer provenance in derive_ptr_add".to_string(),
            )),
        }
    }

    fn permit_id_of_slot(slot: &SlotState) -> Option<u64> {
        match &slot.prov {
            ValueProvenance::Permit {
                permit_id,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => Some(*permit_id),
            ValueProvenance::Scalar { range: _ } => slot.status_of_permit,
            ValueProvenance::ScratchPtr {
                base_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            }
            | ValueProvenance::WorldArenaPtr {
                base_id: _,
                arena_len: _,
                offset_range: _,
            }
            | ValueProvenance::ProtectedPtr {
                base_id: _,
                region_id: _,
                authority_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            }
            | ValueProvenance::OpaqueHandle {
                base_id: _,
                region_id: _,
                authority_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            } => None,
        }
    }

    fn compute_cond_fact(
        &self,
        op: ScalarBinOp,
        lhs_idx: usize,
        lhs: &SlotState,
        rhs_idx: usize,
        rhs: &SlotState,
    ) -> Option<CondFact> {
        // 1. Conjunction of two boolean comparisons (`i64.and %a, %b`).
        if op == ScalarBinOp::Band {
            if let (Some(fa), Some(fb)) = (&lhs.cond_fact, &rhs.cond_fact) {
                if fa.is_bool_01 && fb.is_bool_01 {
                    let mut combined = CondFact::empty();
                    combined.is_bool_01 = true;
                    combined.then_permit.extend(fa.then_permit.iter().cloned());
                    combined.then_permit.extend(fb.then_permit.iter().cloned());
                    combined.then_scalar.extend(fa.then_scalar.iter().cloned());
                    combined.then_scalar.extend(fb.then_scalar.iter().cloned());
                    combined.then_events.extend(fa.then_events.iter().copied());
                    combined.then_events.extend(fb.then_events.iter().copied());
                    return Some(combined);
                }
            }
            return None;
        }

        let is_cmp = matches!(
            op,
            ScalarBinOp::Eq
                | ScalarBinOp::Ne
                | ScalarBinOp::Ult
                | ScalarBinOp::Ule
                | ScalarBinOp::Slt
                | ScalarBinOp::Sle
        );
        if !is_cmp {
            return None;
        }

        let mut fact = CondFact::empty();
        fact.is_bool_01 = true;

        let lhs_const = match &lhs.prov {
            ValueProvenance::Scalar { range } => range.as_exact(),
            ValueProvenance::ScratchPtr { .. }
            | ValueProvenance::ProtectedPtr { .. }
            | ValueProvenance::OpaqueHandle { .. }
            | ValueProvenance::WorldArenaPtr { .. }
            | ValueProvenance::Permit { .. } => None,
        };
        let rhs_const = match &rhs.prov {
            ValueProvenance::Scalar { range } => range.as_exact(),
            ValueProvenance::ScratchPtr { .. }
            | ValueProvenance::ProtectedPtr { .. }
            | ValueProvenance::OpaqueHandle { .. }
            | ValueProvenance::WorldArenaPtr { .. }
            | ValueProvenance::Permit { .. } => None,
        };

        // 2. Permit/status comparison against 0!
        if let (Some(pid), Some(0)) = (Self::permit_id_of_slot(lhs), rhs_const) {
            if let Some(meta) = self.permit_meta.get(&pid) {
                add_permit_cmp_effects(op, false, pid, meta.success_pred, &mut fact);
            }
        } else if let (Some(0), Some(pid)) = (lhs_const, Self::permit_id_of_slot(rhs)) {
            if let Some(meta) = self.permit_meta.get(&pid) {
                add_permit_cmp_effects(op, true, pid, meta.success_pred, &mut fact);
            }
        }

        // 3. Root event dispatch match (`i64.eq %event_arg, event_id`).
        if let Some((ev_arg_idx, _)) = &self.event_dispatch {
            if op == ScalarBinOp::Eq {
                if lhs_idx == *ev_arg_idx {
                    if let Some(ev_id) = rhs_const {
                        fact.then_events.push(ev_id);
                    }
                } else if rhs_idx == *ev_arg_idx {
                    if let Some(ev_id) = lhs_const {
                        fact.then_events.push(ev_id);
                    }
                }
            }
        }

        // 4. Scalar interval refinements (`ult`, `ule`, `eq`).
        if let (ValueProvenance::Scalar { range: lr }, Some(c)) = (&lhs.prov, rhs_const) {
            match op {
                ScalarBinOp::Ult => {
                    if c > 0 {
                        if let Some(r) = lr.intersect(U64Range { lo: 0, hi: c.saturating_sub(1) }) {
                            fact.then_scalar.push(ScalarRefine {
                                slot: lhs_idx,
                                expected_value_id: lhs.value_id,
                                range: r,
                            });
                        }
                    }
                    if let Some(r) = lr.intersect(U64Range {
                        lo: c,
                        hi: u64::MAX,
                    }) {
                        fact.else_scalar.push(ScalarRefine {
                            slot: lhs_idx,
                            expected_value_id: lhs.value_id,
                            range: r,
                        });
                    }
                }
                ScalarBinOp::Ule => {
                    if let Some(r) = lr.intersect(U64Range { lo: 0, hi: c }) {
                        fact.then_scalar.push(ScalarRefine {
                            slot: lhs_idx,
                            expected_value_id: lhs.value_id,
                            range: r,
                        });
                    }
                }
                ScalarBinOp::Eq => {
                    if let Some(r) = lr.intersect(U64Range::exact(c)) {
                        fact.then_scalar.push(ScalarRefine {
                            slot: lhs_idx,
                            expected_value_id: lhs.value_id,
                            range: r,
                        });
                    }
                }
                _ => {}
            }
        } else if let (Some(c), ValueProvenance::Scalar { range: rr }) = (lhs_const, &rhs.prov) {
            match op {
                ScalarBinOp::Ult => {
                    // c < rhs  =>  else has rhs <= c
                    if let Some(r) = rr.intersect(U64Range { lo: 0, hi: c }) {
                        fact.else_scalar.push(ScalarRefine {
                            slot: rhs_idx,
                            expected_value_id: rhs.value_id,
                            range: r,
                        });
                    }
                }
                ScalarBinOp::Ule if c > 0 => {
                    // c <= rhs => else has rhs < c
                    if let Some(r) = rr.intersect(U64Range { lo: 0, hi: c.saturating_sub(1) }) {
                        fact.else_scalar.push(ScalarRefine {
                            slot: rhs_idx,
                            expected_value_id: rhs.value_id,
                            range: r,
                        });
                    }
                }
                ScalarBinOp::Eq => {
                    if let Some(r) = rr.intersect(U64Range::exact(c)) {
                        fact.then_scalar.push(ScalarRefine {
                            slot: rhs_idx,
                            expected_value_id: rhs.value_id,
                            range: r,
                        });
                    }
                }
                _ => {}
            }
        }

        Some(fact)
    }

    fn check_mem_access(
        &mut self,
        rc: MemRegionClass,
        width_bytes: u64,
        base_slot: usize,
        idx_slot: usize,
        is_write: bool,
        env: &FlowEnv,
    ) -> Result<(u32, u128, u128), OsTypeError> {
        if rc == MemRegionClass::MmioVolatile && !self.allows_mmio_volatile {
            return Err(OsTypeError::ProtectedRegionAccessForbidden(
                "direct MmioVolatile load/store is forbidden for this OS node role".to_string(),
            ));
        }
        let idx_range = match &env.slots[idx_slot].prov {
            ValueProvenance::Scalar { range } => *range,
            other => {
                return Err(OsTypeError::ProvenanceViolation(format!(
                    "memory index slot {idx_slot} must be Scalar, found {other:?}"
                )));
            }
        };

        let base_prov = &env.slots[base_slot].prov;
        match base_prov {
            ValueProvenance::Scalar { range: _ }
            | ValueProvenance::Permit {
                permit_id: _,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => {
                Err(OsTypeError::ProvenanceViolation(format!(
                    "memory base slot {base_slot} is non-pointer ({base_prov:?}); integer/permit-to-pointer cast is forbidden"
                )))
            }
            ValueProvenance::OpaqueHandle {
                base_id: _,
                region_id,
                authority_id,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            } => Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                "direct {} of opaque protected region `{region_id}` (authority `{authority_id}`) is forbidden",
                if is_write { "store" } else { "load" }
            ))),
            ValueProvenance::ProtectedPtr {
                base_id,
                region_id,
                authority_id,
                writable,
                slice_start,
                slice_end,
                offset_range,
            } => {
                if !self.owns_protected_region(authority_id, region_id) {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "node does not hold exclusive access capability for protected region `{region_id}` (authority `{authority_id}`)"
                    )));
                }
                if is_write && !*writable {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "write to read-only protected region `{region_id}` is forbidden"
                    )));
                }
                let (lo, hi) = check_math_bounds(
                    *offset_range,
                    idx_range,
                    width_bytes,
                    *slice_start,
                    *slice_end,
                    region_id,
                )?;
                self.record_checked_access();
                Ok((*base_id, lo, hi))
            }
            ValueProvenance::ScratchPtr {
                base_id,
                writable,
                slice_start,
                slice_end,
                offset_range,
            } => {
                if is_write && !*writable {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "write to read-only scratch buffer (base_id={base_id}) is forbidden"
                    )));
                }
                let (lo, hi) = check_math_bounds(
                    *offset_range,
                    idx_range,
                    width_bytes,
                    *slice_start,
                    *slice_end,
                    "scratch",
                )?;
                self.record_checked_access();
                Ok((*base_id, lo, hi))
            }
            ValueProvenance::WorldArenaPtr {
                base_id,
                arena_len,
                offset_range,
            } => {
                let (lo, hi) = check_math_bounds(
                    *offset_range,
                    idx_range,
                    width_bytes,
                    0,
                    *arena_len,
                    "world_arena",
                )?;
                if let Some(layout) = self.world_arenas.get(base_id) {
                    for sub in &layout.subregions {
                        let sub_lo = u128::from(sub.start_offset);
                        let sub_hi = sub_lo.saturating_add(u128::from(sub.len_bytes));
                        let overlaps = !(hi <= sub_lo || sub_hi <= lo);
                        if !overlaps {
                            continue;
                        }
                        match &sub.kind {
                            ArenaSubregionKind::Protected(spec) => {
                                if !self.owns_protected_region(&spec.authority_id, &spec.region_id) {
                                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                                        "direct {} at world_arena[{lo}..{hi}) overlaps protected region `{}` [{sub_lo}..{sub_hi}) owned by `{}`",
                                        if is_write { "store" } else { "load" },
                                        spec.region_id,
                                        spec.authority_id
                                    )));
                                }
                                if is_write && !spec.writable {
                                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                                        "write to read-only protected region `{}` is forbidden",
                                        spec.region_id
                                    )));
                                }
                            }
                            ArenaSubregionKind::Scratch { writable } => {
                                if is_write && !*writable {
                                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                                        "write at world_arena[{lo}..{hi}) overlaps read-only scratch subregion [{sub_lo}..{sub_hi})"
                                    )));
                                }
                            }
                        }
                    }
                }
                self.record_checked_access();
                Ok((*base_id, lo, hi))
            }
        }
    }

    fn check_load(
        &mut self,
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let width_bytes = width.byte_len() as u64;
        let (base_id, lo, hi) = self.check_mem_access(rc, width_bytes, base, idx, false, env)?;

        // Check whether this exact 8-byte aligned load from a ScratchPtr materializes a live
        // mailbox permit produced by an authority call!
        let mut materialized_permit: Option<ValueProvenance> = None;
        if width == LoadWidth::U64 && lo.saturating_add(8) == hi {
            if let Some(mb) = env
                .mailbox_permits
                .iter()
                .find(|m| m.base_id == base_id && u128::from(m.byte_offset) == lo)
            {
                if let Some(meta) = self.permit_meta.get(&mb.permit_id) {
                    let checked_success = matches!(
                        env.permit_states.get(&mb.permit_id),
                        Some(PermitLifecycle::CheckedLive(_))
                    );
                    materialized_permit = Some(ValueProvenance::Permit {
                        permit_id: mb.permit_id,
                        kind: meta.kind.clone(),
                        authority_import_id: meta.authority_import_id,
                        authority_id: meta.authority_id.clone(),
                        source_call_site: meta.source_call_site,
                        checked_success,
                    });
                }
            }
        }

        let max_val = match width {
            LoadWidth::U8 => u64::from(u8::MAX),
            LoadWidth::U16 => u64::from(u16::MAX),
            LoadWidth::U32 => u64::from(u32::MAX),
            LoadWidth::U64 => u64::MAX,
        };
        let vid = self.fresh_value_id();
        env.slots[dst] = SlotState {
            prov: materialized_permit.unwrap_or(ValueProvenance::Scalar {
                range: U64Range { lo: 0, hi: max_val },
            }),
            value_id: vid,
            status_of_permit: None,
            cond_fact: None,
        };
        Ok(())
    }

    fn check_store(&mut self, op: StoreOp, env: &mut FlowEnv) -> Result<(), OsTypeError> {
        let StoreOp {
            rc,
            width,
            is_be,
            base,
            idx,
            val,
        } = op;
        // POD-only store invariant (`AGENTS.md §2 #4`): NEVER store raw pointers, opaque handles,
        // or affine permits into memory!
        let scalar_range = match env.slots[val].prov {
            ValueProvenance::Scalar { range } => range,
            ref other => {
                return Err(OsTypeError::ProvenanceViolation(format!(
                    "POD-only store invariant violated: storing non-Scalar provenance ({other:?}) into memory is forbidden"
                )));
            }
        };
        let width_bytes = width.byte_len() as u64;
        let (base_id, lo, hi) = self.check_mem_access(rc, width_bytes, base, idx, true, env)?;
        self.bump_buffer_epoch(env, base_id);
        Self::invalidate_mailbox_overlap(env, base_id, lo, hi);
        if !is_be && width == StoreWidth::U64 && lo.saturating_add(8) == hi {
            if let Ok(lo64) = u64::try_from(lo) {
                env.mailbox_word_ranges
                    .insert((base_id, lo64), scalar_range);
            }
        }
        Ok(())
    }

    fn check_builtin_call(
        &mut self,
        dst: usize,
        callee_idx: usize,
        args: &[usize],
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        if !self.role.allow_pure_builtins {
            return Err(OsTypeError::UnsupportedBuiltinEscape(format!(
                "builtin call (callee_idx={callee_idx}) is forbidden for node `{}`",
                self.role.node_name
            )));
        }
        let resolved: &ResolvedCallee = self
            .ast
            .callees()
            .iter()
            .find(|c| c.callee_idx == callee_idx)
            .ok_or_else(|| {
                OsTypeError::UnsupportedBuiltinEscape(format!(
                    "unknown builtin callee_idx {callee_idx}"
                ))
            })?;
        let CalleeOrigin::Builtin { kind } = resolved.origin else {
            return Err(OsTypeError::UnsupportedBuiltinEscape(format!(
                "non-builtin callee `{}` in builtin call table",
                resolved.canonical_name
            )));
        };

        // Builtins may ONLY touch ScratchPtr arguments (NEVER OpaqueHandle, ProtectedPtr, or Permit!).
        let mut views: Vec<(usize, u32, bool, u128, u128)> = Vec::with_capacity(args.len());
        for (i, &slot) in args.iter().enumerate() {
            match &env.slots[slot].prov {
                ValueProvenance::OpaqueHandle {
                    base_id: _,
                    region_id,
                    authority_id: _,
                    writable: _,
                    slice_start: _,
                    slice_end: _,
                    offset_range: _,
                }
                | ValueProvenance::ProtectedPtr {
                    base_id: _,
                    region_id,
                    authority_id: _,
                    writable: _,
                    slice_start: _,
                    slice_end: _,
                    offset_range: _,
                } => {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "passing protected region `{region_id}` to builtin `{}` is forbidden",
                        resolved.canonical_name
                    )));
                }
                ValueProvenance::Permit {
                    permit_id: _,
                    kind: _,
                    authority_import_id: _,
                    authority_id: _,
                    source_call_site: _,
                    checked_success: _,
                } => {
                    return Err(OsTypeError::ProvenanceViolation(format!(
                        "passing affine permit to builtin `{}` is forbidden",
                        resolved.canonical_name
                    )));
                }
                ValueProvenance::WorldArenaPtr {
                    base_id: _,
                    arena_len: _,
                    offset_range: _,
                } => {
                    return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                        "passing whole WorldArena pointer to builtin `{}` is forbidden",
                        resolved.canonical_name
                    )));
                }
                ValueProvenance::ScratchPtr {
                    base_id,
                    writable,
                    slice_start: _,
                    slice_end,
                    offset_range,
                } => {
                    let is_mut_arg = matches!(
                        (kind, i),
                        (
                            BuiltinCalleeKind::RespIndexLfAvx512
                                | BuiltinCalleeKind::K1BaseScalar
                                | BuiltinCalleeKind::K1FastBitmask
                                | BuiltinCalleeKind::K1Avx2Lut,
                            1
                        )
                    );
                    if is_mut_arg && !*writable {
                        return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                            "builtin `{}` requires writable arg {i}",
                            resolved.canonical_name
                        )));
                    }
                    views.push((
                        i,
                        *base_id,
                        is_mut_arg,
                        u128::from(offset_range.lo),
                        u128::from(*slice_end),
                    ));
                }
                ValueProvenance::Scalar { range: _ } => {}
            }
        }
        check_pairwise_view_disjointness(&views, &resolved.canonical_name)?;
        for &(_, base_id, is_mut, _, _) in &views {
            if is_mut {
                self.bump_buffer_epoch(env, base_id);
                Self::invalidate_all_mailbox_for_base(env, base_id);
            }
        }
        let vid = self.fresh_value_id();
        env.slots[dst] = SlotState {
            prov: ValueProvenance::Scalar {
                range: U64Range::TOP,
            },
            value_id: vid,
            status_of_permit: None,
            cond_fact: None,
        };
        Ok(())
    }

    fn check_call_sw(
        &mut self,
        dst: usize,
        callee_idx: usize,
        callee_hash: &Blake3Hex,
        args: &[usize],
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let entry = self.imports.resolve_selector(callee_hash.as_str())?;
        let resolved_imp = self
            .ast
            .sw_imports()
            .iter()
            .find(|imp| imp.callee_idx == callee_idx)
            .ok_or_else(|| {
                OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                    "CallSW callee_idx {callee_idx} missing from v2 sw_imports table"
                ))
            })?;
        if resolved_imp.import_id_hex != *callee_hash {
            return Err(OsTypeError::AmbiguousOrInvalidImportSelector(format!(
                "CallSW callee_hash `{callee_hash}` disagrees with sw_imports[{callee_idx}] `{}`",
                resolved_imp.import_id_hex
            )));
        }
        let import_id = entry.import_id();
        if !self.allowed_imports.contains(&import_id) {
            return Err(OsTypeError::UnauthorizedImport(format!(
                "node `{}` is not permitted to invoke import `{}` (`{import_id}`)",
                self.role.node_name,
                entry.diagnostic_label()
            )));
        }
        let contract = entry.contract();
        if args.len() != contract.arity {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "CallSW to `{}` passes {} args, portable contract expects {}",
                entry.diagnostic_label(),
                args.len(),
                contract.arity
            )));
        }

        let call_site_id = self.fresh_call_site_id();
        self.resolved_imports.push(CheckedImportCallSite {
            call_site_id,
            callee_idx,
            import_id,
            diagnostic_label: entry.diagnostic_label().to_string(),
        });
        self.reached_services.insert(import_id);

        // 1. Validate every argument's provenance, region ownership, bounds (before wrap!), and
        //    collect buffer views for pairwise disjoint writable borrow checking.
        let mut views: Vec<(usize, u32, bool, u128, u128)> = Vec::with_capacity(args.len());
        for (i, (&arg_slot, param_kind)) in
            args.iter().zip(contract.param_kinds.iter()).enumerate()
        {
            let prov = &env.slots[arg_slot].prov;
            match param_kind {
                ParamContractKind::Scalar => match prov {
                    ValueProvenance::Scalar { range: _ } => {}
                    other => {
                        return Err(OsTypeError::ProvenanceViolation(format!(
                            "CallSW `{}` arg {i} expects Scalar, found {other:?}",
                            entry.diagnostic_label()
                        )));
                    }
                },
                ParamContractKind::ReadableBuffer { byte_len } => {
                    let (base_id, lo, hi) =
                        extract_buffer_call_view(prov, *byte_len, false, entry.diagnostic_label(), i)?;
                    views.push((i, base_id, false, lo, hi));
                }
                ParamContractKind::WritableBuffer { byte_len } => {
                    let (base_id, lo, hi) =
                        extract_buffer_call_view(prov, *byte_len, true, entry.diagnostic_label(), i)?;
                    views.push((i, base_id, true, lo, hi));
                }
                ParamContractKind::ProtectedRegion(req_spec) => match prov {
                    ValueProvenance::OpaqueHandle {
                        base_id,
                        region_id,
                        authority_id,
                        writable,
                        slice_start,
                        slice_end,
                        offset_range,
                    }
                    | ValueProvenance::ProtectedPtr {
                        base_id,
                        region_id,
                        authority_id,
                        writable,
                        slice_start,
                        slice_end,
                        offset_range,
                    } => {
                        if region_id != &req_spec.region_id
                            || authority_id != &req_spec.authority_id
                        {
                            return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                                "CallSW `{}` arg {i} requires protected region `{}` (authority `{}`), got `{region_id}` (authority `{authority_id}`)",
                                entry.diagnostic_label(),
                                req_spec.region_id,
                                req_spec.authority_id
                            )));
                        }
                        if req_spec.writable && !*writable {
                            return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                                "CallSW `{}` arg {i} requires writable protected region `{}`",
                                entry.diagnostic_label(),
                                req_spec.region_id
                            )));
                        }
                        if offset_range.lo != *slice_start || offset_range.hi != *slice_start {
                            return Err(OsTypeError::ProvenanceViolation(format!(
                                "CallSW `{}` arg {i} must pass protected region `{}` at its base offset",
                                entry.diagnostic_label(),
                                req_spec.region_id
                            )));
                        }
                        let view_lo = u128::from(*slice_start);
                        let view_hi = view_lo.saturating_add(u128::from(req_spec.byte_len));
                        if view_hi > u128::from(*slice_end) || view_hi > u128::from(u64::MAX) {
                            return Err(OsTypeError::OffsetWrapOrOob(format!(
                                "CallSW `{}` arg {i} protected region `{}` size {} exceeds slice [{slice_start}..{slice_end})",
                                entry.diagnostic_label(),
                                req_spec.region_id,
                                req_spec.byte_len
                            )));
                        }
                        views.push((i, *base_id, req_spec.writable, view_lo, view_hi));
                    }
                    other => {
                        return Err(OsTypeError::ProvenanceViolation(format!(
                            "CallSW `{}` arg {i} requires ProtectedRegion `{}` handle, got {other:?}",
                            entry.diagnostic_label(),
                            req_spec.region_id
                        )));
                    }
                },
                ParamContractKind::AffinePermit { kind: _ } => {
                    // Validated in step 3 below via `contract.consumes_permit` so forged/unchecked/reused
                    // permits produce exact E_OS_FORGED_PERMIT / E_OS_UNCHECKED_PERMIT_USE /
                    // E_OS_AFFINE_PERMIT_REUSED codes!
                }
            }
        }

        // 2. Pairwise disjoint writable-borrow check across all pointer arguments!
        check_pairwise_view_disjointness(&views, entry.diagnostic_label())?;

        // 3. Protected sink affine permit consumption check!
        if let Some(cons_spec) = &contract.consumes_permit {
            self.consume_permit_at_sink(
                import_id,
                entry.diagnostic_label(),
                call_site_id,
                args,
                cons_spec,
                env,
            )?;
        }

        // 3b. Evaluate operation-specific & static mailbox permit production guards on the
        //     PRE-CALL environment (BEFORE step 4 invalidates writable buffer mailbox words!).
        //     If a guard does NOT hold (e.g., op = MINT/ATTENUATE/REVOKE or non-constant op, or
        //     wrong/missing mailbox scheme/rights), this call executes normally as a plain Scalar
        //     and produces NO affine permit!
        let permit_guards_satisfied = match &contract.produces_permit {
            PermitProductionSpec::None => false,
            PermitProductionSpec::ReturnValue {
                authority_id: _,
                permit_kind: _,
                success_pred: _,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices: _,
            }
            | PermitProductionSpec::ReturnAndMailboxWord {
                authority_id: _,
                permit_kind: _,
                success_pred: _,
                io_arg_idx: _,
                byte_offset: _,
                required_op_const,
                required_mailbox_consts,
                bound_request_arg_indices: _,
            } => check_permit_production_guards(
                args,
                *required_op_const,
                required_mailbox_consts,
                env,
            ),
        };

        // 4. Mutate buffer epochs & invalidate overwritten mailbox permits for writable args.
        for &(_, base_id, is_writable, lo, hi) in &views {
            if is_writable {
                self.bump_buffer_epoch(env, base_id);
                Self::invalidate_mailbox_overlap(env, base_id, lo, hi);
            }
        }

        // 5. Capture post-call request bindings so any subsequent mutation by the caller before
        //    the protected sink commit is caught fail-closed as E_OS_PERMIT_REQUEST_MISMATCH!
        let captured_request_bindings = if permit_guards_satisfied {
            match &contract.produces_permit {
                PermitProductionSpec::None => Vec::new(),
                PermitProductionSpec::ReturnValue {
                    authority_id: _,
                    permit_kind: _,
                    success_pred: _,
                    required_op_const: _,
                    required_mailbox_consts: _,
                    bound_request_arg_indices,
                }
                | PermitProductionSpec::ReturnAndMailboxWord {
                    authority_id: _,
                    permit_kind: _,
                    success_pred: _,
                    io_arg_idx: _,
                    byte_offset: _,
                    required_op_const: _,
                    required_mailbox_consts: _,
                    bound_request_arg_indices,
                } => capture_request_bindings(args, bound_request_arg_indices, env),
            }
        } else {
            Vec::new()
        };

        // 6. Produce return provenance (plain Scalar or fresh unchecked Affine Permit!).
        let vid = self.fresh_value_id();
        if !permit_guards_satisfied {
            env.slots[dst] = SlotState {
                prov: ValueProvenance::Scalar {
                    range: U64Range::TOP,
                },
                value_id: vid,
                status_of_permit: None,
                cond_fact: None,
            };
            return Ok(());
        }
        match &contract.produces_permit {
            PermitProductionSpec::None => {
                env.slots[dst] = SlotState {
                    prov: ValueProvenance::Scalar {
                        range: U64Range::TOP,
                    },
                    value_id: vid,
                    status_of_permit: None,
                    cond_fact: None,
                };
            }
            PermitProductionSpec::ReturnValue {
                authority_id,
                permit_kind,
                success_pred,
                required_op_const: _,
                required_mailbox_consts: _,
                bound_request_arg_indices: _,
            } => {
                let pid = self.fresh_permit_id();
                self.permit_meta.insert(
                    pid,
                    PermitMetadata {
                        kind: permit_kind.clone(),
                        authority_id: authority_id.clone(),
                        authority_import_id: import_id,
                        source_call_site: call_site_id,
                        success_pred: *success_pred,
                        bound_requests: captured_request_bindings,
                    },
                );
                env.permit_states.insert(pid, PermitLifecycle::Unchecked);
                env.slots[dst] = SlotState {
                    prov: ValueProvenance::Permit {
                        permit_id: pid,
                        kind: permit_kind.clone(),
                        authority_import_id: import_id,
                        authority_id: authority_id.clone(),
                        source_call_site: call_site_id,
                        checked_success: false,
                    },
                    value_id: vid,
                    status_of_permit: Some(pid),
                    cond_fact: None,
                };
            }
            PermitProductionSpec::ReturnAndMailboxWord {
                authority_id,
                permit_kind,
                success_pred,
                io_arg_idx,
                byte_offset,
                required_op_const: _,
                required_mailbox_consts: _,
                bound_request_arg_indices: _,
            } => {
                let io_slot = args[*io_arg_idx];
                let (io_base_id, abs_off) = match &env.slots[io_slot].prov {
                    ValueProvenance::ScratchPtr {
                        base_id,
                        writable: _,
                        slice_start: _,
                        slice_end: _,
                        offset_range,
                    } => {
                        let Some(exact_off) = offset_range.as_exact() else {
                            return Err(OsTypeError::ProvenanceViolation(format!(
                                "mailbox authority `{}` requires constant-offset ScratchPtr for io arg {io_arg_idx}",
                                entry.diagnostic_label()
                            )));
                        };
                        let abs = exact_off.checked_add(*byte_offset).ok_or_else(|| {
                            OsTypeError::OffsetWrapOrOob(
                                "mailbox permit offset overflow".to_string(),
                            )
                        })?;
                        (*base_id, abs)
                    }
                    other => {
                        return Err(OsTypeError::ProvenanceViolation(format!(
                            "mailbox authority `{}` expects ScratchPtr io arg {io_arg_idx}, found {other:?}",
                            entry.diagnostic_label()
                        )));
                    }
                };
                let pid = self.fresh_permit_id();
                self.permit_meta.insert(
                    pid,
                    PermitMetadata {
                        kind: permit_kind.clone(),
                        authority_id: authority_id.clone(),
                        authority_import_id: import_id,
                        source_call_site: call_site_id,
                        success_pred: *success_pred,
                        bound_requests: captured_request_bindings,
                    },
                );
                env.permit_states.insert(pid, PermitLifecycle::Unchecked);
                env.mailbox_permits.push(MailboxPermitEntry {
                    permit_id: pid,
                    base_id: io_base_id,
                    byte_offset: abs_off,
                });
                env.slots[dst] = SlotState {
                    prov: ValueProvenance::Scalar {
                        range: U64Range::TOP,
                    },
                    value_id: vid,
                    status_of_permit: Some(pid),
                    cond_fact: None,
                };
            }
        }
        Ok(())
    }

    fn consume_permit_at_sink(
        &mut self,
        sink_import_id: SwImportId,
        sink_label: &str,
        consumer_sink_site: usize,
        args: &[usize],
        spec: &PermitConsumptionSpec,
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let permit_slot = args[spec.permit_arg_idx];
        let (permit_id, kind, authority_import_id, authority_id, producer_call_site) =
            match &env.slots[permit_slot].prov {
                ValueProvenance::Permit {
                    permit_id,
                    kind,
                    authority_import_id,
                    authority_id,
                    source_call_site,
                    checked_success: _,
                } => (
                    *permit_id,
                    kind.clone(),
                    *authority_import_id,
                    authority_id.clone(),
                    *source_call_site,
                ),
                other => {
                    return Err(OsTypeError::ForgedPermit(format!(
                        "protected sink `{sink_label}` arg {} requires affine {:?} permit from authority `{}`, got forged non-permit value ({other:?})",
                        spec.permit_arg_idx, spec.required_kind, spec.required_authority_id
                    )));
                }
            };

        if kind != spec.required_kind {
            return Err(OsTypeError::ForgedPermit(format!(
                "protected sink `{sink_label}` requires {:?}, got mismatched permit kind {kind:?}",
                spec.required_kind
            )));
        }
        if authority_id != spec.required_authority_id {
            return Err(OsTypeError::ForgedPermit(format!(
                "protected sink `{sink_label}` requires authority `{}`, got permit from `{authority_id}`",
                spec.required_authority_id
            )));
        }
        if let Some(req_imp) = spec.required_authority_import_id {
            if authority_import_id != req_imp {
                return Err(OsTypeError::ForgedPermit(format!(
                    "protected sink `{sink_label}` requires authority import `{req_imp}`, got `{authority_import_id}`"
                )));
            }
        }

        let guard = match env.permit_states.get(&permit_id) {
            Some(PermitLifecycle::CheckedLive(g)) => g.clone(),
            Some(PermitLifecycle::Unchecked) => {
                return Err(OsTypeError::UncheckedPermitUse(format!(
                    "protected sink `{sink_label}` consumes permit #{permit_id} from `{authority_id}` without a dominating authority-success check"
                )));
            }
            Some(PermitLifecycle::InvalidatedByFailure) => {
                return Err(OsTypeError::UncheckedPermitUse(format!(
                    "protected sink `{sink_label}` consumes permit #{permit_id} from `{authority_id}` on a failure/denial or post-join path"
                )));
            }
            Some(PermitLifecycle::Consumed) => {
                return Err(OsTypeError::AffinePermitReused(format!(
                    "protected sink `{sink_label}` attempts to reuse already-consumed affine permit #{permit_id} from `{authority_id}`"
                )));
            }
            Some(PermitLifecycle::LockedByLoop) => {
                return Err(OsTypeError::AffinePermitReused(format!(
                    "protected sink `{sink_label}` attempts to consume outer-scope affine permit #{permit_id} inside a ForLoop (potential multi-use)"
                )));
            }
            None => {
                return Err(OsTypeError::ForgedPermit(format!(
                    "protected sink `{sink_label}` received untracked permit #{permit_id}"
                )));
            }
        };

        // Verify bound request operands (defeats checking object A / committing object B and
        // TOCTOU mutation of request buffer between authority check and sink commit!).
        // Fail closed with NO empty-slice escape hatch: if the permit binds request operands,
        // the consumer MUST also bind matching request operands!
        let meta = self.permit_meta.get(&permit_id).ok_or_else(|| {
            OsTypeError::ForgedPermit(format!("missing metadata for permit #{permit_id}"))
        })?;
        if !meta.bound_requests.is_empty() || !spec.bound_request_arg_indices.is_empty() {
            if spec.bound_request_arg_indices.is_empty() {
                return Err(OsTypeError::PermitRequestMismatch(format!(
                    "protected sink `{sink_label}` declares empty bound_request_arg_indices, but permit #{permit_id} from authority `{authority_id}` binds {} request operand(s)",
                    meta.bound_requests.len()
                )));
            }
            let current_bindings =
                capture_request_bindings(args, &spec.bound_request_arg_indices, env);
            if current_bindings.len() != meta.bound_requests.len() {
                return Err(OsTypeError::PermitRequestMismatch(format!(
                    "protected sink `{sink_label}` bound request arity ({}) != authority `{authority_id}` ({})",
                    current_bindings.len(),
                    meta.bound_requests.len()
                )));
            }
            for (pos, (cur, exp)) in current_bindings
                .iter()
                .zip(meta.bound_requests.iter())
                .enumerate()
            {
                if cur != exp {
                    return Err(OsTypeError::PermitRequestMismatch(format!(
                        "protected sink `{sink_label}` bound request operand #{pos} disagrees with authority `{authority_id}` check (object mismatch or TOCTOU buffer mutation)"
                    )));
                }
            }
        }

        // Consume affine permit permanently on this path!
        env.permit_states
            .insert(permit_id, PermitLifecycle::Consumed);
        env.mailbox_permits.retain(|m| m.permit_id != permit_id);
        self.sync_permit_slot_flags(env);

        let token = mint_permit_token(
            kind,
            authority_id,
            authority_import_id,
            sink_import_id,
            producer_call_site,
            consumer_sink_site,
            guard,
        )?;
        self.consumed_permits.push(token);
        Ok(())
    }

    fn check_if(
        &mut self,
        cond: usize,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let cond_slot = env.slots[cond].clone();
        if is_pointer_prov(&cond_slot.prov) {
            return Err(OsTypeError::ProvenanceViolation(format!(
                "branch condition slot {cond} cannot be a pointer/opaque handle"
            )));
        }

        let mut then_env = env.clone();
        let mut else_env = env.clone();

        // Direct branch on a permit/status slot (`if %rc { ... } else { ... }`).
        if let Some(pid) = Self::permit_id_of_slot(&cond_slot) {
            if let Some(meta) = self.permit_meta.get(&pid) {
                let mut direct_fact = CondFact::empty();
                add_direct_branch_permit_effects(pid, meta.success_pred, &mut direct_fact);
                apply_branch_effects(&direct_fact.then_permit, &mut then_env);
                apply_branch_effects(&direct_fact.else_permit, &mut else_env);
            }
        }

        if let Some(fact) = &cond_slot.cond_fact {
            apply_branch_effects(&fact.then_permit, &mut then_env);
            apply_branch_effects(&fact.else_permit, &mut else_env);
            apply_scalar_refines(&fact.then_scalar, &mut then_env);
            apply_scalar_refines(&fact.else_scalar, &mut else_env);
            for &ev_id in &fact.then_events {
                self.dispatched_events.insert(ev_id);
            }
        }

        self.sync_permit_slot_flags(&mut then_env);
        self.sync_permit_slot_flags(&mut else_env);

        self.check_stmt(then_body, &mut then_env)?;
        self.check_stmt(else_body, &mut else_env)?;

        *env = self.join_envs(&then_env, &else_env);
        Ok(())
    }

    fn check_for_loop(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
        env: &mut FlowEnv,
    ) -> Result<(), OsTypeError> {
        let count_range = match &env.slots[count_slot].prov {
            ValueProvenance::Scalar { range } => *range,
            other => {
                return Err(OsTypeError::ProvenanceViolation(format!(
                    "ForLoop count slot {count_slot} must be Scalar, got {other:?}"
                )));
            }
        };
        let pre_env = env.clone();

        // Lock ALL pre-loop permits so none can be consumed across multiple iterations!
        let mut loop_entry_env = pre_env.clone();
        let saved_pre_loop_permits = pre_env.permit_states.clone();
        for state in loop_entry_env.permit_states.values_mut() {
            if matches!(
                state,
                PermitLifecycle::Unchecked | PermitLifecycle::CheckedLive(_)
            ) {
                *state = PermitLifecycle::LockedByLoop;
            }
        }
        self.sync_permit_slot_flags(&mut loop_entry_env);

        let iter_hi = count_range.hi.saturating_sub(1);
        let iter_range = U64Range { lo: 0, hi: iter_hi };

        // Fixed-point check with widening (up to MAX_LOOP_WIDEN_PASSES) so loop-carried slots,
        // buffer epochs, mailbox permits, and mailbox word ranges are sound for arbitrary
        // iteration counts while preserving masked/bounded loop idioms. Fail closed if the
        // fixed point does not converge; only accept after `check_stmt(body)` succeeds on the
        // exact converged `cur_entry`.
        const MAX_LOOP_WIDEN_PASSES: usize = 16;
        let mut cur_entry = loop_entry_env;
        let mut loop_mutated_epochs: BTreeMap<u32, u64> = BTreeMap::new();
        let mut converged = false;
        let mut converged_breaks: Vec<FlowEnv> = Vec::new();
        for pass in 0..MAX_LOOP_WIDEN_PASSES {
            let mut body_env = cur_entry.clone();
            let iter_vid = self.fresh_value_id();
            body_env.slots[iter_slot] = SlotState {
                prov: ValueProvenance::Scalar { range: iter_range },
                value_id: iter_vid,
                status_of_permit: None,
                cond_fact: None,
            };
            self.break_exits.push(Vec::new());
            let body_res = self.check_stmt(body, &mut body_env);
            let pass_breaks = self.break_exits.pop().unwrap_or_default();
            body_res?;

            let mut next_entry = self.join_envs(&cur_entry, &body_env);
            // Stabilize buffer epochs for buffers mutated inside the loop so each mutated buffer
            // gets one fresh loop-scoped epoch distinct from pre-loop epochs (invalidating any
            // pre-loop permit bindings) while permitting fixed-point convergence.
            for (&bid, &body_ep) in &body_env.buffer_epochs {
                let cur_ep = cur_entry.buffer_epochs.get(&bid).copied();
                if cur_ep != Some(body_ep) {
                    let stable_ep = *loop_mutated_epochs
                        .entry(bid)
                        .or_insert_with(|| self.fresh_epoch());
                    next_entry.buffer_epochs.insert(bid, stable_ep);
                }
            }
            for (&bid, &stable_ep) in &loop_mutated_epochs {
                next_entry.buffer_epochs.insert(bid, stable_ep);
            }

            if pass >= 1 {
                for (slot_idx, (prev_s, next_s)) in
                    cur_entry.slots.iter().zip(next_entry.slots.iter_mut()).enumerate()
                {
                    if slot_idx == iter_slot {
                        continue;
                    }
                    if prev_s.prov != next_s.prov {
                        next_s.prov = widen_provenance(&prev_s.prov, &next_s.prov);
                        next_s.cond_fact = None;
                    }
                }
                for (key, next_r) in &mut next_entry.mailbox_word_ranges {
                    if let Some(&prev_r) = cur_entry.mailbox_word_ranges.get(key) {
                        if prev_r != *next_r {
                            *next_r = U64Range::widen(prev_r, *next_r);
                        }
                    }
                }
            }
            let same_provs = cur_entry
                .slots
                .iter()
                .zip(next_entry.slots.iter())
                .all(|(a, b)| {
                    a.prov == b.prov
                        && a.cond_fact == b.cond_fact
                        && a.status_of_permit == b.status_of_permit
                })
                && cur_entry.mailbox_word_ranges == next_entry.mailbox_word_ranges
                && cur_entry.buffer_epochs == next_entry.buffer_epochs
                && cur_entry.mailbox_permits == next_entry.mailbox_permits;
            cur_entry = next_entry;
            if same_provs {
                converged = true;
                converged_breaks = pass_breaks;
                break;
            }
        }
        if !converged {
            return Err(OsTypeError::InvalidRoleRule(format!(
                "ForLoop fixed-point analysis failed to converge within {MAX_LOOP_WIDEN_PASSES} passes"
            )));
        }

        // Sound 0-trip + break-exit join: merge pre-loop state, post-loop widened state, and ALL
        // `break_if` early-exit states from the converged pass, restoring pre-loop permits
        // (which were never consumed inside the loop because LockedByLoop enforced that!).
        let mut after_env = self.join_envs(&pre_env, &cur_entry);
        for brk_env in &converged_breaks {
            after_env = self.join_envs(&after_env, brk_env);
        }
        for (pid, st) in saved_pre_loop_permits {
            after_env.permit_states.insert(pid, st);
        }
        self.sync_permit_slot_flags(&mut after_env);
        *env = after_env;
        Ok(())
    }
}

fn is_pointer_prov(prov: &ValueProvenance) -> bool {
    matches!(
        prov,
        ValueProvenance::ScratchPtr {
            base_id: _,
            writable: _,
            slice_start: _,
            slice_end: _,
            offset_range: _,
        } | ValueProvenance::WorldArenaPtr {
            base_id: _,
            arena_len: _,
            offset_range: _,
        } | ValueProvenance::ProtectedPtr {
            base_id: _,
            region_id: _,
            authority_id: _,
            writable: _,
            slice_start: _,
            slice_end: _,
            offset_range: _,
        } | ValueProvenance::OpaqueHandle {
            base_id: _,
            region_id: _,
            authority_id: _,
            writable: _,
            slice_start: _,
            slice_end: _,
            offset_range: _,
        }
    )
}

fn join_provenance(a: &ValueProvenance, b: &ValueProvenance) -> ValueProvenance {
    match (a, b) {
        (ValueProvenance::Scalar { range: ra }, ValueProvenance::Scalar { range: rb }) => {
            ValueProvenance::Scalar {
                range: ra.join(*rb),
            }
        }
        (
            ValueProvenance::ScratchPtr {
                base_id: ba,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::ScratchPtr {
                base_id: bb,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ssa == ssb && sea == seb => ValueProvenance::ScratchPtr {
            base_id: *ba,
            writable: *wa && *wb,
            slice_start: *ssa,
            slice_end: *sea,
            offset_range: ora.join(*orb),
        },
        (
            ValueProvenance::WorldArenaPtr {
                base_id: ba,
                arena_len: la,
                offset_range: ora,
            },
            ValueProvenance::WorldArenaPtr {
                base_id: bb,
                arena_len: lb,
                offset_range: orb,
            },
        ) if ba == bb && la == lb => ValueProvenance::WorldArenaPtr {
            base_id: *ba,
            arena_len: *la,
            offset_range: ora.join(*orb),
        },
        (
            ValueProvenance::ProtectedPtr {
                base_id: ba,
                region_id: ra,
                authority_id: aa,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::ProtectedPtr {
                base_id: bb,
                region_id: rb,
                authority_id: ab,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ra == rb && aa == ab && ssa == ssb && sea == seb => {
            ValueProvenance::ProtectedPtr {
                base_id: *ba,
                region_id: ra.clone(),
                authority_id: aa.clone(),
                writable: *wa && *wb,
                slice_start: *ssa,
                slice_end: *sea,
                offset_range: ora.join(*orb),
            }
        }
        (
            ValueProvenance::OpaqueHandle {
                base_id: ba,
                region_id: ra,
                authority_id: aa,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::OpaqueHandle {
                base_id: bb,
                region_id: rb,
                authority_id: ab,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ra == rb && aa == ab && ssa == ssb && sea == seb => {
            ValueProvenance::OpaqueHandle {
                base_id: *ba,
                region_id: ra.clone(),
                authority_id: aa.clone(),
                writable: *wa && *wb,
                slice_start: *ssa,
                slice_end: *sea,
                offset_range: ora.join(*orb),
            }
        }
        (
            ValueProvenance::Permit {
                permit_id: pa,
                kind: ka,
                authority_import_id: ia,
                authority_id: aa,
                source_call_site: sa,
                checked_success: ca,
            },
            ValueProvenance::Permit {
                permit_id: pb,
                kind: kb,
                authority_import_id: ib,
                authority_id: ab,
                source_call_site: sb,
                checked_success: cb,
            },
        ) if pa == pb && ka == kb && ia == ib && aa == ab && sa == sb => ValueProvenance::Permit {
            permit_id: *pa,
            kind: ka.clone(),
            authority_import_id: *ia,
            authority_id: aa.clone(),
            source_call_site: *sa,
            checked_success: *ca && *cb,
        },
        // Conservative intersection: mismatched provenance across branches drops to Scalar TOP
        // so a permit or pointer valid on only one branch can NEVER escape!
        _ => ValueProvenance::Scalar {
            range: U64Range::TOP,
        },
    }
}

fn widen_provenance(prev: &ValueProvenance, next: &ValueProvenance) -> ValueProvenance {
    match (prev, next) {
        (ValueProvenance::Scalar { range: rp }, ValueProvenance::Scalar { range: rn }) => {
            ValueProvenance::Scalar {
                range: U64Range::widen(*rp, *rn),
            }
        }
        (
            ValueProvenance::ScratchPtr {
                base_id: ba,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::ScratchPtr {
                base_id: bb,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ssa == ssb && sea == seb => ValueProvenance::ScratchPtr {
            base_id: *ba,
            writable: *wa && *wb,
            slice_start: *ssa,
            slice_end: *sea,
            offset_range: U64Range::widen(*ora, *orb),
        },
        (
            ValueProvenance::WorldArenaPtr {
                base_id: ba,
                arena_len: la,
                offset_range: ora,
            },
            ValueProvenance::WorldArenaPtr {
                base_id: bb,
                arena_len: lb,
                offset_range: orb,
            },
        ) if ba == bb && la == lb => ValueProvenance::WorldArenaPtr {
            base_id: *ba,
            arena_len: *la,
            offset_range: U64Range::widen(*ora, *orb),
        },
        (
            ValueProvenance::ProtectedPtr {
                base_id: ba,
                region_id: ra,
                authority_id: aa,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::ProtectedPtr {
                base_id: bb,
                region_id: rb,
                authority_id: ab,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ra == rb && aa == ab && ssa == ssb && sea == seb => {
            ValueProvenance::ProtectedPtr {
                base_id: *ba,
                region_id: ra.clone(),
                authority_id: aa.clone(),
                writable: *wa && *wb,
                slice_start: *ssa,
                slice_end: *sea,
                offset_range: U64Range::widen(*ora, *orb),
            }
        }
        (
            ValueProvenance::OpaqueHandle {
                base_id: ba,
                region_id: ra,
                authority_id: aa,
                writable: wa,
                slice_start: ssa,
                slice_end: sea,
                offset_range: ora,
            },
            ValueProvenance::OpaqueHandle {
                base_id: bb,
                region_id: rb,
                authority_id: ab,
                writable: wb,
                slice_start: ssb,
                slice_end: seb,
                offset_range: orb,
            },
        ) if ba == bb && ra == rb && aa == ab && ssa == ssb && sea == seb => {
            ValueProvenance::OpaqueHandle {
                base_id: *ba,
                region_id: ra.clone(),
                authority_id: aa.clone(),
                writable: *wa && *wb,
                slice_start: *ssa,
                slice_end: *sea,
                offset_range: U64Range::widen(*ora, *orb),
            }
        }
        _ => join_provenance(prev, next),
    }
}

fn add_permit_cmp_effects(
    op: ScalarBinOp,
    const_on_lhs: bool,
    permit_id: u64,
    pred: SuccessPredicate,
    fact: &mut CondFact,
) {
    let ok = |branch_taken_nonzero: bool| {
        PermitBranchEffect::ProvesSuccess(
            permit_id,
            SuccessGuardEvidence {
                predicate: pred,
                branch_taken_nonzero,
            },
        )
    };
    let fail = || PermitBranchEffect::ProvesFailure(permit_id);

    match (pred, op, const_on_lhs) {
        // rc == 0 (or 0 == rc)
        (SuccessPredicate::ReturnEqZero, ScalarBinOp::Eq, _) => {
            fact.then_permit.push(ok(true));
            fact.else_permit.push(fail());
        }
        // rc != 0 (or 0 != rc)
        (SuccessPredicate::ReturnEqZero, ScalarBinOp::Ne, _) => {
            fact.then_permit.push(fail());
            fact.else_permit.push(ok(false));
        }
        // rc != 0 (or 0 != rc)
        (SuccessPredicate::ReturnNonZero, ScalarBinOp::Ne, _) => {
            fact.then_permit.push(ok(true));
            fact.else_permit.push(fail());
        }
        // rc == 0 (or 0 == rc)
        (SuccessPredicate::ReturnNonZero, ScalarBinOp::Eq, _) => {
            fact.then_permit.push(fail());
            fact.else_permit.push(ok(false));
        }
        // 0 <= rc (parsed from `i64.sge %rc, 0`)
        (SuccessPredicate::ReturnSignedNonNegative, ScalarBinOp::Sle, true) => {
            fact.then_permit.push(ok(true));
            fact.else_permit.push(fail());
        }
        // rc < 0 (`i64.slt %rc, 0`)
        (SuccessPredicate::ReturnSignedNonNegative, ScalarBinOp::Slt, false) => {
            fact.then_permit.push(fail());
            fact.else_permit.push(ok(false));
        }
        // 0 < rc (`i64.sgt %rc, 0`)
        (SuccessPredicate::ReturnSignedNonNegative, ScalarBinOp::Slt, true) => {
            fact.then_permit.push(ok(true));
        }
        // 0 < rc (`i64.sgt %rc, 0`)
        (SuccessPredicate::ReturnSignedPositive, ScalarBinOp::Slt, true) => {
            fact.then_permit.push(ok(true));
            fact.else_permit.push(fail());
        }
        // rc <= 0 (`i64.sle %rc, 0`)
        (SuccessPredicate::ReturnSignedPositive, ScalarBinOp::Sle, false) => {
            fact.then_permit.push(fail());
            fact.else_permit.push(ok(false));
        }
        _ => {}
    }
}

fn add_direct_branch_permit_effects(
    permit_id: u64,
    pred: SuccessPredicate,
    fact: &mut CondFact,
) {
    match pred {
        SuccessPredicate::ReturnEqZero => {
            fact.then_permit
                .push(PermitBranchEffect::ProvesFailure(permit_id));
            fact.else_permit.push(PermitBranchEffect::ProvesSuccess(
                permit_id,
                SuccessGuardEvidence {
                    predicate: pred,
                    branch_taken_nonzero: false,
                },
            ));
        }
        SuccessPredicate::ReturnNonZero => {
            fact.then_permit.push(PermitBranchEffect::ProvesSuccess(
                permit_id,
                SuccessGuardEvidence {
                    predicate: pred,
                    branch_taken_nonzero: true,
                },
            ));
            fact.else_permit
                .push(PermitBranchEffect::ProvesFailure(permit_id));
        }
        SuccessPredicate::ReturnSignedNonNegative => {
            fact.else_permit.push(PermitBranchEffect::ProvesSuccess(
                permit_id,
                SuccessGuardEvidence {
                    predicate: pred,
                    branch_taken_nonzero: false,
                },
            ));
        }
        SuccessPredicate::ReturnSignedPositive => {
            fact.else_permit
                .push(PermitBranchEffect::ProvesFailure(permit_id));
        }
    }
}

fn apply_branch_effects(effects: &[PermitBranchEffect], env: &mut FlowEnv) {
    for eff in effects {
        match eff {
            PermitBranchEffect::ProvesSuccess(pid, guard) => {
                if let Some(state) = env.permit_states.get_mut(pid) {
                    if *state == PermitLifecycle::Unchecked {
                        *state = PermitLifecycle::CheckedLive(guard.clone());
                    }
                }
            }
            PermitBranchEffect::ProvesFailure(pid) => {
                if let Some(state) = env.permit_states.get_mut(pid) {
                    if matches!(
                        state,
                        PermitLifecycle::Unchecked | PermitLifecycle::CheckedLive(_)
                    ) {
                        *state = PermitLifecycle::InvalidatedByFailure;
                    }
                }
            }
        }
    }
}

fn apply_scalar_refines(refines: &[ScalarRefine], env: &mut FlowEnv) {
    for rf in refines {
        if let Some(slot) = env.slots.get_mut(rf.slot) {
            if slot.value_id == rf.expected_value_id {
                if let ValueProvenance::Scalar { range } = &mut slot.prov {
                    if let Some(inter) = range.intersect(rf.range) {
                        *range = inter;
                    }
                }
            }
        }
    }
}

fn check_math_bounds(
    base_off: U64Range,
    idx: U64Range,
    width_bytes: u64,
    slice_start: u64,
    slice_end: u64,
    label: &str,
) -> Result<(u128, u128), OsTypeError> {
    let access_lo = (u128::from(base_off.lo)).saturating_add(u128::from(idx.lo));
    let access_hi = ((u128::from(base_off.hi)).saturating_add(u128::from(idx.hi))).saturating_add(u128::from(width_bytes));
    if access_hi > u128::from(u64::MAX) {
        return Err(OsTypeError::OffsetWrapOrOob(format!(
            "`{label}` memory access offset+width [{access_lo}..{access_hi}) wraps u64"
        )));
    }
    if access_lo < u128::from(slice_start) || access_hi > u128::from(slice_end) {
        return Err(OsTypeError::OffsetWrapOrOob(format!(
            "`{label}` memory access [{access_lo}..{access_hi}) out of bounds for [{slice_start}..{slice_end})"
        )));
    }
    Ok((access_lo, access_hi))
}

fn extract_buffer_call_view(
    prov: &ValueProvenance,
    req_len: u64,
    require_writable: bool,
    callee_label: &str,
    arg_idx: usize,
) -> Result<(u32, u128, u128), OsTypeError> {
    match prov {
        ValueProvenance::ScratchPtr {
            base_id,
            writable,
            slice_start,
            slice_end,
            offset_range,
        } => {
            if require_writable && !*writable {
                return Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                    "CallSW `{callee_label}` arg {arg_idx} requires writable buffer, got read-only ScratchPtr"
                )));
            }
            let view_lo = u128::from(offset_range.lo);
            let view_hi = (u128::from(offset_range.hi)).saturating_add(u128::from(req_len));
            if view_hi > u128::from(u64::MAX)
                || view_lo < u128::from(*slice_start)
                || view_hi > u128::from(*slice_end)
            {
                return Err(OsTypeError::OffsetWrapOrOob(format!(
                    "CallSW `{callee_label}` arg {arg_idx} slice [{view_lo}..{view_hi}) wraps or exceeds ScratchPtr [{slice_start}..{slice_end})"
                )));
            }
            Ok((*base_id, view_lo, view_hi))
        }
        ValueProvenance::OpaqueHandle {
            base_id: _,
            region_id,
            authority_id: _,
            writable: _,
            slice_start: _,
            slice_end: _,
            offset_range: _,
        }
        | ValueProvenance::ProtectedPtr {
            base_id: _,
            region_id,
            authority_id: _,
            writable: _,
            slice_start: _,
            slice_end: _,
            offset_range: _,
        } => {
            Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                "CallSW `{callee_label}` arg {arg_idx} expects plain buffer, cannot pass protected region `{region_id}`"
            )))
        }
        ValueProvenance::WorldArenaPtr {
            base_id: _,
            arena_len: _,
            offset_range: _,
        } => {
            Err(OsTypeError::ProtectedRegionAccessForbidden(format!(
                "CallSW `{callee_label}` arg {arg_idx} expects bounded scratch slice, cannot pass whole WorldArena"
            )))
        }
        other => Err(OsTypeError::ProvenanceViolation(format!(
            "CallSW `{callee_label}` arg {arg_idx} expects buffer pointer, got {other:?}"
        ))),
    }
}

fn check_pairwise_view_disjointness(
    views: &[(usize, u32, bool, u128, u128)],
    callee_label: &str,
) -> Result<(), OsTypeError> {
    for a_pos in 0..views.len() {
        let (arg_a, base_a, write_a, lo_a, hi_a) = views[a_pos];
        for &(arg_b, base_b, write_b, lo_b, hi_b) in &views[a_pos.saturating_add(1)..] {
            if base_a != base_b {
                continue;
            }
            if !(write_a || write_b) {
                continue;
            }
            let disjoint = hi_a <= lo_b || hi_b <= lo_a;
            if !disjoint {
                return Err(OsTypeError::OverlappingWritableBorrow(format!(
                    "CallSW `{callee_label}` passes overlapping writable buffer views on base_id={base_a}: arg {arg_a} [{lo_a}..{hi_a}) (writable={write_a}) overlaps arg {arg_b} [{lo_b}..{hi_b}) (writable={write_b})"
                )));
            }
        }
    }
    Ok(())
}

fn check_permit_production_guards(
    args: &[usize],
    required_op_const: Option<(usize, i64)>,
    required_mailbox_consts: &[MailboxWordInvariant],
    env: &FlowEnv,
) -> bool {
    if let Some((op_arg_idx, expected_val)) = required_op_const {
        let Some(&op_slot) = args.get(op_arg_idx) else {
            return false;
        };
        let expected_u64 = expected_val as u64;
        match &env.slots[op_slot].prov {
            ValueProvenance::Scalar { range } if range.as_exact() == Some(expected_u64) => {}
            _ => return false,
        }
    }
    for inv in required_mailbox_consts {
        let MailboxWordInvariant {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        } = *inv;
        let Some(&buf_slot) = args.get(arg_idx) else {
            return false;
        };
        let Some((base_id, abs_off)) = (match &env.slots[buf_slot].prov {
            ValueProvenance::ScratchPtr {
                base_id,
                writable: _,
                slice_start: _,
                slice_end,
                offset_range,
            } => {
                let Some(base_off) = offset_range.as_exact() else {
                    return false;
                };
                let Some(abs_off) = base_off.checked_add(byte_offset) else {
                    return false;
                };
                let Some(abs_end) = abs_off.checked_add(8) else {
                    return false;
                };
                if abs_end > *slice_end {
                    return false;
                }
                Some((*base_id, abs_off))
            }
            ValueProvenance::Scalar { .. }
            | ValueProvenance::ProtectedPtr { .. }
            | ValueProvenance::OpaqueHandle { .. }
            | ValueProvenance::WorldArenaPtr { .. }
            | ValueProvenance::Permit { .. } => None,
        }) else {
            return false;
        };
        let Some(actual) = env.mailbox_word_ranges.get(&(base_id, abs_off)) else {
            return false;
        };
        if actual.lo < min_val || actual.hi > max_val {
            return false;
        }
    }
    true
}

fn capture_request_bindings(
    args: &[usize],
    bound_indices: &[usize],
    env: &FlowEnv,
) -> Vec<RequestOperandBinding> {
    let mut out = Vec::with_capacity(bound_indices.len());
    for &idx in bound_indices {
        let slot = &env.slots[args[idx]];
        let buffer_epoch = match &slot.prov {
            ValueProvenance::ScratchPtr {
                base_id,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            }
            | ValueProvenance::ProtectedPtr {
                base_id,
                region_id: _,
                authority_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            }
            | ValueProvenance::OpaqueHandle {
                base_id,
                region_id: _,
                authority_id: _,
                writable: _,
                slice_start: _,
                slice_end: _,
                offset_range: _,
            }
            | ValueProvenance::WorldArenaPtr {
                base_id,
                arena_len: _,
                offset_range: _,
            } => {
                let ep = env.buffer_epochs.get(base_id).copied().unwrap_or(0);
                Some((*base_id, ep))
            }
            ValueProvenance::Scalar { range: _ }
            | ValueProvenance::Permit {
                permit_id: _,
                kind: _,
                authority_import_id: _,
                authority_id: _,
                source_call_site: _,
                checked_success: _,
            } => None,
        };
        out.push(RequestOperandBinding {
            value_id: slot.value_id,
            buffer_epoch,
        });
    }
    out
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

fn entry_pre_arg_bounds(pre: &StoreWorldEntryPre, arg_idx: usize) -> Option<U64Range> {
    let mut acc: Option<U64Range> = None;
    for &(a, lo, hi) in &pre.arg_bounds {
        if a == arg_idx && lo <= hi {
            let r = U64Range { lo, hi };
            acc = Some(match acc {
                Some(prev) => prev.intersect(r).unwrap_or(r),
                None => r,
            });
        }
    }
    acc
}

fn mint_region_capability(
    authority_id: String,
    region: ProtectedRegionSpec,
    holder_prog_blake3: [u8; 32],
) -> Result<ProtectedRegionCapability, OsTypeError> {
    let mut buf = Vec::with_capacity(128);
    push_str_canonical(&authority_id, "cap.authority_id", &mut buf)?;
    region.encode_canonical(&mut buf)?;
    buf.extend_from_slice(&holder_prog_blake3);
    let access_witness_blake3 = blake3_domain_bytes(OS_REGION_CAP_DOMAIN, &buf);
    Ok(ProtectedRegionCapability {
        authority_id,
        region,
        holder_prog_blake3,
        access_witness_blake3,
    })
}

fn mint_permit_token(
    kind: PermitKind,
    authority_id: String,
    authority_import_id: SwImportId,
    sink_import_id: SwImportId,
    producer_call_site: usize,
    consumer_sink_site: usize,
    checked_success_guard: SuccessGuardEvidence,
) -> Result<PermitToken, OsTypeError> {
    let mut buf = Vec::with_capacity(160);
    kind.encode_canonical(&mut buf)?;
    push_str_canonical(&authority_id, "token.authority_id", &mut buf)?;
    buf.extend_from_slice(authority_import_id.as_bytes());
    buf.extend_from_slice(sink_import_id.as_bytes());
    push_len_u32(producer_call_site, "token.producer_site", &mut buf)?;
    push_len_u32(consumer_sink_site, "token.consumer_site", &mut buf)?;
    buf.push(checked_success_guard.predicate.canonical_tag());
    buf.push(u8::from(checked_success_guard.branch_taken_nonzero));
    let token_digest = blake3_domain_bytes(OS_PERMIT_TOKEN_DOMAIN, &buf);
    Ok(PermitToken {
        kind,
        authority_id,
        authority_import_id,
        sink_import_id,
        producer_call_site,
        consumer_sink_site,
        checked_success_guard,
        token_digest,
    })
}

struct NodeDigestInputs<'a> {
    node_name: &'a str,
    role_kind: CheckedNodeRoleKind,
    portable_prog_blake3: &'a [u8; 32],
    ssa_blake3: &'a Blake3Hex,
    exclusive_region_cap: Option<&'a ProtectedRegionCapability>,
    resolved_imports: &'a [CheckedImportCallSite],
    consumed_permits: &'a [PermitToken],
    dispatched_events: &'a [u64],
    reached_services: &'a [SwImportId],
}

fn compute_checked_node_digest(inputs: NodeDigestInputs<'_>) -> Result<[u8; 32], OsTypeError> {
    let NodeDigestInputs {
        node_name,
        role_kind,
        portable_prog_blake3,
        ssa_blake3,
        exclusive_region_cap,
        resolved_imports,
        consumed_permits,
        dispatched_events,
        reached_services,
    } = inputs;
    let mut buf = Vec::with_capacity(256);
    push_str_canonical(node_name, "node_name", &mut buf)?;
    buf.push(match role_kind {
        CheckedNodeRoleKind::Primitive => 1,
        CheckedNodeRoleKind::Composite => 2,
        CheckedNodeRoleKind::Root => 3,
    });
    buf.extend_from_slice(portable_prog_blake3);
    buf.extend_from_slice(ssa_blake3.as_bytes());
    buf.push(0);
    match exclusive_region_cap {
        None => buf.push(0),
        Some(cap) => {
            buf.push(1);
            buf.extend_from_slice(cap.access_witness_blake3());
        }
    }
    push_len_u32(resolved_imports.len(), "resolved_imports", &mut buf)?;
    for imp in resolved_imports {
        let CheckedImportCallSite {
            call_site_id,
            callee_idx,
            import_id,
            diagnostic_label: _,
        } = imp;
        push_len_u32(*call_site_id, "imp.call_site_id", &mut buf)?;
        push_len_u32(*callee_idx, "imp.callee_idx", &mut buf)?;
        buf.extend_from_slice(import_id.as_bytes());
    }
    push_len_u32(consumed_permits.len(), "consumed_permits", &mut buf)?;
    for tok in consumed_permits {
        buf.extend_from_slice(tok.token_digest());
    }
    push_len_u32(dispatched_events.len(), "dispatched_events", &mut buf)?;
    for &ev in dispatched_events {
        buf.extend_from_slice(&ev.to_le_bytes());
    }
    push_len_u32(reached_services.len(), "reached_services", &mut buf)?;
    for svc in reached_services {
        buf.extend_from_slice(svc.as_bytes());
    }
    Ok(blake3_domain_bytes(OS_CHECKED_NODE_DOMAIN, &buf))
}

// ============================================================================
// Public Entry Point: `check_os_node`
// ============================================================================

/// Validate an OS `StoreWorldSsaProgram` against its independent [`ProfileNodeRule`] and
/// single-domain [`ExactImportCatalog`], returning a private-field [`CheckedOsNode`] witness.
///
/// Enforces:
/// 1. Strict `noble-sw-import/v2` exact 64-hex [`SwImportId`] selectors (rejects v1 raw hashes,
///    8-char prefixes, and wrong-domain selectors fail-closed).
/// 2. Role isolation: ONLY a designated [`NodeRole::Primitive`] may directly read/write its
///    `exclusive_state_region`; [`NodeRole::Composite`] and [`NodeRole::Root`] are strictly
///    forbidden from direct access to ANY protected region or integer-to-pointer casts.
/// 3. Disjoint writable borrows across all `call_sw` / `call` buffer arguments.
/// 4. Mathematical-integer offset + access-width bounds checking strictly BEFORE 64-bit wrap.
/// 5. Affine protected-sink permit flow: every protected sink MUST consume a non-forgeable
///    affine permit produced by the designated authority `call_sw`, dominated by a checked
///    success branch, bound to matching request operands, and consumed at most once.
pub fn check_os_node(
    ast: &StoreWorldSsaProgram,
    role: &ProfileNodeRule,
    imports: &ExactImportCatalog,
) -> Result<CheckedOsNode, OsTypeError> {
    if role.node_name.trim().is_empty() {
        return Err(OsTypeError::InvalidRoleRule(
            "ProfileNodeRule.node_name must be non-empty".to_string(),
        ));
    }
    if !ast.sw_callees().is_empty() {
        return Err(OsTypeError::AmbiguousOrInvalidImportSelector(
            "legacy v1 StoreWorld sw_callees are forbidden in v2 OS role checking; rebind with exact 64-hex noble-sw-import/v2 SwImportIds".to_string(),
        ));
    }
    if role.param_roles.len() != ast.arity() {
        return Err(OsTypeError::InvalidRoleRule(format!(
            "ProfileNodeRule `{}` param_roles len {} != program arity {}",
            role.node_name,
            role.param_roles.len(),
            ast.arity()
        )));
    }

    let (role_kind, allowed_imports, owned_primitive_region, allows_mmio_volatile, event_dispatch) =
        match &role.role {
            NodeRole::Primitive {
                authority_id,
                exclusive_state_region,
                exported_permit_kind: _,
                allowed_imports,
                allows_mmio_volatile,
            } => {
                if authority_id.trim().is_empty() {
                    return Err(OsTypeError::InvalidRoleRule(
                        "Primitive authority_id must be non-empty".to_string(),
                    ));
                }
                exclusive_state_region.validate()?;
                if &exclusive_state_region.authority_id != authority_id {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "Primitive authority_id `{authority_id}` disagrees with exclusive_state_region.authority_id `{}`",
                        exclusive_state_region.authority_id
                    )));
                }
                let mut allowed = BTreeSet::new();
                for &id in allowed_imports {
                    let _ = imports.resolve_exact(&id)?;
                    allowed.insert(id);
                }
                (
                    CheckedNodeRoleKind::Primitive,
                    allowed,
                    Some((authority_id.clone(), exclusive_state_region.clone())),
                    *allows_mmio_volatile,
                    None,
                )
            }
            NodeRole::Composite {
                allowed_imports,
                required_protected_sinks,
            } => {
                let mut allowed = BTreeSet::new();
                for &id in allowed_imports {
                    let _ = imports.resolve_exact(&id)?;
                    allowed.insert(id);
                }
                for req in required_protected_sinks {
                    if !allowed.contains(&req.sink_import_id) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "required protected sink `{}` must appear in allowed_imports",
                            req.sink_import_id
                        )));
                    }
                    if !allowed.contains(&req.required_authority_import_id) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "required authority `{}` for sink `{}` must appear in allowed_imports",
                            req.required_authority_import_id, req.sink_import_id
                        )));
                    }
                    let _ = imports.resolve_exact(&req.sink_import_id)?;
                    let _ = imports.resolve_exact(&req.required_authority_import_id)?;
                }
                (CheckedNodeRoleKind::Composite, allowed, None, false, None)
            }
            NodeRole::Root {
                entry_event_dispatch,
                allowed_imports,
                required_services,
            } => {
                if entry_event_dispatch.event_arg_idx >= ast.arity() {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "Root event_arg_idx {} >= arity {}",
                        entry_event_dispatch.event_arg_idx,
                        ast.arity()
                    )));
                }
                if !matches!(
                    role.param_roles.get(entry_event_dispatch.event_arg_idx),
                    Some(ParamRole::Scalar { min: _, max: _ })
                ) {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "Root event_arg_idx {} must have ParamRole::Scalar",
                        entry_event_dispatch.event_arg_idx
                    )));
                }
                let mut allowed = BTreeSet::new();
                for &id in allowed_imports {
                    let _ = imports.resolve_exact(&id)?;
                    allowed.insert(id);
                }
                for &svc in required_services {
                    if !allowed.contains(&svc) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "Root required_service `{svc}` must appear in allowed_imports"
                        )));
                    }
                    let _ = imports.resolve_exact(&svc)?;
                }
                let req_evs: BTreeSet<u64> = entry_event_dispatch
                    .required_event_ids
                    .iter()
                    .copied()
                    .collect();
                (
                    CheckedNodeRoleKind::Root,
                    allowed,
                    None,
                    false,
                    Some((entry_event_dispatch.event_arg_idx, req_evs)),
                )
            }
        };

    // Validate param_roles against ast.entry_pre() and construct initial provenance environment.
    let mut world_arena_entries: Vec<(u32, WorldArenaLayout)> = Vec::with_capacity(role.param_roles.len());
    let mut initial_slots: Vec<SlotState> = Vec::with_capacity(ast.num_slots());
    let mut initial_epoch_entries: Vec<(u32, u64)> = Vec::with_capacity(role.param_roles.len());
    let mut next_value_id = 1u64;
    let mut primitive_region_present = false;

    for (idx, prole) in role.param_roles.iter().enumerate() {
        let idx_u32 = u32::try_from(idx).map_err(|_| {
            OsTypeError::InvalidRoleRule(format!("param index {idx} exceeds u32"))
        })?;
        let base_id = idx_u32.saturating_add(1);
        let prov = match prole {
            ParamRole::Scalar { min, max } => {
                let declared = U64Range::new(*min, *max)?;
                let effective = if *min > 0 || *max < u64::MAX {
                    let pre_r = entry_pre_arg_bounds(ast.entry_pre(), idx).ok_or_else(|| {
                        OsTypeError::InvalidRoleRule(format!(
                            "param {idx} Scalar([{min}, {max}]) requires backing @pre arg_bounds in program"
                        ))
                    })?;
                    if pre_r.lo < *min || pre_r.hi > *max {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "param {idx} @pre arg_bounds [{}, {}] is wider than role Scalar([{min}, {max}])",
                            pre_r.lo, pre_r.hi
                        )));
                    }
                    pre_r
                } else {
                    entry_pre_arg_bounds(ast.entry_pre(), idx).unwrap_or(declared)
                };
                ValueProvenance::Scalar { range: effective }
            }
            ParamRole::ScratchBuffer {
                len_bytes,
                writable,
            } => {
                if *len_bytes == 0 || *len_bytes >= (1u64 << 62) {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "param {idx} ScratchBuffer len_bytes {len_bytes} must be in 1..2^62"
                    )));
                }
                let backed = if *writable {
                    entry_pre_has_writable(ast.entry_pre(), idx, *len_bytes)
                } else {
                    entry_pre_has_readable(ast.entry_pre(), idx, *len_bytes)
                };
                if !backed {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "param {idx} ScratchBuffer({len_bytes}, writable={writable}) not backed by program @pre"
                    )));
                }
                initial_epoch_entries.push((base_id, 1));
                ValueProvenance::ScratchPtr {
                    base_id,
                    writable: *writable,
                    slice_start: 0,
                    slice_end: *len_bytes,
                    offset_range: U64Range::exact(0),
                }
            }
            ParamRole::ProtectedRegion(spec) => {
                spec.validate()?;
                let backed = if spec.writable {
                    entry_pre_has_writable(ast.entry_pre(), idx, spec.byte_len)
                } else {
                    entry_pre_has_readable(ast.entry_pre(), idx, spec.byte_len)
                };
                if !backed {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "param {idx} ProtectedRegion `{}` ({} B) not backed by program @pre",
                        spec.region_id, spec.byte_len
                    )));
                }
                initial_epoch_entries.push((base_id, 1));
                if let Some((ref owned_auth, ref owned_spec)) = owned_primitive_region {
                    if owned_auth == &spec.authority_id && owned_spec.region_id == spec.region_id {
                        if owned_spec != spec {
                            return Err(OsTypeError::InvalidRoleRule(format!(
                                "Primitive param {idx} ProtectedRegion `{}` disagrees with exclusive_state_region",
                                spec.region_id
                            )));
                        }
                        primitive_region_present = true;
                        ValueProvenance::ProtectedPtr {
                            base_id,
                            region_id: spec.region_id.clone(),
                            authority_id: spec.authority_id.clone(),
                            writable: spec.writable,
                            slice_start: 0,
                            slice_end: spec.byte_len,
                            offset_range: U64Range::exact(0),
                        }
                    } else {
                        ValueProvenance::OpaqueHandle {
                            base_id,
                            region_id: spec.region_id.clone(),
                            authority_id: spec.authority_id.clone(),
                            writable: spec.writable,
                            slice_start: 0,
                            slice_end: spec.byte_len,
                            offset_range: U64Range::exact(0),
                        }
                    }
                } else {
                    ValueProvenance::OpaqueHandle {
                        base_id,
                        region_id: spec.region_id.clone(),
                        authority_id: spec.authority_id.clone(),
                        writable: spec.writable,
                        slice_start: 0,
                        slice_end: spec.byte_len,
                        offset_range: U64Range::exact(0),
                    }
                }
            }
            ParamRole::WorldArena {
                len_bytes,
                subregions,
            } => {
                if *len_bytes == 0 || *len_bytes >= (1u64 << 62) {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "param {idx} WorldArena len_bytes {len_bytes} must be in 1..2^62"
                    )));
                }
                if !entry_pre_has_writable(ast.entry_pre(), idx, *len_bytes) {
                    return Err(OsTypeError::InvalidRoleRule(format!(
                        "param {idx} WorldArena({len_bytes}) not backed by program @pre writable_const"
                    )));
                }
                // Validate subregion containment and pairwise non-overlap!
                let mut sorted_spans: Vec<(u128, u128)> = Vec::with_capacity(subregions.len());
                for sub in subregions {
                    if sub.len_bytes == 0 {
                        return Err(OsTypeError::InvalidRoleRule(
                            "WorldArena subregion len_bytes must be > 0".to_string(),
                        ));
                    }
                    let lo = u128::from(sub.start_offset);
                    let hi = lo.saturating_add(u128::from(sub.len_bytes));
                    if hi > u128::from(*len_bytes) {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "WorldArena subregion [{lo}..{hi}) exceeds arena length {len_bytes}"
                        )));
                    }
                    if let ArenaSubregionKind::Protected(spec) = &sub.kind {
                        spec.validate()?;
                        if spec.byte_len != sub.len_bytes {
                            return Err(OsTypeError::InvalidRoleRule(format!(
                                "WorldArena protected subregion `{}` byte_len {} != len_bytes {}",
                                spec.region_id, spec.byte_len, sub.len_bytes
                            )));
                        }
                        if let Some((ref owned_auth, ref owned_spec)) = owned_primitive_region {
                            if owned_auth == &spec.authority_id && owned_spec == spec {
                                primitive_region_present = true;
                            }
                        }
                    }
                    sorted_spans.push((lo, hi));
                }
                sorted_spans.sort_unstable();
                for pair in sorted_spans.windows(2) {
                    if pair[0].1 > pair[1].0 {
                        return Err(OsTypeError::InvalidRoleRule(format!(
                            "WorldArena subregions [{}, {}) and [{}, {}) overlap",
                            pair[0].0, pair[0].1, pair[1].0, pair[1].1
                        )));
                    }
                }
                initial_epoch_entries.push((base_id, 1));
                world_arena_entries.push((
                    base_id,
                    WorldArenaLayout {
                        subregions: subregions.clone(),
                    },
                ));
                ValueProvenance::WorldArenaPtr {
                    base_id,
                    arena_len: *len_bytes,
                    offset_range: U64Range::exact(0),
                }
            }
        };
        initial_slots.push(SlotState {
            prov,
            value_id: next_value_id,
            status_of_permit: None,
            cond_fact: None,
        });
        next_value_id = next_value_id.saturating_add(1);
    }
    let world_arenas: BTreeMap<u32, WorldArenaLayout> = world_arena_entries.into_iter().collect();
    let initial_epochs: BTreeMap<u32, u64> = initial_epoch_entries.into_iter().collect();

    if owned_primitive_region.is_some() && !primitive_region_present {
        return Err(OsTypeError::InvalidRoleRule(format!(
            "Primitive `{}` exclusive_state_region does not appear in param_roles",
            role.node_name
        )));
    }

    while initial_slots.len() < ast.num_slots() {
        initial_slots.push(SlotState {
            prov: ValueProvenance::Scalar {
                range: U64Range::TOP,
            },
            value_id: next_value_id,
            status_of_permit: None,
            cond_fact: None,
        });
        next_value_id = next_value_id.saturating_add(1);
    }

    let mut env = FlowEnv {
        slots: initial_slots,
        permit_states: BTreeMap::new(),
        buffer_epochs: initial_epochs,
        mailbox_permits: Vec::new(),
        mailbox_word_ranges: BTreeMap::new(),
    };

    let mut ctx = CheckContext {
        ast,
        role,
        imports,
        allowed_imports,
        owned_primitive_region,
        allows_mmio_volatile,
        event_dispatch,
        world_arenas,
        next_value_id,
        next_permit_id: 1,
        next_call_site_id: 0,
        next_epoch: 2,
        permit_meta: BTreeMap::new(),
        resolved_imports: Vec::new(),
        consumed_permits: Vec::new(),
        dispatched_events: BTreeSet::new(),
        reached_services: BTreeSet::new(),
        checked_memory_accesses: 0,
        break_exits: Vec::new(),
    };

    ctx.check_stmt(ast.body(), &mut env)?;

    // Check return slot does not leak a raw pointer or opaque protected handle!
    if is_pointer_prov(&env.slots[ast.ret_slot()].prov) {
        return Err(OsTypeError::ProvenanceViolation(format!(
            "node `{}` cannot return raw pointer/opaque-handle provenance in return slot {}",
            role.node_name,
            ast.ret_slot()
        )));
    }

    // Post-check role-specific obligations!
    match &role.role {
        NodeRole::Primitive {
            authority_id: _,
            exclusive_state_region: _,
            exported_permit_kind: _,
            allowed_imports: _,
            allows_mmio_volatile: _,
        } => {}
        NodeRole::Composite {
            allowed_imports: _,
            required_protected_sinks,
        } => {
            for req in required_protected_sinks {
                let satisfied = ctx.consumed_permits.iter().any(|tok| {
                    tok.sink_import_id == req.sink_import_id
                        && tok.kind == req.required_permit_kind
                        && tok.authority_import_id == req.required_authority_import_id
                });
                if !satisfied {
                    return Err(OsTypeError::MissingRequiredProtectedSink(format!(
                        "Composite `{}` never invoked required protected sink `{}` with a verified {:?} permit from authority `{}`",
                        role.node_name,
                        req.sink_import_id,
                        req.required_permit_kind,
                        req.required_authority_import_id
                    )));
                }
            }
        }
        NodeRole::Root {
            entry_event_dispatch,
            allowed_imports: _,
            required_services,
        } => {
            for &req_ev in &entry_event_dispatch.required_event_ids {
                if !ctx.dispatched_events.contains(&req_ev) {
                    return Err(OsTypeError::MissingRequiredService(format!(
                        "Root `{}` does not dispatch required event_id {req_ev} on param {}",
                        role.node_name, entry_event_dispatch.event_arg_idx
                    )));
                }
            }
            for &req_svc in required_services {
                if !ctx.reached_services.contains(&req_svc) {
                    return Err(OsTypeError::MissingRequiredService(format!(
                        "Root `{}` never invokes required service SwImportId `{req_svc}`",
                        role.node_name
                    )));
                }
            }
        }
    }

    let portable_prog_blake3 = compute_portable_store_world_prog_blake3(ast).map_err(|e| {
        OsTypeError::InvalidRoleRule(format!("failed hashing portable program: {e}"))
    })?;
    let ssa_blake3 = Blake3Hex::parse(ast.ssa_blake3())
        .map_err(|e| OsTypeError::InvalidRoleRule(format!("invalid ast ssa_blake3: {e}")))?;

    let exclusive_region_cap = match ctx.owned_primitive_region {
        Some((auth_id, reg_spec)) => {
            Some(mint_region_capability(auth_id, reg_spec, portable_prog_blake3)?)
        }
        None => None,
    };

    let dispatched_events: Vec<u64> = ctx.dispatched_events.into_iter().collect();
    let reached_services: Vec<SwImportId> = ctx.reached_services.into_iter().collect();

    let node_check_digest = compute_checked_node_digest(NodeDigestInputs {
        node_name: &role.node_name,
        role_kind,
        portable_prog_blake3: &portable_prog_blake3,
        ssa_blake3: &ssa_blake3,
        exclusive_region_cap: exclusive_region_cap.as_ref(),
        resolved_imports: &ctx.resolved_imports,
        consumed_permits: &ctx.consumed_permits,
        dispatched_events: &dispatched_events,
        reached_services: &reached_services,
    })?;

    Ok(CheckedOsNode {
        node_name: role.node_name.clone(),
        fn_name: ast.fn_name().to_string(),
        role_kind,
        portable_prog_blake3,
        ssa_blake3,
        exclusive_region_cap,
        resolved_imports: ctx.resolved_imports,
        consumed_permits: ctx.consumed_permits,
        dispatched_events,
        reached_services,
        checked_memory_accesses: ctx.checked_memory_accesses,
        node_check_digest,
    })
}

// ============================================================================
// Comprehensive Unit Tests & Astra Track 1A Mandatory Fail-Closed Kill Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nssa_call_ir::CalleeRegistry;
    use crate::nssa_store_world_ir::{
        parse_store_world_ssa, parse_store_world_ssa_with_exact_imports,
        parse_store_world_ssa_with_sw_store, CodeBodySubrange, StoreWorldCalleeOrigin,
        StoreWorldCalleeRecord, StoreWorldCalleeStore, SwLinkCalleeInput, SwLinkInputTable,
        UntrustedSwLinkSpec,
    };
    use crate::pcc_ssa::hash_pcc_text_bytes;

    fn test_spec_id(tag: &str) -> Blake3Hex {
        let h = blake3::hash(tag.as_bytes()).to_hex().to_string();
        Blake3Hex::parse(&h).expect("valid 64-hex test spec id")
    }

    fn cap_region_spec() -> ProtectedRegionSpec {
        ProtectedRegionSpec {
            region_id: "gpu_cap_table".to_string(),
            authority_id: "gpu_cap_authority".to_string(),
            byte_len: 512,
            writable: true,
        }
    }

    fn fb_region_spec() -> ProtectedRegionSpec {
        ProtectedRegionSpec {
            region_id: "gpu_framebuffer".to_string(),
            authority_id: "gpu_fb_sink_authority".to_string(),
            byte_len: 1024,
            writable: true,
        }
    }

    fn build_gpu_authority_and_sink_catalog(
    ) -> (ExactImportCatalog, SwImportId, SwImportId, StoreWorldSsaProgram) {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. GPU Capability Authority Primitive (checks cap table slot, returns 0 on OK or -30).
        let auth_src = r#"
@pre writable_const 0 512
@pre writable_const 1 64
fn gpu_auth_check(buf.u8 %cap_tbl, buf.u8 %req_io, %surf_id: i64, %rights: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c16 = const 16
  %m = const 0x1E0
  %sh = i64.shl %surf_id, 5
  %off = i64.and %sh, %m
  %live = buf.load.u64 %cap_tbl, %off
  %r_off = i64.add %off, %c8
  %stored_rights = buf.load.u64 %cap_tbl, %r_off
  %has_r = i64.and %stored_rights, %rights
  %r_ok = i64.eq %has_r, %rights
  %live_ok = i64.eq %live, 1
  %ok = i64.and %live_ok, %r_ok
  let mut %ret = -30
  if %ok {
    %ret = copy %c0
  } else {
  }
  ret %ret
}
"#;
        let auth_prog = parse_store_world_ssa(auth_src, &reg).expect("parse auth primitive");
        let cap_spec = cap_region_spec();
        let auth_contract = PortableSwContract {
            spec_id: test_spec_id("spec:gpu_auth_check/v1"),
            contract_name: "gpu_auth_check".to_string(),
            arity: 4,
            param_kinds: vec![
                ParamContractKind::ProtectedRegion(cap_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 64 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ],
            entry_pre: auth_prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::ReturnValue {
                authority_id: "gpu_cap_authority".to_string(),
                permit_kind: PermitKind::DrawPermit,
                success_pred: SuccessPredicate::ReturnEqZero,
                required_op_const: None,
                required_mailbox_consts: Vec::new(),
                bound_request_arg_indices: vec![1, 2],
            },
            consumes_permit: None,
        };
        let auth_effects = OwnedEffectSet {
            owned_regions: vec![cap_spec],
            allows_mmio_volatile: false,
            exported_permits: vec![PermitKind::DrawPermit],
            consumed_permits: Vec::new(),
            required_authorities: vec!["gpu_cap_authority".to_string()],
        };

        let mut catalog = ExactImportCatalog::new();
        let auth_id = catalog
            .register("gpu_auth_check", &auth_prog, auth_contract, auth_effects)
            .expect("register gpu_auth_check");

        // 2. Protected Framebuffer Commit Sink (consumes DrawPermit bound to (req_io, surf_id)).
        let sink_src = r#"
@pre writable_const 0 1024
@pre readable_const 1 64
fn gpu_fb_commit(buf.u8 %fb, buf.u8 %req_io, %surf_id: i64, %draw_permit: i64) -> i64 {
  %c0 = const 0
  %rgba = buf.load.u64 %req_io, %c0
  %sh = i64.shl %surf_id, 2
  %off = i64.and %sh, 0x3FC
  buf.store.u32 %fb, %off, %rgba
  ret %c0
}
"#;
        let sink_prog = parse_store_world_ssa(sink_src, &reg).expect("parse fb sink");
        let fb_spec = fb_region_spec();
        let sink_contract = PortableSwContract {
            spec_id: test_spec_id("spec:gpu_fb_commit/v1"),
            contract_name: "gpu_fb_commit".to_string(),
            arity: 4,
            param_kinds: vec![
                ParamContractKind::ProtectedRegion(fb_spec.clone()),
                ParamContractKind::ReadableBuffer { byte_len: 64 },
                ParamContractKind::Scalar,
                ParamContractKind::AffinePermit {
                    kind: PermitKind::DrawPermit,
                },
            ],
            entry_pre: sink_prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: Some(PermitConsumptionSpec {
                permit_arg_idx: 3,
                required_kind: PermitKind::DrawPermit,
                required_authority_id: "gpu_cap_authority".to_string(),
                required_authority_import_id: Some(auth_id),
                bound_request_arg_indices: vec![1, 2],
            }),
        };
        let sink_effects = OwnedEffectSet {
            owned_regions: vec![fb_spec],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: vec![PermitKind::DrawPermit],
            required_authorities: vec!["gpu_cap_authority".to_string()],
        };
        let sink_id = catalog
            .register("gpu_fb_commit", &sink_prog, sink_contract, sink_effects)
            .expect("register gpu_fb_commit");

        (catalog, auth_id, sink_id, auth_prog)
    }

    fn composite_gpu_draw_rule(auth_id: SwImportId, sink_id: SwImportId) -> ProfileNodeRule {
        ProfileNodeRule {
            node_name: "gpu_draw_composite".to_string(),
            role: NodeRole::Composite {
                allowed_imports: vec![auth_id, sink_id],
                required_protected_sinks: vec![ProtectedSinkSpec {
                    sink_import_id: sink_id,
                    required_permit_kind: PermitKind::DrawPermit,
                    required_authority_import_id: auth_id,
                }],
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(cap_region_spec()),
                ParamRole::ProtectedRegion(fb_region_spec()),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        }
    }

    // ------------------------------------------------------------------------
    // Positive Controls
    // ------------------------------------------------------------------------

    #[test]
    fn positive_primitive_accessing_own_exclusive_region_and_real_os_cap_arena() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, _, _, auth_prog) = build_gpu_authority_and_sink_catalog();
        let cap_spec = cap_region_spec();
        let prim_rule = ProfileNodeRule {
            node_name: "gpu_auth_primitive".to_string(),
            role: NodeRole::Primitive {
                authority_id: "gpu_cap_authority".to_string(),
                exclusive_state_region: cap_spec.clone(),
                exported_permit_kind: Some(PermitKind::DrawPermit),
                allowed_imports: Vec::new(),
                allows_mmio_volatile: false,
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(cap_spec.clone()),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let checked = check_os_node(&auth_prog, &prim_rule, &catalog)
            .expect("valid Primitive accessing its own exclusive region MUST pass");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Primitive);
        let region_cap = checked
            .exclusive_region_cap()
            .expect("Primitive MUST receive ProtectedRegionCapability");
        assert_eq!(region_cap.authority_id(), "gpu_cap_authority");
        assert_eq!(region_cap.region(), &cap_spec);
        assert!(checked.checked_memory_accesses() >= 2);

        // Also verify real production `kernels/os/os_cap_arena.nssa` as a Primitive!
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let cap_arena_src =
            std::fs::read_to_string(repo_root.join("kernels/os/os_cap_arena.nssa"))
                .expect("read os_cap_arena.nssa");
        let cap_arena_prog =
            parse_store_world_ssa(&cap_arena_src, &reg).expect("parse os_cap_arena.nssa");
        let arena_spec = ProtectedRegionSpec {
            region_id: "os_cap_arena".to_string(),
            authority_id: "cap_arena_authority".to_string(),
            byte_len: 2048,
            writable: true,
        };
        let arena_rule = ProfileNodeRule {
            node_name: "os_cap_arena_primitive".to_string(),
            role: NodeRole::Primitive {
                authority_id: "cap_arena_authority".to_string(),
                exclusive_state_region: arena_spec.clone(),
                exported_permit_kind: Some(PermitKind::CapabilityGrant),
                allowed_imports: Vec::new(),
                allows_mmio_volatile: false,
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(arena_spec),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let checked_arena = check_os_node(&cap_arena_prog, &arena_rule, &catalog)
            .expect("real production os_cap_arena.nssa MUST pass Primitive role check");
        assert_eq!(checked_arena.role_kind(), CheckedNodeRoleKind::Primitive);
        assert!(checked_arena.exclusive_region_cap().is_some());
    }

    #[test]
    fn positive_composite_calls_authority_checks_rc_and_consumes_affine_permit() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, _) = build_gpu_authority_and_sink_catalog();
        let src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn gpu_draw_service(buf.u8 %cap_handle, buf.u8 %fb_handle, buf.u8 %req_io, %surf_id: i64) -> i64 {{
  %rights = const 4
  %c0 = const 0
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap_handle, %req_io, %surf_id, %rights)
  %ok = i64.eq %rc, %c0
  if %ok {{
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb_handle, %req_io, %surf_id, %rc)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let prog = parse_store_world_ssa_with_exact_imports(&src, &reg, &catalog)
            .expect("parse valid v2 composite");
        assert_eq!(prog.sw_imports().len(), 2);
        assert!(prog.sw_callees().is_empty());

        let rule = composite_gpu_draw_rule(auth_id, sink_id);
        let checked =
            check_os_node(&prog, &rule, &catalog).expect("valid Composite MUST pass check_os_node");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Composite);
        assert!(checked.exclusive_region_cap().is_none());
        assert_eq!(checked.resolved_imports().len(), 2);
        assert_eq!(checked.consumed_permits().len(), 1);
        let tok = &checked.consumed_permits()[0];
        assert_eq!(tok.kind(), &PermitKind::DrawPermit);
        assert_eq!(tok.authority_import_id(), auth_id);
        assert_eq!(tok.sink_import_id(), sink_id);
        assert_eq!(
            tok.checked_success_guard().predicate(),
            SuccessPredicate::ReturnEqZero
        );
    }

    #[test]
    fn positive_mailbox_permit_and_root_event_dispatch() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut catalog = ExactImportCatalog::new();

        let key_spec = ProtectedRegionSpec {
            region_id: "pddb_key_region".to_string(),
            authority_id: "pddb_seal_authority".to_string(),
            byte_len: 256,
            writable: true,
        };
        let auth_src = r#"
@pre writable_const 0 256
@pre writable_const 1 64
fn pddb_seal_auth(buf.u8 %keys, buf.u8 %io, %epoch: i64, %rec_id: i64) -> i64 {
  %c0 = const 0
  %k = buf.load.u64 %keys, %c0
  %tok = i64.xor %k, %rec_id
  buf.store.u64 %io, 32, %tok
  ret %c0
}
"#;
        let auth_prog = parse_store_world_ssa(auth_src, &reg).expect("parse pddb auth");
        let auth_id = catalog
            .register(
                "pddb_seal_auth",
                &auth_prog,
                PortableSwContract {
                    spec_id: test_spec_id("spec:pddb_seal_auth"),
                    contract_name: "pddb_seal_auth".to_string(),
                    arity: 4,
                    param_kinds: vec![
                        ParamContractKind::ProtectedRegion(key_spec.clone()),
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                    ],
                    entry_pre: auth_prog.entry_pre().clone(),
                    produces_permit: PermitProductionSpec::ReturnAndMailboxWord {
                        authority_id: "pddb_seal_authority".to_string(),
                        permit_kind: PermitKind::SealedRecord,
                        success_pred: SuccessPredicate::ReturnEqZero,
                        io_arg_idx: 1,
                        byte_offset: 32,
                        required_op_const: None,
                        required_mailbox_consts: Vec::new(),
                        bound_request_arg_indices: vec![2, 3],
                    },
                    consumes_permit: None,
                },
                OwnedEffectSet {
                    owned_regions: vec![key_spec.clone()],
                    allows_mmio_volatile: false,
                    exported_permits: vec![PermitKind::SealedRecord],
                    consumed_permits: Vec::new(),
                    required_authorities: vec!["pddb_seal_authority".to_string()],
                },
            )
            .expect("register pddb_seal_auth");

        let pub_src = r#"
@pre writable_const 0 64
fn pddb_publish_sink(buf.u8 %out, %epoch: i64, %rec_id: i64, %sealed: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %out, %c0, %rec_id
  ret %c0
}
"#;
        let pub_prog = parse_store_world_ssa(pub_src, &reg).expect("parse pddb sink");
        let pub_id = catalog
            .register(
                "pddb_publish_sink",
                &pub_prog,
                PortableSwContract {
                    spec_id: test_spec_id("spec:pddb_publish_sink"),
                    contract_name: "pddb_publish_sink".to_string(),
                    arity: 4,
                    param_kinds: vec![
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                        ParamContractKind::AffinePermit {
                            kind: PermitKind::SealedRecord,
                        },
                    ],
                    entry_pre: pub_prog.entry_pre().clone(),
                    produces_permit: PermitProductionSpec::None,
                    consumes_permit: Some(PermitConsumptionSpec {
                        permit_arg_idx: 3,
                        required_kind: PermitKind::SealedRecord,
                        required_authority_id: "pddb_seal_authority".to_string(),
                        required_authority_import_id: Some(auth_id),
                        bound_request_arg_indices: vec![1, 2],
                    }),
                },
                OwnedEffectSet {
                    owned_regions: Vec::new(),
                    allows_mmio_volatile: false,
                    exported_permits: Vec::new(),
                    consumed_permits: vec![PermitKind::SealedRecord],
                    required_authorities: vec!["pddb_seal_authority".to_string()],
                },
            )
            .expect("register pddb_publish_sink");

        // Root node using WorldArena [0..256) Protected(key_spec) + [256..320) Scratch(io) + [320..384) Scratch(out)
        let root_src = format!(
            r#"
@pre writable_const 0 512
fn os_step_root(buf.u8 %world, %event_op: i64, %epoch: i64, %rec_id: i64) -> i64 {{
  %p_keys = i64.add %world, 0
  %p_io = i64.add %world, 256
  %p_out = i64.add %world, 320
  let mut %ret = -2
  %is_ev1 = i64.eq %event_op, 1
  if %is_ev1 {{
    %rc = call_sw @pddb_seal_auth#{auth_id}(%p_keys, %p_io, %epoch, %rec_id)
    %ok = i64.eq %rc, 0
    if %ok {{
      %sealed = buf.load.u64 %p_io, 32
      %ret = call_sw @pddb_publish_sink#{pub_id}(%p_out, %epoch, %rec_id, %sealed)
    }} else {{
    }}
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let root_prog = parse_store_world_ssa_with_exact_imports(&root_src, &reg, &catalog)
            .expect("parse root");
        let root_rule = ProfileNodeRule {
            node_name: "os_step_root".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 1,
                    required_event_ids: vec![1],
                },
                allowed_imports: vec![auth_id, pub_id],
                required_services: vec![auth_id, pub_id],
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 512,
                    subregions: vec![
                        ArenaSubregion {
                            start_offset: 0,
                            len_bytes: 256,
                            kind: ArenaSubregionKind::Protected(key_spec),
                        },
                        ArenaSubregion {
                            start_offset: 256,
                            len_bytes: 64,
                            kind: ArenaSubregionKind::Scratch { writable: true },
                        },
                        ArenaSubregion {
                            start_offset: 320,
                            len_bytes: 64,
                            kind: ArenaSubregionKind::Scratch { writable: true },
                        },
                    ],
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let checked = check_os_node(&root_prog, &root_rule, &catalog)
            .expect("valid Root with mailbox permit MUST pass");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Root);
        assert_eq!(checked.dispatched_events(), &[1]);
        assert_eq!(checked.consumed_permits().len(), 1);
        assert_eq!(
            checked.consumed_permits()[0].kind(),
            &PermitKind::SealedRecord
        );
    }

    // ------------------------------------------------------------------------
    // Kill Test 1: Arbitrary i64 / constant / parameter / arithmetic passed as permit -> E_OS_FORGED_PERMIT
    // ------------------------------------------------------------------------

    #[test]
    fn kill_1_forged_permit_from_constant_param_or_arithmetic_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, _) = build_gpu_authority_and_sink_catalog();
        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // (a) Constant 0 forged as DrawPermit
        let const_forge = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn forge_const(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %fake = const 0
  %r = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %fake)
  ret %r
}}
"#
        );
        let p_const = parse_store_world_ssa_with_exact_imports(&const_forge, &reg, &catalog)
            .expect("parse const forge");
        let err_const = check_os_node(&p_const, &rule, &catalog)
            .expect_err("constant passed as permit MUST fail closed");
        assert_eq!(err_const.code(), E_OS_FORGED_PERMIT);

        // (b) Parameter `%surf` forged as DrawPermit
        let param_forge = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn forge_param(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %r = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %surf)
  ret %r
}}
"#
        );
        let p_param = parse_store_world_ssa_with_exact_imports(&param_forge, &reg, &catalog)
            .expect("parse param forge");
        let err_param = check_os_node(&p_param, &rule, &catalog)
            .expect_err("parameter passed as permit MUST fail closed");
        assert_eq!(err_param.code(), E_OS_FORGED_PERMIT);

        // (c) Arithmetic on real permit (`%rc + 0`) strips Permit provenance -> E_OS_FORGED_PERMIT
        let arith_forge = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn forge_arith(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %c0 = const 0
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, %c0
  if %ok {{
    %laundered = i64.add %rc, %c0
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %laundered)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_arith = parse_store_world_ssa_with_exact_imports(&arith_forge, &reg, &catalog)
            .expect("parse arith forge");
        let err_arith = check_os_node(&p_arith, &rule, &catalog)
            .expect_err("arithmetic-laundered permit MUST fail closed");
        assert_eq!(err_arith.code(), E_OS_FORGED_PERMIT);
    }

    // ------------------------------------------------------------------------
    // Kill Test 2: Authority called, error return ignored / denial branch / branch-escape -> E_OS_UNCHECKED_PERMIT_USE
    // ------------------------------------------------------------------------

    #[test]
    fn kill_2_unchecked_permit_use_after_ignored_or_failed_authority_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, _) = build_gpu_authority_and_sink_catalog();
        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // (a) Call authority, completely ignore return value, commit inline!
        let ignored_rc = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn ignore_error(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %r = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  ret %r
}}
"#
        );
        let p_ign = parse_store_world_ssa_with_exact_imports(&ignored_rc, &reg, &catalog)
            .expect("parse ignored_rc");
        let err_ign = check_os_node(&p_ign, &rule, &catalog)
            .expect_err("ignored authority error return MUST fail closed");
        assert_eq!(err_ign.code(), E_OS_UNCHECKED_PERMIT_USE);

        // (b) Use permit on the DENIAL (`else`) branch!
        let denial_branch = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn use_on_denial(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    %ret = const 0
  }} else {{
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  }}
  ret %ret
}}
"#
        );
        let p_denial = parse_store_world_ssa_with_exact_imports(&denial_branch, &reg, &catalog)
            .expect("parse denial_branch");
        let err_denial = check_os_node(&p_denial, &rule, &catalog)
            .expect_err("permit used on denial branch MUST fail closed");
        assert_eq!(err_denial.code(), E_OS_UNCHECKED_PERMIT_USE);

        // (c) Check inside `if`, then commit AFTER branch join (failed path merges back)!
        let post_join = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn use_after_join(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    %nop = const 1
  }} else {{
  }}
  %r = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  ret %r
}}
"#
        );
        let p_join = parse_store_world_ssa_with_exact_imports(&post_join, &reg, &catalog)
            .expect("parse post_join");
        let err_join = check_os_node(&p_join, &rule, &catalog)
            .expect_err("permit escaping branch join MUST fail closed");
        assert_eq!(err_join.code(), E_OS_UNCHECKED_PERMIT_USE);

        // (d) Permit produced only on one branch CANNOT escape `if`/`else` join!
        let branch_escape = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn one_branch_escape(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %p = 0
  if %surf {{
    %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
    %ok = i64.eq %rc, 0
    if %ok {{
      %p = copy %rc
    }} else {{
    }}
  }} else {{
    %p = const 0
  }}
  %r = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %p)
  ret %r
}}
"#
        );
        let p_esc = parse_store_world_ssa_with_exact_imports(&branch_escape, &reg, &catalog)
            .expect("parse branch_escape");
        let err_esc = check_os_node(&p_esc, &rule, &catalog)
            .expect_err("one-branch permit escaping join MUST fail closed");
        assert_eq!(err_esc.code(), E_OS_FORGED_PERMIT);
    }

    // ------------------------------------------------------------------------
    // Kill Test 3: Affine permit consumed twice (direct, copy-aliased, or in loop) -> E_OS_AFFINE_PERMIT_REUSED
    // ------------------------------------------------------------------------

    #[test]
    fn kill_3_affine_permit_double_consumption_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, _) = build_gpu_authority_and_sink_catalog();
        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // (a) Direct double consumption
        let double_use = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn double_consume(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    %r1 = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_dbl = parse_store_world_ssa_with_exact_imports(&double_use, &reg, &catalog)
            .expect("parse double_use");
        let err_dbl = check_os_node(&p_dbl, &rule, &catalog)
            .expect_err("direct double permit consumption MUST fail closed");
        assert_eq!(err_dbl.code(), E_OS_AFFINE_PERMIT_REUSED);

        // (b) Copy-aliased double consumption
        let copy_alias = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn copy_alias_reuse(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %dup = copy %rc
  %ok = i64.eq %rc, 0
  if %ok {{
    %r1 = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %dup)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_alias = parse_store_world_ssa_with_exact_imports(&copy_alias, &reg, &catalog)
            .expect("parse copy_alias");
        let err_alias = check_os_node(&p_alias, &rule, &catalog)
            .expect_err("copy-aliased permit reuse MUST fail closed");
        assert_eq!(err_alias.code(), E_OS_AFFINE_PERMIT_REUSED);

        // (c) Pre-loop permit consumed inside a ForLoop body
        let loop_reuse = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn loop_reuse(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    for %i in 0..2 {{
      %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
    }}
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_loop = parse_store_world_ssa_with_exact_imports(&loop_reuse, &reg, &catalog)
            .expect("parse loop_reuse");
        let err_loop = check_os_node(&p_loop, &rule, &catalog)
            .expect_err("consuming outer-scope permit inside ForLoop MUST fail closed");
        assert_eq!(err_loop.code(), E_OS_AFFINE_PERMIT_REUSED);
    }

    // ------------------------------------------------------------------------
    // Kill Test 4: Composite directly reading/writing protected authority state region -> E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN
    // ------------------------------------------------------------------------

    #[test]
    fn kill_4_composite_direct_protected_region_access_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, _) = build_gpu_authority_and_sink_catalog();
        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // (a) Composite directly loads from `%cap_handle`
        let direct_load = r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn snoop_cap(buf.u8 %cap_handle, buf.u8 %fb_handle, buf.u8 %io, %surf: i64) -> i64 {
  %stolen = buf.load.u64 %cap_handle, 0
  ret %stolen
}
"#;
        let p_load = parse_store_world_ssa_with_exact_imports(direct_load, &reg, &catalog)
            .expect("parse direct_load");
        let err_load = check_os_node(&p_load, &rule, &catalog)
            .expect_err("Composite reading protected region MUST fail closed");
        assert_eq!(err_load.code(), E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN);

        // (b) Composite directly stores into `%fb_handle` bypassing protected sink!
        let direct_store = r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn bypass_fb(buf.u8 %cap_handle, buf.u8 %fb_handle, buf.u8 %io, %surf: i64) -> i64 {
  %c0 = const 0
  %px = const 0xFF00FF00
  buf.store.u32 %fb_handle, %c0, %px
  ret %c0
}
"#;
        let p_store = parse_store_world_ssa_with_exact_imports(direct_store, &reg, &catalog)
            .expect("parse direct_store");
        let err_store = check_os_node(&p_store, &rule, &catalog)
            .expect_err("Composite writing protected region MUST fail closed");
        assert_eq!(err_store.code(), E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN);
    }

    // ------------------------------------------------------------------------
    // Kill Test 5: Overlapping writable buffer slices passed to a `call_sw` -> E_OS_OVERLAPPING_WRITABLE_BORROW
    // ------------------------------------------------------------------------

    #[test]
    fn kill_5_overlapping_writable_buffer_slices_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut catalog = ExactImportCatalog::new();

        let two_buf_src = r#"
@pre writable_const 0 16
@pre writable_const 1 16
fn copy_two_bufs(buf.u8 %a, buf.u8 %b) -> i64 {
  %v = buf.load.u64 %a, 0
  buf.store.u64 %b, 0, %v
  ret %v
}
"#;
        let two_buf_prog = parse_store_world_ssa(two_buf_src, &reg).expect("parse two_buf");
        let two_buf_id = catalog
            .register(
                "copy_two_bufs",
                &two_buf_prog,
                PortableSwContract {
                    spec_id: test_spec_id("spec:copy_two_bufs"),
                    contract_name: "copy_two_bufs".to_string(),
                    arity: 2,
                    param_kinds: vec![
                        ParamContractKind::WritableBuffer { byte_len: 16 },
                        ParamContractKind::WritableBuffer { byte_len: 16 },
                    ],
                    entry_pre: two_buf_prog.entry_pre().clone(),
                    produces_permit: PermitProductionSpec::None,
                    consumes_permit: None,
                },
                OwnedEffectSet::default(),
            )
            .expect("register copy_two_bufs");

        let comp_rule = ProfileNodeRule {
            node_name: "overlap_tester".to_string(),
            role: NodeRole::Composite {
                allowed_imports: vec![two_buf_id],
                required_protected_sinks: Vec::new(),
            },
            param_roles: vec![ParamRole::ScratchBuffer {
                len_bytes: 64,
                writable: true,
            }],
            allow_pure_builtins: false,
        };

        // (a) Identical writable pointer `(%buf, %buf)` -> E_OS_OVERLAPPING_WRITABLE_BORROW
        let same_ptr = format!(
            r#"
@pre writable_const 0 64
fn overlap_same(buf.u8 %buf) -> i64 {{
  %r = call_sw @copy_two_bufs#{two_buf_id}(%buf, %buf)
  ret %r
}}
"#
        );
        let p_same = parse_store_world_ssa_with_exact_imports(&same_ptr, &reg, &catalog)
            .expect("parse same_ptr");
        let err_same = check_os_node(&p_same, &comp_rule, &catalog)
            .expect_err("identical writable args MUST fail closed");
        assert_eq!(err_same.code(), E_OS_OVERLAPPING_WRITABLE_BORROW);

        // (b) Partially overlapping writable slices `[0..16)` and `[8..24)` -> E_OS_OVERLAPPING_WRITABLE_BORROW
        let partial_overlap = format!(
            r#"
@pre writable_const 0 64
fn overlap_partial(buf.u8 %buf) -> i64 {{
  %p2 = i64.add %buf, 8
  %r = call_sw @copy_two_bufs#{two_buf_id}(%buf, %p2)
  ret %r
}}
"#
        );
        let p_part = parse_store_world_ssa_with_exact_imports(&partial_overlap, &reg, &catalog)
            .expect("parse partial_overlap");
        let err_part = check_os_node(&p_part, &comp_rule, &catalog)
            .expect_err("partially overlapping writable slices MUST fail closed");
        assert_eq!(err_part.code(), E_OS_OVERLAPPING_WRITABLE_BORROW);

        // (c) Disjoint writable slices `[0..16)` and `[16..32)` -> ACCEPTED!
        let disjoint_ok = format!(
            r#"
@pre writable_const 0 64
fn disjoint_slices(buf.u8 %buf) -> i64 {{
  %p2 = i64.add %buf, 16
  %r = call_sw @copy_two_bufs#{two_buf_id}(%buf, %p2)
  ret %r
}}
"#
        );
        let p_ok = parse_store_world_ssa_with_exact_imports(&disjoint_ok, &reg, &catalog)
            .expect("parse disjoint_ok");
        check_os_node(&p_ok, &comp_rule, &catalog)
            .expect("provably disjoint writable slices [0..16) and [16..32) MUST succeed");
    }

    // ------------------------------------------------------------------------
    // Kill Test 6: Short 8-hex prefix or wrong-domain selector in ExactImportCatalog -> E_OS_INVALID_IMPORT_SELECTOR
    // ------------------------------------------------------------------------

    #[test]
    fn kill_6_short_prefix_and_wrong_domain_selectors_rejected() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (mut catalog, auth_id, sink_id, auth_prog) = build_gpu_authority_and_sink_catalog();
        let entry = catalog
            .resolve_exact(&auth_id)
            .expect("resolve exact SwImportId");
        let full_hex = auth_id.to_hex();
        let prefix_8 = &full_hex[..8];
        let prefix_16 = &full_hex[..16];
        let uppercase_64 = full_hex.to_ascii_uppercase();
        let wrong_prog_hex = bytes_to_hex(entry.canonical_child_prog_blake3());
        let wrong_contract_hex = bytes_to_hex(entry.portable_contract_blake3());
        let wrong_effects_hex = bytes_to_hex(entry.owned_effects_blake3());
        let wrong_v1_ssa_hex = entry.legacy_v1_ssa_blake3().as_str().to_string();
        let fake_v1_raw =
            Blake3Hex::parse(&blake3::hash(b"legacy-v1-raw-bytes").to_hex()).expect("hex");
        catalog.record_legacy_wrong_domain_hash(fake_v1_raw.clone(), "legacy-v1-raw-text");

        for bad_sel in [
            prefix_8,
            prefix_16,
            uppercase_64.as_str(),
            "gpu_auth_check",
            wrong_prog_hex.as_str(),
            wrong_contract_hex.as_str(),
            wrong_effects_hex.as_str(),
            wrong_v1_ssa_hex.as_str(),
            fake_v1_raw.as_str(),
        ] {
            let err = catalog
                .resolve_selector(bad_sel)
                .expect_err("short prefix or wrong-domain selector MUST fail closed");
            assert_eq!(
                err.code(),
                E_OS_INVALID_IMPORT_SELECTOR,
                "selector `{bad_sel}` returned wrong error: {err}"
            );
        }

        // Exact 64-hex selector succeeds.
        assert_eq!(
            catalog
                .resolve_selector(&full_hex)
                .expect("exact 64-hex SwImportId MUST resolve")
                .import_id(),
            auth_id
        );

        // Parsing `.nssa` with 8-hex prefix MUST also fail closed with E_OS_INVALID_IMPORT_SELECTOR!
        let short_prefix_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn bad_prefix(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rc = call_sw @gpu_auth_check#{prefix_8}(%cap, %io, %surf, 4)
  ret %rc
}}
"#
        );
        let parse_err =
            parse_store_world_ssa_with_exact_imports(&short_prefix_src, &reg, &catalog)
                .expect_err("8-hex prefix in call_sw MUST fail closed");
        assert_eq!(parse_err.code, E_OS_INVALID_IMPORT_SELECTOR);

        // Legacy v1-parsed program passed to check_os_node MUST be rejected with E_OS_INVALID_IMPORT_SELECTOR!
        let fake_bytes = [0x55u8, 0x48, 0x89, 0xe5, 0x5d, 0xc3];
        let raw_b3 = blake3::hash(&fake_bytes).to_hex().to_string();
        let text_b3 = hash_pcc_text_bytes(&fake_bytes);
        let rec = StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: auth_prog.depth(),
                lean_module: "LegacyMod".to_string(),
                lean_callee_fn: "LegacyMod_fn".to_string(),
                lean_contract_theorem: "LegacyMod_c".to_string(),
                lean_frame_theorem: "LegacyMod_f".to_string(),
                lean_resource_theorem: "LegacyMod_r".to_string(),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(auth_prog.clone()),
            },
            program: format!("ssa:{}", auth_prog.fn_name()),
            canonical_name: auth_prog.fn_name().to_string(),
            depth: auth_prog.depth(),
            arity: auth_prog.arity(),
            frame_bytes: auth_prog.frame_bytes(),
            static_stack_bytes: auth_prog.static_stack_bound_bytes(),
            isa_required: auth_prog.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(auth_prog.ssa_blake3()).expect("ssa"),
            stmt_blake3: blake3::hash(b"legacy-stmt").to_hex().to_string(),
            raw_text_blake3: Blake3Hex::parse(&raw_b3).expect("raw"),
            text_blake3: Blake3Hex::parse(&text_b3).expect("text"),
            text_bytes: fake_bytes.to_vec(),
            text_hex: bytes_to_hex(&fake_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: fake_bytes.len() as u64,
            }],
            entry_pre: auth_prog.entry_pre().clone(),
            independent_kernel_verified: false,
            trust_model: "unpinned-dev".to_string(),
            export_blake3: None,
            semantics_closure_blake3: "aa".repeat(32),
            dependency_sw_hashes: Vec::new(),
        };
        let mut legacy_store = StoreWorldCalleeStore::new();
        legacy_store.register_record(rec).expect("register v1");
        let legacy_caller_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn legacy_caller(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rc = call_sw @gpu_auth_check#{raw_b3}(%cap, %io, %surf, 4)
  ret %rc
}}
"#
        );
        let legacy_ast =
            parse_store_world_ssa_with_sw_store(&legacy_caller_src, &reg, Some(&legacy_store))
                .expect("parse legacy v1 caller");
        let rule = composite_gpu_draw_rule(auth_id, sink_id);
        let err_v1 = check_os_node(&legacy_ast, &rule, &catalog)
            .expect_err("legacy v1 sw_callees MUST be rejected by check_os_node");
        assert_eq!(err_v1.code(), E_OS_INVALID_IMPORT_SELECTOR);
    }

    // ------------------------------------------------------------------------
    // Kill Test 7 & Additional Hardening: Provenance Cast, Pre-Wrap Math Bounds,
    // Request-Binding / TOCTOU Mismatch, Untrusted Link DTO Split, and Zero-Deserialize Hygiene
    // ------------------------------------------------------------------------

    #[test]
    fn kill_7_provenance_cast_prewrap_bounds_request_mismatch_and_link_dto_split() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, auth_id, sink_id, auth_prog) = build_gpu_authority_and_sink_catalog();
        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // (a) Integer-to-pointer cast -> E_OS_PROVENANCE_VIOLATION
        let int_cast_src = r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn int_to_ptr(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {
  %addr = const 0x200000
  %v = buf.load.u64 %addr, 0
  ret %v
}
"#;
        let p_cast = parse_store_world_ssa_with_exact_imports(int_cast_src, &reg, &catalog)
            .expect("parse int_cast");
        let err_cast = check_os_node(&p_cast, &rule, &catalog)
            .expect_err("integer-to-pointer cast MUST fail closed");
        assert_eq!(err_cast.code(), E_OS_PROVENANCE_VIOLATION);

        // (b) Wrapping offset + access width checked in mathematical integers BEFORE wrap -> E_OS_OFFSET_WRAP_OR_OOB
        let wrap_src = r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn wrap_oob(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {
  %huge = const 0xFFFFFFFFFFFFFFFC
  %v = buf.load.u64 %io, %huge
  ret %v
}
"#;
        let p_wrap = parse_store_world_ssa_with_exact_imports(wrap_src, &reg, &catalog)
            .expect("parse wrap_oob");
        let err_wrap = check_os_node(&p_wrap, &rule, &catalog)
            .expect_err("wrapping offset+width MUST fail closed before u64 wrap");
        assert_eq!(err_wrap.code(), E_OS_OFFSET_WRAP_OR_OOB);

        // (c) Permit issued for `%surf`, sink commits DIFFERENT surface `%other_surf` -> E_OS_PERMIT_REQUEST_MISMATCH
        let wrong_surface_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn wrong_surface(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  %other_surf = i64.add %surf, 1
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %other_surf, %rc)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_wrong_surf =
            parse_store_world_ssa_with_exact_imports(&wrong_surface_src, &reg, &catalog)
                .expect("parse wrong_surface");
        let err_wrong_surf = check_os_node(&p_wrong_surf, &rule, &catalog)
            .expect_err("permit issued for another surface MUST fail closed");
        assert_eq!(err_wrong_surf.code(), E_OS_PERMIT_REQUEST_MISMATCH);

        // (d) Request buffer `%io` mutated BETWEEN authority check and sink commit (TOCTOU!) -> E_OS_PERMIT_REQUEST_MISMATCH
        let toctou_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn toctou_req_mutate(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rights = const 4
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, %rights)
  %ok = i64.eq %rc, 0
  if %ok {{
    %evil = const 0xDEAD0000
    buf.store.u64 %io, 0, %evil
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_toctou = parse_store_world_ssa_with_exact_imports(&toctou_src, &reg, &catalog)
            .expect("parse toctou");
        let err_toctou = check_os_node(&p_toctou, &rule, &catalog)
            .expect_err("TOCTOU mutation of bound request buffer MUST fail closed");
        assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);

        // (e) Untrusted link-only DTO split (`SwLinkCalleeInput` / `SwLinkInputTable`) carries
        //     ZERO proof flags/digests and resolves exact SwImportId without fabricating records!
        let bytes = vec![0x55u8, 0x48, 0x89, 0xe5, 0x31, 0xc0, 0x5d, 0xc3];
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &auth_prog,
            text_bytes: bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: Some(auth_id.to_blake3_hex()),
        })
        .expect("construct untrusted SwLinkCalleeInput without proof fields");
        let mut link_table = SwLinkInputTable::new();
        link_table
            .register(link_in.clone())
            .expect("register link input");
        link_table
            .verify_recursive_dependencies()
            .expect("verify recursive link dependencies");
        let resolved = link_table
            .resolve_exact_import_id(&auth_id.to_hex(), 4)
            .expect("resolve exact SwImportId in SwLinkInputTable");
        assert_eq!(resolved, &link_in);
        // Short 8-hex prefix MUST fail closed in SwLinkInputTable too!
        let short_err = link_table
            .resolve_exact_import_id(&auth_id.to_hex()[..8], 4)
            .expect_err("8-hex prefix in SwLinkInputTable MUST fail closed");
        assert_eq!(short_err.code, E_OS_INVALID_IMPORT_SELECTOR);

        // (f) Static hygiene verification: authority-bearing types MUST NOT derive or impl Deserialize!
        let this_src = include_str!("os_roles.rs");
        let non_comment_lines: Vec<&str> = this_src
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .collect();
        let code_only = non_comment_lines.join("\n");
        for ty in [
            "pub struct CheckedOsNode",
            "pub struct SwImportId",
            "pub struct PermitToken",
            "pub struct ProtectedRegionCapability",
            "pub struct SwImportEntry",
        ] {
            let pos = code_only
                .find(ty)
                .unwrap_or_else(|| panic!("expected `{ty}` in os_roles.rs"));
            let prefix_start = pos.saturating_sub(240);
            let header_window = &code_only[prefix_start..pos];
            assert!(
                !header_window.contains("Deserialize"),
                "TCB invariant violation: `{ty}` MUST NOT derive Deserialize"
            );
            let ty_name = ty.trim_start_matches("pub struct ");
            assert!(
                !code_only.contains(&format!("Deserialize for {ty_name}")),
                "TCB invariant violation: `{ty_name}` MUST NOT implement Deserialize"
            );
        }
    }

    #[test]
    fn adversarial_wrong_permit_kind_stale_check_branch_reuse_and_opaque_laundering() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (mut catalog, auth_id, sink_id, auth_prog) = build_gpu_authority_and_sink_catalog();

        // Register a second authority minting `CreditToken` (NOT `DrawPermit`!)
        let credit_spec = ProtectedRegionSpec {
            region_id: "nvme_ring_ctrl".to_string(),
            authority_id: "nvme_credit_authority".to_string(),
            byte_len: 256,
            writable: true,
        };
        let credit_src = r#"
@pre writable_const 0 256
@pre writable_const 1 64
fn nvme_credit_auth(buf.u8 %ring, buf.u8 %io, %qid: i64, %n: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %ring, %c0
  ret %c0
}
"#;
        let credit_prog = parse_store_world_ssa(credit_src, &reg).expect("parse credit_prog");
        let credit_id = catalog
            .register(
                "nvme_credit_auth",
                &credit_prog,
                PortableSwContract {
                    spec_id: test_spec_id("spec:nvme_credit_auth"),
                    contract_name: "nvme_credit_auth".to_string(),
                    arity: 4,
                    param_kinds: vec![
                        ParamContractKind::ProtectedRegion(credit_spec.clone()),
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                    ],
                    entry_pre: credit_prog.entry_pre().clone(),
                    produces_permit: PermitProductionSpec::ReturnValue {
                        authority_id: "nvme_credit_authority".to_string(),
                        permit_kind: PermitKind::CreditToken,
                        success_pred: SuccessPredicate::ReturnEqZero,
                        required_op_const: None,
                        required_mailbox_consts: Vec::new(),
                        bound_request_arg_indices: vec![1, 2],
                    },
                    consumes_permit: None,
                },
                OwnedEffectSet {
                    owned_regions: vec![credit_spec.clone()],
                    allows_mmio_volatile: false,
                    exported_permits: vec![PermitKind::CreditToken],
                    consumed_permits: Vec::new(),
                    required_authorities: vec!["nvme_credit_authority".to_string()],
                },
            )
            .expect("register credit authority");

        // 1. Wrong permit kind (checked CreditToken passed where DrawPermit required) -> E_OS_FORGED_PERMIT
        let wrong_kind_src = format!(
            r#"
@pre writable_const 0 256
@pre writable_const 1 1024
@pre writable_const 2 64
fn wrong_permit_kind(buf.u8 %ring, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  let mut %ret = -30
  %cr = call_sw @nvme_credit_auth#{credit_id}(%ring, %io, %surf, 1)
  %ok = i64.eq %cr, 0
  if %ok {{
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %cr)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_wk = parse_store_world_ssa_with_exact_imports(&wrong_kind_src, &reg, &catalog)
            .expect("parse wrong_kind");
        let wk_rule = ProfileNodeRule {
            node_name: "wrong_kind_comp".to_string(),
            role: NodeRole::Composite {
                allowed_imports: vec![credit_id, sink_id],
                required_protected_sinks: Vec::new(),
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(credit_spec),
                ParamRole::ProtectedRegion(fb_region_spec()),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let err_wk = check_os_node(&p_wk, &wk_rule, &catalog)
            .expect_err("CreditToken passed to DrawPermit sink MUST fail closed");
        assert_eq!(err_wk.code(), E_OS_FORGED_PERMIT);

        let rule = composite_gpu_draw_rule(auth_id, sink_id);

        // 2. Stale check condition (`%ok` checked `%rc1`, sink receives unchecked `%rc2`) -> E_OS_UNCHECKED_PERMIT_USE
        let stale_check_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn stale_check(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  let mut %ret = -30
  %rc1 = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, 4)
  %ok = i64.eq %rc1, 0
  %rc2 = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, 4)
  if %ok {{
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc2)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_stale = parse_store_world_ssa_with_exact_imports(&stale_check_src, &reg, &catalog)
            .expect("parse stale_check");
        let err_stale = check_os_node(&p_stale, &rule, &catalog)
            .expect_err("stale check condition reused for fresh unchecked permit MUST fail closed");
        assert_eq!(err_stale.code(), E_OS_UNCHECKED_PERMIT_USE);

        // 3. Branch-conditional consume + post-join re-consume -> E_OS_AFFINE_PERMIT_REUSED
        let branch_reuse_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn branch_then_post_reuse(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  let mut %ret = -30
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, 4)
  %ok = i64.eq %rc, 0
  if %ok {{
    if %surf {{
      %r1 = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
    }} else {{
    }}
    %ret = call_sw @gpu_fb_commit#{sink_id}(%fb, %io, %surf, %rc)
  }} else {{
  }}
  ret %ret
}}
"#
        );
        let p_breuse = parse_store_world_ssa_with_exact_imports(&branch_reuse_src, &reg, &catalog)
            .expect("parse branch_reuse");
        let err_breuse = check_os_node(&p_breuse, &rule, &catalog)
            .expect_err("permit consumed on one arm then consumed again post-join MUST fail closed");
        assert_eq!(err_breuse.code(), E_OS_AFFINE_PERMIT_REUSED);

        // 4. OpaqueHandle laundering via bitwise op OR storing permit into RAM -> E_OS_PROVENANCE_VIOLATION
        let xor_launder_src = r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn launder_opaque(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {
  %x = i64.xor %cap, 0
  ret %x
}
"#;
        let p_xor = parse_store_world_ssa_with_exact_imports(xor_launder_src, &reg, &catalog)
            .expect("parse xor_launder");
        let err_xor = check_os_node(&p_xor, &rule, &catalog)
            .expect_err("bitwise arithmetic on OpaqueHandle MUST fail closed");
        assert_eq!(err_xor.code(), E_OS_PROVENANCE_VIOLATION);

        let store_permit_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn spill_permit_to_ram(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, 4)
  buf.store.u64 %io, 0, %rc
  ret 0
}}
"#
        );
        let p_spill = parse_store_world_ssa_with_exact_imports(&store_permit_src, &reg, &catalog)
            .expect("parse spill_permit");
        let err_spill = check_os_node(&p_spill, &rule, &catalog)
            .expect_err("storing Permit into RAM (POD-only violation) MUST fail closed");
        assert_eq!(err_spill.code(), E_OS_PROVENANCE_VIOLATION);

        // 5. SwImportId alpha-invariance & sensitivity to contract/effects changes
        let auth_renamed_src = r#"
@pre writable_const 0 512
@pre writable_const 1 64
fn gpu_auth_check_alpha_renamed(buf.u8 %tbl, buf.u8 %mb, %sid: i64, %rts: i64) -> i64 {
  %z = const 0
  %e = const 8
  %s16 = const 16
  %mask = const 0x1E0
  %s = i64.shl %sid, 5
  %o = i64.and %s, %mask
  %lv = buf.load.u64 %tbl, %o
  %ro = i64.add %o, %e
  %sr = buf.load.u64 %tbl, %ro
  %hr = i64.and %sr, %rts
  %rok = i64.eq %hr, %rts
  %lok = i64.eq %lv, 1
  %all_ok = i64.and %lok, %rok
  let mut %out = -30
  if %all_ok {
    %out = copy %z
  } else {
  }
  ret %out
}
"#;
        let renamed_prog =
            parse_store_world_ssa(auth_renamed_src, &reg).expect("parse alpha-renamed auth");
        let orig_entry = catalog.resolve_exact(&auth_id).expect("orig entry");
        let renamed_id = SwImportId::derive(
            &renamed_prog,
            orig_entry.contract(),
            orig_entry.owned_effects(),
        )
        .expect("derive alpha-renamed SwImportId");
        assert_eq!(
            renamed_id, auth_id,
            "SwImportId MUST be alpha-invariant to variable & function renaming"
        );
        let mut altered_effects = orig_entry.owned_effects().clone();
        altered_effects.allows_mmio_volatile = true;
        let altered_id = SwImportId::derive(&auth_prog, orig_entry.contract(), &altered_effects)
            .expect("derive altered SwImportId");
        assert_ne!(
            altered_id, auth_id,
            "SwImportId MUST change whenever owned_effects change"
        );

        // 6. Missing required protected sink -> E_OS_MISSING_REQUIRED_SINK
        let no_sink_src = format!(
            r#"
@pre writable_const 0 512
@pre writable_const 1 1024
@pre writable_const 2 64
fn skips_sink(buf.u8 %cap, buf.u8 %fb, buf.u8 %io, %surf: i64) -> i64 {{
  %rc = call_sw @gpu_auth_check#{auth_id}(%cap, %io, %surf, 4)
  ret %rc
}}
"#
        );
        let p_nosink = parse_store_world_ssa_with_exact_imports(&no_sink_src, &reg, &catalog)
            .expect("parse no_sink");
        let err_nosink = check_os_node(&p_nosink, &rule, &catalog)
            .expect_err("Composite omitting required protected sink MUST fail closed");
        assert_eq!(err_nosink.code(), E_OS_MISSING_REQUIRED_SINK);

        // 7. Root directly reading protected WorldArena subregion -> E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN
        let bad_root_src = r#"
@pre writable_const 0 512
fn bad_root_snoop(buf.u8 %world, %op: i64) -> i64 {
  %stolen = buf.load.u64 %world, 0
  ret %stolen
}
"#;
        let p_broot = parse_store_world_ssa_with_exact_imports(bad_root_src, &reg, &catalog)
            .expect("parse bad_root");
        let broot_rule = ProfileNodeRule {
            node_name: "bad_root".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 1,
                    required_event_ids: Vec::new(),
                },
                allowed_imports: Vec::new(),
                required_services: Vec::new(),
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 512,
                    subregions: vec![ArenaSubregion {
                        start_offset: 0,
                        len_bytes: 256,
                        kind: ArenaSubregionKind::Protected(ProtectedRegionSpec {
                            region_id: "cap_sub".to_string(),
                            authority_id: "cap_auth".to_string(),
                            byte_len: 256,
                            writable: true,
                        }),
                    }],
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let err_broot = check_os_node(&p_broot, &broot_rule, &catalog)
            .expect_err("Root directly reading protected WorldArena subregion MUST fail closed");
        assert_eq!(err_broot.code(), E_OS_PROTECTED_REGION_ACCESS_FORBIDDEN);
    }

    // ------------------------------------------------------------------------
    // Step 2: Operation-Specific Permit Guard (`required_op_const`), Static
    // Mailbox Invariants (`required_mailbox_consts`), and Non-Empty Request
    // Binding (Eliminating the Empty-Slice Escape Hatch + IO-Buf TOCTOU)
    // ------------------------------------------------------------------------

    fn build_step2_cap_and_nvme_catalog(
        sink_bound_request_arg_indices: Vec<usize>,
    ) -> (
        ExactImportCatalog,
        SwImportId,
        SwImportId,
        ProtectedRegionSpec,
        ProtectedRegionSpec,
    ) {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let cap_spec = ProtectedRegionSpec {
            region_id: "cap_arena".to_string(),
            authority_id: "cap_arena_authority".to_string(),
            byte_len: 2048,
            writable: true,
        };
        let nvme_spec = ProtectedRegionSpec {
            region_id: "nvme_state".to_string(),
            authority_id: "nvme_queue_authority".to_string(),
            byte_len: 4096,
            writable: true,
        };

        let cap_src = r#"
@pre writable_const 0 2048
@pre writable_const 1 128
fn cap_arena_mock(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %w = buf.load.u64 %arena, %c0
  %sch = buf.load.u64 %io, 16
  %eq = i64.eq %op, 2
  let mut %ret = -30
  if %eq {
    %ok = i64.eq %sch, 5
    if %ok {
      %ret = copy %c0
    } else {
    }
  } else {
    %ret = copy %c0
  }
  ret %ret
}
"#;
        let cap_prog = parse_store_world_ssa(cap_src, &reg).expect("parse cap_arena_mock");
        let cap_contract = PortableSwContract {
            spec_id: test_spec_id("spec:cap_arena_op2_blk/v1"),
            contract_name: "os_cap_arena_blk_check".to_string(),
            arity: 4,
            param_kinds: vec![
                ParamContractKind::ProtectedRegion(cap_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ],
            entry_pre: cap_prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::ReturnValue {
                authority_id: "cap_arena_authority".to_string(),
                permit_kind: PermitKind::CapabilityGrant,
                success_pred: SuccessPredicate::ReturnEqZero,
                required_op_const: Some((2, 2)),
                required_mailbox_consts: vec![
                    MailboxWordInvariant::exact(1, 16, 5),
                    MailboxWordInvariant::in_range(1, 24, 1, 2),
                ],
                bound_request_arg_indices: vec![1],
            },
            consumes_permit: None,
        };
        let cap_effects = OwnedEffectSet {
            owned_regions: vec![cap_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: vec![PermitKind::CapabilityGrant],
            consumed_permits: Vec::new(),
            required_authorities: vec!["cap_arena_authority".to_string()],
        };

        let mut catalog = ExactImportCatalog::new();
        let cap_id = catalog
            .register("os_cap_arena_exec", &cap_prog, cap_contract, cap_effects)
            .expect("register cap_arena_mock");

        let nvme_src = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn nvme_queue_mock(buf.u8 %state, buf.u8 %io, %sub_op: i64, %permit: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %state, %c0
  %next = i64.add %cur, 1
  buf.store.u64 %state, %c0, %next
  buf.store.u64 %io, 112, %next
  ret %c0
}
"#;
        let nvme_prog = parse_store_world_ssa(nvme_src, &reg).expect("parse nvme_queue_mock");
        let nvme_contract = PortableSwContract {
            spec_id: test_spec_id("spec:nvme_queue_permit_sink/v1"),
            contract_name: "os_nvme_queue_exec".to_string(),
            arity: 4,
            param_kinds: vec![
                ParamContractKind::ProtectedRegion(nvme_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::AffinePermit {
                    kind: PermitKind::CapabilityGrant,
                },
            ],
            entry_pre: nvme_prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: Some(PermitConsumptionSpec {
                permit_arg_idx: 3,
                required_kind: PermitKind::CapabilityGrant,
                required_authority_id: "cap_arena_authority".to_string(),
                required_authority_import_id: Some(cap_id),
                bound_request_arg_indices: sink_bound_request_arg_indices,
            }),
        };
        let nvme_effects = OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: vec![PermitKind::CapabilityGrant],
            required_authorities: vec!["cap_arena_authority".to_string()],
        };
        let nvme_id = catalog
            .register("os_nvme_queue_exec", &nvme_prog, nvme_contract, nvme_effects)
            .expect("register nvme_queue_mock");

        (catalog, cap_id, nvme_id, cap_spec, nvme_spec)
    }

    fn step2_root_rule(
        cap_id: SwImportId,
        nvme_id: SwImportId,
        cap_spec: ProtectedRegionSpec,
        nvme_spec: ProtectedRegionSpec,
    ) -> ProfileNodeRule {
        ProfileNodeRule {
            node_name: "os_step_root_nvme_auth_exec".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 2,
                    required_event_ids: vec![0, 3],
                },
                allowed_imports: vec![cap_id, nvme_id],
                required_services: vec![cap_id, nvme_id],
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 16384,
                    subregions: vec![
                        ArenaSubregion {
                            start_offset: 0,
                            len_bytes: 2048,
                            kind: ArenaSubregionKind::Protected(cap_spec),
                        },
                        ArenaSubregion {
                            start_offset: 8192,
                            len_bytes: 4096,
                            kind: ArenaSubregionKind::Protected(nvme_spec),
                        },
                    ],
                },
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        }
    }

    #[test]
    fn positive_step2_op2_check_mailbox_invariants_and_io_buf_binding_passes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, cap_id, nvme_id, cap_spec, nvme_spec) =
            build_step2_cap_and_nvme_catalog(vec![1]);
        let rule = step2_root_rule(cap_id, nvme_id, cap_spec, nvme_spec);

        // event=0 calls op=1 (MINT, produces NO permit — allowed for cap management),
        // event=3 stores scheme=5 and rights in {1, 2}, calls op=2 (CHECK), checks rc==0,
        // and passes unmodified %io + permit to nvme_queue_mock!
        let root_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn os_step_root_nvme_auth_exec(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %mint_rc = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 1, 0)
    %ret = copy %mint_rc
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      %opcode = buf.load.u64 %io, 32
      let mut %req_right = 1
      %is_wr = i64.eq %opcode, 1
      if %is_wr {{
        %req_right = 2
      }} else {{
      }}
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, %req_right
      %permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
        %ret = copy %permit
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let prog = parse_store_world_ssa_with_exact_imports(&root_src, &reg, &catalog)
            .expect("parse valid step2 root");
        let checked = check_os_node(&prog, &rule, &catalog)
            .expect("valid op=2 CHECK with scheme=5, rights in 1..=2, unmodified io_buf MUST pass");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Root);
        assert_eq!(checked.consumed_permits().len(), 1);
        assert_eq!(
            checked.consumed_permits()[0].kind(),
            &PermitKind::CapabilityGrant
        );
    }

    #[test]
    fn negative_step2_forged_permit_via_mint_attenuate_revoke_nonconst_op_and_bad_mailbox_rejected()
    {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, cap_id, nvme_id, cap_spec, nvme_spec) =
            build_step2_cap_and_nvme_catalog(vec![1]);
        let rule = step2_root_rule(cap_id, nvme_id, cap_spec, nvme_spec);

        // 1. Forging permit via MINT(1), ATTENUATE(3), REVOKE(4) MUST fail with E_OS_FORGED_PERMIT!
        for (op_name, op_val) in [("mint", 1i64), ("attenuate", 3i64), ("revoke", 4i64)] {
            let src = format!(
                r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn forge_via_{op_name}(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 2
      %fake_permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, {op_val}, 0)
      %ok = i64.eq %fake_permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %fake_permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
            );
            let prog = parse_store_world_ssa_with_exact_imports(&src, &reg, &catalog)
                .expect("parse forge_via_op");
            let err = check_os_node(&prog, &rule, &catalog).expect_err(&format!(
                "forging permit via {op_name} (op={op_val}) MUST fail closed"
            ));
            assert_eq!(
                err.code(),
                E_OS_FORGED_PERMIT,
                "{op_name} must fail with E_OS_FORGED_PERMIT, got {err}"
            );
        }

        // 2. Non-constant `op` (`%arg` parameter passed as op) -> E_OS_FORGED_PERMIT!
        let nonconst_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn forge_nonconst_op(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 2
      %fake_permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, %arg, 0)
      %ok = i64.eq %fake_permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %fake_permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let p_nonconst = parse_store_world_ssa_with_exact_imports(&nonconst_src, &reg, &catalog)
            .expect("parse nonconst_op");
        let err_nonconst = check_os_node(&p_nonconst, &rule, &catalog)
            .expect_err("non-constant op MUST NOT produce permit");
        assert_eq!(err_nonconst.code(), E_OS_FORGED_PERMIT);

        // 3. Wrong mailbox scheme (scheme=1 GPU instead of 5 BLK) -> E_OS_FORGED_PERMIT!
        let wrong_scheme_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn wrong_mailbox_scheme(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 1
      buf.store.u64 %io, 24, 2
      %fake_permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %fake_permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %fake_permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let p_wrong_scheme =
            parse_store_world_ssa_with_exact_imports(&wrong_scheme_src, &reg, &catalog)
                .expect("parse wrong_scheme");
        let err_wrong_scheme = check_os_node(&p_wrong_scheme, &rule, &catalog)
            .expect_err("wrong mailbox scheme MUST NOT produce permit");
        assert_eq!(err_wrong_scheme.code(), E_OS_FORGED_PERMIT);

        // 4. Invalid mailbox rights (rights=0 outside 1..=2) -> E_OS_FORGED_PERMIT!
        let zero_rights_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn zero_mailbox_rights(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 0
      %fake_permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %fake_permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %fake_permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let p_zero_rights =
            parse_store_world_ssa_with_exact_imports(&zero_rights_src, &reg, &catalog)
                .expect("parse zero_rights");
        let err_zero_rights = check_os_node(&p_zero_rights, &rule, &catalog)
            .expect_err("zero mailbox rights MUST NOT produce permit");
        assert_eq!(err_zero_rights.code(), E_OS_FORGED_PERMIT);

        // 5. TOCTOU mutation of `io_buf` between op=2 CHECK and sink -> E_OS_PERMIT_REQUEST_MISMATCH!
        let toctou_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn toctou_io_buf_mutate(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 1
      %permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        // Malicious TOCTOU write mutating opcode in io_buf from READ to WRITE after CHECK!
        buf.store.u64 %io, 32, 1
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let p_toctou = parse_store_world_ssa_with_exact_imports(&toctou_src, &reg, &catalog)
            .expect("parse toctou");
        let err_toctou = check_os_node(&p_toctou, &rule, &catalog)
            .expect_err("TOCTOU io_buf write between CHECK and sink MUST fail closed");
        assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);
    }

    #[test]
    fn negative_step2_empty_consumer_bound_request_arg_indices_escape_hatch_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        // Authority binds arg 1 (`io_buf`), while consumer attempts to pass empty `vec![]`!
        let (catalog, cap_id, nvme_id, cap_spec, nvme_spec) =
            build_step2_cap_and_nvme_catalog(Vec::new());
        let rule = step2_root_rule(cap_id, nvme_id, cap_spec, nvme_spec);

        let src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn empty_consumer_binding(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 2
      %permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let prog = parse_store_world_ssa_with_exact_imports(&src, &reg, &catalog)
            .expect("parse empty_consumer_binding");
        let err = check_os_node(&prog, &rule, &catalog).expect_err(
            "empty consumer bound_request_arg_indices against request-bound permit MUST fail closed",
        );
        assert_eq!(err.code(), E_OS_PERMIT_REQUEST_MISMATCH);
    }

    #[test]
    fn step2_sw_import_id_commits_to_required_op_const_and_mailbox_invariants() {
        let (catalog, cap_id, _, _, _) = build_step2_cap_and_nvme_catalog(vec![1]);
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let cap_src = r#"
@pre writable_const 0 2048
@pre writable_const 1 128
fn cap_arena_mock(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %w = buf.load.u64 %arena, %c0
  %sch = buf.load.u64 %io, 16
  %eq = i64.eq %op, 2
  let mut %ret = -30
  if %eq {
    %ok = i64.eq %sch, 5
    if %ok {
      %ret = copy %c0
    } else {
    }
  } else {
    %ret = copy %c0
  }
  ret %ret
}
"#;
        let cap_prog = parse_store_world_ssa(cap_src, &reg).expect("parse cap_prog");
        let entry = catalog.resolve_exact(&cap_id).expect("resolve cap_id");

        let mut c_diff_op = entry.contract().clone();
        if let PermitProductionSpec::ReturnValue {
            authority_id: _,
            permit_kind: _,
            success_pred: _,
            ref mut required_op_const,
            required_mailbox_consts: _,
            bound_request_arg_indices: _,
        } = c_diff_op.produces_permit
        {
            *required_op_const = Some((2, 1));
        }
        let id_diff_op = SwImportId::derive(&cap_prog, &c_diff_op, entry.owned_effects())
            .expect("derive diff_op");
        assert_ne!(
            id_diff_op, cap_id,
            "SwImportId MUST change when required_op_const changes"
        );

        let mut c_diff_mb = entry.contract().clone();
        if let PermitProductionSpec::ReturnValue {
            authority_id: _,
            permit_kind: _,
            success_pred: _,
            required_op_const: _,
            ref mut required_mailbox_consts,
            bound_request_arg_indices: _,
        } = c_diff_mb.produces_permit
        {
            required_mailbox_consts[0] = MailboxWordInvariant::exact(1, 16, 1);
        }
        let id_diff_mb = SwImportId::derive(&cap_prog, &c_diff_mb, entry.owned_effects())
            .expect("derive diff_mb");
        assert_ne!(
            id_diff_mb, cap_id,
            "SwImportId MUST change when required_mailbox_consts changes"
        );
    }

    #[test]
    fn negative_p1_25_break_if_dirty_range_and_mailbox_followed_by_clean_code_fails() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, cap_id, nvme_id, cap_spec, nvme_spec) =
            build_step2_cap_and_nvme_catalog(vec![1]);
        let rule = step2_root_rule(cap_id, nvme_id, cap_spec, nvme_spec);

        // (a1) break_if exits loop while %idx is OOB (512 >= 128), followed by dead clean `%idx = 0`.
        let break_oob_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn break_oob_after_loop(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %idx = 0
  let mut %ret = 0
  %n = const 4
  for %i in 0..%n {{
    %idx = 512
    break_if %event
    %idx = 0
  }}
  buf.store.u64 %io, %idx, %ret
  ret %ret
}}
"#
        );
        let p_oob = parse_store_world_ssa_with_exact_imports(&break_oob_src, &reg, &catalog)
            .expect("parse break_oob_after_loop");
        let err_oob = check_os_node(&p_oob, &rule, &catalog)
            .expect_err("break_if with dirty OOB index followed by dead clean code MUST fail");
        assert_eq!(err_oob.code(), E_OS_OFFSET_WRAP_OR_OOB);

        // (a2) break_if exits loop after writing scheme=99 (violating MailboxWordInvariant scheme==5),
        // followed by dead clean write scheme=5 before calling cap_arena_exec!
        let break_mb_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn break_mailbox_invariant(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %ret = 0
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 1
      %n = const 4
      for %i in 0..%n {{
        buf.store.u64 %io, 16, 99
        break_if %arg
        buf.store.u64 %io, 16, 5
      }}
      %permit = call_sw @os_cap_arena_exec#{cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_exec#{nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let p_mb = parse_store_world_ssa_with_exact_imports(&break_mb_src, &reg, &catalog)
            .expect("parse break_mailbox_invariant");
        let err_mb = check_os_node(&p_mb, &rule, &catalog)
            .expect_err("break_if violating MailboxWordInvariant followed by clean write MUST fail");
        assert_eq!(err_mb.code(), E_OS_FORGED_PERMIT);
    }

    #[test]
    fn negative_p1_25_two_hop_shift_register_oob_on_iter3_fails() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let (catalog, cap_id, nvme_id, cap_spec, nvme_spec) =
            build_step2_cap_and_nvme_catalog(vec![1]);
        let rule = step2_root_rule(cap_id, nvme_id, cap_spec, nvme_spec);

        // 2-hop shift register: a <- b <- c <- 512.
        // Iteration 0: writes io[0] (ok), shifts c=512
        // Iteration 1: writes io[0] (ok), shifts b=512
        // Iteration 2: writes io[0] (ok), shifts a=512
        // Iteration 3: writes io[512] -> OOB on 128-byte %io!
        let shift_src = r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn shift_reg_oob(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {
  let mut %a = 0
  let mut %b = 0
  let mut %c = 0
  %bad = const 512
  %z = const 0
  %n = const 8
  for %i in 0..%n {
    buf.store.u64 %io, %a, %z
    %a = copy %b
    %b = copy %c
    %c = copy %bad
  }
  ret %z
}
"#;
        let p_shift = parse_store_world_ssa_with_exact_imports(shift_src, &reg, &catalog)
            .expect("parse shift_reg_oob");
        let err_shift = check_os_node(&p_shift, &rule, &catalog)
            .expect_err("2-hop shift register writing OOB on iteration 3 MUST fail closed");
        assert_eq!(err_shift.code(), E_OS_OFFSET_WRAP_OR_OOB);
    }
}
