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
        OsTypeError::InvalidRoleRule(format!(
            "canonical encoding length {label}={val} exceeds u32"
        ))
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
        let canonical_child_prog_blake3 = compute_portable_store_world_prog_blake3(child_prog)
            .map_err(|e| {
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
                    if !matches!(
                        param_kinds.get(*op_arg_idx),
                        Some(ParamContractKind::Scalar)
                    ) {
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
                    if !matches!(
                        param_kinds.get(*op_arg_idx),
                        Some(ParamContractKind::Scalar)
                    ) {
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
        let sorted_auths: BTreeSet<&str> =
            required_authorities.iter().map(String::as_str).collect();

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
        let legacy_v1_ssa = Blake3Hex::parse(child_prog.ssa_blake3())
            .map_err(|e| OsTypeError::InvalidRoleRule(format!("invalid child ssa_blake3: {e}")))?;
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
    pub fn record_legacy_wrong_domain_hash(
        &mut self,
        digest: Blake3Hex,
        domain_label: &'static str,
    ) {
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
    Scalar {
        min: u64,
        max: u64,
    },
    ScratchBuffer {
        len_bytes: u64,
        writable: bool,
    },
    ProtectedRegion(ProtectedRegionSpec),
    WorldArena {
        len_bytes: u64,
        subregions: Vec<ArenaSubregion>,
    },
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
    pub const TOP: Self = Self {
        lo: 0,
        hi: u64::MAX,
    };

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

    fn invalidate_mailbox_overlap(env: &mut FlowEnv, base_id: u32, write_lo: u128, write_hi: u128) {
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
                    (
                        Some(PermitLifecycle::CheckedLive(ga)),
                        Some(PermitLifecycle::CheckedLive(gb)),
                    ) if ga == gb => PermitLifecycle::CheckedLive(ga.clone()),
                    (
                        Some(PermitLifecycle::CheckedLive(ga)),
                        Some(PermitLifecycle::CheckedLive(_)),
                    ) => PermitLifecycle::CheckedLive(ga.clone()),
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
            .filter_map(|(&key, &ra)| {
                b.mailbox_word_ranges
                    .get(&key)
                    .map(|&rb| (key, ra.join(rb)))
            })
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
            } => Err(OsTypeError::ProvenanceViolation(format!(
                "pointer arithmetic on opaque protected-region handle `{region_id}` is forbidden"
            ))),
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
                                    if self
                                        .owns_protected_region(&spec.authority_id, &spec.region_id)
                                    {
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
                        if let Some(r) = lr.intersect(U64Range {
                            lo: 0,
                            hi: c.saturating_sub(1),
                        }) {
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
                    if let Some(r) = rr.intersect(U64Range {
                        lo: 0,
                        hi: c.saturating_sub(1),
                    }) {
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
        for (i, (&arg_slot, param_kind)) in args.iter().zip(contract.param_kinds.iter()).enumerate()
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
                    let (base_id, lo, hi) = extract_buffer_call_view(
                        prov,
                        *byte_len,
                        false,
                        entry.diagnostic_label(),
                        i,
                    )?;
                    views.push((i, base_id, false, lo, hi));
                }
                ParamContractKind::WritableBuffer { byte_len } => {
                    let (base_id, lo, hi) = extract_buffer_call_view(
                        prov,
                        *byte_len,
                        true,
                        entry.diagnostic_label(),
                        i,
                    )?;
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
        let (permit_id, kind, authority_import_id, authority_id, producer_call_site) = match &env
            .slots[permit_slot]
            .prov
        {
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
                for (slot_idx, (prev_s, next_s)) in cur_entry
                    .slots
                    .iter()
                    .zip(next_entry.slots.iter_mut())
                    .enumerate()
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

fn add_direct_branch_permit_effects(permit_id: u64, pred: SuccessPredicate, fact: &mut CondFact) {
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
    let access_hi = ((u128::from(base_off.hi)).saturating_add(u128::from(idx.hi)))
        .saturating_add(u128::from(width_bytes));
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
    if noble_verified_cores::ssa_core::check_os_role_capability_rights(
        1,
        u64::from(!role.node_name.trim().is_empty()),
        !role.node_name.trim().is_empty(),
    )
    .is_err()
    {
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
    let mut world_arena_entries: Vec<(u32, WorldArenaLayout)> =
        Vec::with_capacity(role.param_roles.len());
    let mut initial_slots: Vec<SlotState> = Vec::with_capacity(ast.num_slots());
    let mut initial_epoch_entries: Vec<(u32, u64)> = Vec::with_capacity(role.param_roles.len());
    let mut next_value_id = 1u64;
    let mut primitive_region_present = false;

    for (idx, prole) in role.param_roles.iter().enumerate() {
        let idx_u32 = u32::try_from(idx)
            .map_err(|_| OsTypeError::InvalidRoleRule(format!("param index {idx} exceeds u32")))?;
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
        Some((auth_id, reg_spec)) => Some(mint_region_capability(
            auth_id,
            reg_spec,
            portable_prog_blake3,
        )?),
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
