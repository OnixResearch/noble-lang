#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Mantle Store (`snix` + `casita`) Compatibility & Castore Optimization Core.
//!
//! Zero OS syscalls, zero `std`, zero `libc`, zero `iroh`, zero `tokio`, zero `#[allow(...)]`.
//! Compiles identically on bare-metal Ring-0 targets (`x86_64-unknown-none`, `aarch64-unknown-none`,
//! `riscv64gc-unknown-none-elf`) and host platforms.
//!
//! Security & TCB Trust Boundary (Noble Never-Regress #1 & #16):
//! - `casita-trusted-public-keys` policy checks in this `#![no_std]` zero-extra-crypto-dep crate
//!   validate file structure, key count/size bounds, RFC 4648 base64 32-byte key decoding, and
//!   trusted key-name membership; cryptographic Ed25519 signature verification is performed by
//!   Mantle's `crunch-store` host daemon. Neither policy membership nor a Mantle Ed25519 signature
//!   **EVER** grants Noble execution admission.
//! - Execution admission (`VerifiedImplSlot::admit`) strictly requires a sealed Noble
//!   `AdmissionReceipt` constructed from `noble_verify_core::evidence::AdmissionCapability`
//!   and `ProvenBound`.
//! - Concrete capability views (`MantleOutputLookup`, `MantleDiscoveryView`, `MantleRootRegistry`)
//!   separate read-only lookup, untrusted discovery, and verified root/slot publication at the
//!   Rust type level.
//!
//! Honest On-Disk Wire & Framing Boundary:
//! - Matches Mantle (`OnixResearch/mantle`) exact `store-identity.json` (`mantle-store-state-v1`/`v2`),
//!   explicit `snix` / `casita` capability profiles (`max_root_changes = Some(1024)`), root naming
//!   (`mantle/outputs/<40-hex>`, `mantle/castore/<64-hex>`), exact 2-entry envelope structure,
//!   `casita-trusted-public-keys` format, and fail-closed error prefixes.
//! - Uses Noble's self-contained deterministic 59-byte `NOBLE-MANTLE-CN1` castore node framing
//!   (rather than `snix_castore::Node` postcard encoding), Noble's `MantleOutputPathInfo`
//!   (`noble-mantle-output-pathinfo/v1`) content-hash-bound envelope metadata (rather than Nix
//!   `snix_store::PathInfo` NAR metadata), and Noble's `MantleRetentionInterest` records under
//!   `retention-interests/<abi_id>.json` (rather than Mantle's `crunch-gc-core::InterestRecord`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::str::FromStr;

use noble_verify_core::evidence::ExecutionModel;
use noble_verify_core::resource_bound::{
    compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, InputParamRange,
    ProvenBound, ResourceUnit, E_BOUND_ACCOUNTING_MISMATCH, E_BOUND_DOMAIN_MISMATCH,
    E_BOUND_UNIT_MISMATCH,
};
use serde::{Deserialize, Serialize};

use crate::core::{
    encode_hex_lower, reject_duplicate_json_keys, AbiId, Blake3Hex32, ContractId, CoreError,
    EligibilityRejection, InstalledSlotReceipt, PreferenceDecision, SelectionBasis, SpecId,
    TextHash, VerifiedImplSlot, E_STORE_CONTRACT_OR_ABI_MISMATCH, MAX_BUNDLE_BYTES,
};
use crate::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};

/// Legacy v1 state schema (`store-identity.json` without `backend` field, unambiguously `Snix`).
pub const MANTLE_STORE_STATE_SCHEMA_V1: &str = "mantle-store-state-v1";
/// Current v2 state schema (`store-identity.json` with explicit `backend` field).
pub const MANTLE_STORE_STATE_SCHEMA_V2: &str = "mantle-store-state-v2";
/// Canonical state identity file name inside a Mantle state directory.
pub const MANTLE_STORE_IDENTITY_FILE_NAME: &str = "store-identity.json";
/// Canonical Casita trust policy file name inside a Mantle state directory.
pub const MANTLE_TRUST_FILE_NAME: &str = "casita-trusted-public-keys";
/// Maximum allowed byte length of `casita-trusted-public-keys` (64 KiB).
pub const MANTLE_MAX_TRUST_FILE_BYTES: usize = 65_536;
/// Maximum allowed Ed25519 verifying keys in `casita-trusted-public-keys`.
pub const MANTLE_MAX_TRUST_KEYS: usize = 64;
/// Casita's atomic root-change bound per conditional publication batch.
pub const MANTLE_CASITA_MAX_ROOT_CHANGES: usize = 1024;
/// Canonical Mantle output root namespace prefix (`mantle/outputs/<40-hex>`).
pub const MANTLE_OUTPUT_ROOT_PREFIX: &str = "mantle/outputs/";
/// Canonical Mantle castore root namespace prefix (`mantle/castore/<64-hex>`).
pub const MANTLE_CASTORE_ROOT_PREFIX: &str = "mantle/castore/";
/// Canonical Mantle retention-interest directory name.
pub const MANTLE_RETENTION_INTERESTS_DIR: &str = "retention-interests";
/// Canonical Mantle retention-interest schema version.
pub const MANTLE_INTEREST_SCHEMA_VERSION: u32 = 1;

/// Hard bound on chunk count in a single chunked castore blob manifest.
pub const MAX_CASTORE_CHUNKS: usize = 512;
/// Default newline-aligned chunk target size for Option B proof deduplication (64 KiB).
pub const DEFAULT_CASTORE_CHUNK_BYTES: usize = 65_536;
/// Hard bound on a single serialized `MantleCastoreNode` (`node.postcard`) envelope file.
pub const MAX_CASTORE_NODE_BYTES: usize = 512;
/// Hard bound on a single castore node payload size (64 MiB).
pub const MAX_CASTORE_PAYLOAD_BYTES: u64 = 64 * 1024 * 1024;
/// Hard bound on `store-identity.json` file size (64 KiB).
pub const MAX_MANTLE_IDENTITY_BYTES: usize = 65_536;
/// Hard bound on `MantleRetentionInterest.owner` byte length.
pub const MAX_RETENTION_OWNER_BYTES: usize = 256;
/// Hard bound on `MantleRetentionInterest.reason` byte length.
pub const MAX_RETENTION_REASON_BYTES: usize = 256;
/// Hard bound on `MantleRetentionInterest.logical_path` byte length.
pub const MAX_RETENTION_PATH_BYTES: usize = 4_096;
/// Hard bound on pinned roots in one `MantleRetentionInterest`.
pub const MAX_RETENTION_PINNED_ROOTS: usize = 1024;
/// Hard bound on serialized `MantleRetentionInterest` JSON bytes (128 KiB).
pub const MAX_RETENTION_INTEREST_BYTES: usize = 128 * 1024;
/// Hard bound on a single Ed25519 key name in `casita-trusted-public-keys`.
pub const MAX_TRUST_KEY_NAME_BYTES: usize = 128;
/// Hard bound on total root changes submitted to `plan_casita_publication_batches`.
pub const MAX_MANTLE_BATCH_PLAN_ROOTS: usize = 16_384;
/// Schema tag for chunked Option B proof / blob manifests stored in castore.
pub const MANTLE_CHUNKED_BLOB_MANIFEST_SCHEMA: &str = "noble-mantle-chunked-blob/v1";
/// Schema tag for persisted cross-restart active-slot incumbent metadata (`noble-index/active-meta/<abi_id>.json`).
pub const MANTLE_ACTIVE_SLOT_META_SCHEMA: &str = "noble-mantle-active-slot/v1";
/// Hard bound on serialized `MantleActiveSlotMetadata` JSON bytes (64 KiB).
pub const MAX_ACTIVE_SLOT_META_BYTES: usize = 64 * 1024;
/// Hard bound on parameter count in a persisted `MantleInputDomain`.
pub const MAX_INPUT_DOMAIN_PARAMS: usize = 64;
/// Schema tag for Mantle `crunch-store` bridge export manifests.
pub const MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA: &str = "noble-mantle-crunch-bridge/v1";
/// Hard bound on exported slots or retention interests inside one `MantleCrunchBridgeExport`.
pub const MAX_BRIDGE_EXPORT_SLOTS: usize = 4096;
/// Hard bound on exported castore or output roots inside one `MantleCrunchBridgeExport`.
pub const MAX_BRIDGE_EXPORT_ROOTS: usize = 16_384;
/// Hard bound on serialized `MantleCrunchBridgeExport` JSON bytes (8 MiB).
pub const MAX_BRIDGE_EXPORT_BYTES: usize = 8 * 1024 * 1024;
/// Schema tag for recipe-indexed castore realization cache pointers (`noble-index/recipes/<recipe_blake3>.json`).
pub const MANTLE_RECIPE_CACHE_POINTER_SCHEMA: &str = "noble-mantle-recipe-cache-ptr/v1";
/// Hard bound on serialized `MantleRecipeCachePointer` JSON bytes (16 KiB).
pub const MAX_RECIPE_CACHE_POINTER_BYTES: usize = 16 * 1024;

const MANTLE_CASTORE_NODE_MAGIC: [u8; 16] = *b"NOBLE-MANTLE-CN1";
const MANTLE_CASTORE_NODE_VERSION: u8 = 1;
const MANTLE_CASTORE_NODE_ENCODED_LEN: usize = 16 + 1 + 1 + 1 + 8 + 32;

// ---------------------------------------------------------------------------
// Closed Error Enum (Exact Mantle Error Prefixes)
// ---------------------------------------------------------------------------

/// Closed fail-closed error enum carrying exact Mantle store diagnostic prefixes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MantleError {
    /// Unknown or undeclared backend string (`store-backend-unknown: ...`).
    StoreBackendUnknown(String),
    /// Requested backend conflicts with recorded state identity (`store-backend-mismatch: ...`).
    StoreBackendMismatch {
        requested: MantleStoreBackend,
        declared: String,
    },
    /// Structural backend identity conflict (`store-backend-mismatch: ...`).
    StoreBackendMismatchDetail(String),
    /// Logical prefix, trust policy ID, or schema mismatch (`store-identity-mismatch: ...`).
    StoreIdentityMismatch(String),
    /// Backend does not support overlay composition (`<backend>-overlay-unsupported: ...`).
    OverlayUnsupported { backend: MantleStoreBackend },
    /// Required `casita-trusted-public-keys` policy is absent (`casita-trust-policy-missing: ...`).
    CasitaTrustPolicyMissing(String),
    /// Trust policy file is malformed, empty, symlinked, or oversized (`casita-trust-policy-invalid: ...`).
    CasitaTrustPolicyInvalid(String),
    /// Unsigned admission requested on a backend that forbids it (`casita-trust-unsigned-unsupported: ...`).
    CasitaTrustUnsignedUnsupported(String),
    /// Signer is not authorized by `casita-trusted-public-keys` (`casita-signer-untrusted: ...`).
    CasitaSignerUntrusted(String),
    /// Same root mapped to conflicting target digests or existing content differs (`casita-root-conflict: ...`).
    CasitaRootConflict(String),
    /// Atomic batch exceeded Casita's 1,024-root limit (`casita-batch-limit: ...`).
    CasitaBatchLimit { count: usize, max: usize },
    /// Envelope directory or node/content integrity check failed (`casita-envelope-invalid: ...`).
    CasitaEnvelopeInvalid(String),
    /// Requested root directory does not exist (`casita-root-missing: ...`).
    CasitaRootMissing(String),
    /// Retention interest validation or serialization error.
    RetentionInterestInvalid(String),
    /// Chunked blob splitting or reassembly verification failure.
    ChunkingInvalid(String),
    /// Underlying `noble-store-core` validation error.
    Core(CoreError),
}

impl fmt::Display for MantleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StoreBackendUnknown(value) => write!(f, "store-backend-unknown: {value}"),
            Self::StoreBackendMismatch {
                requested,
                declared,
            } => write!(
                f,
                "store-backend-mismatch: requested {}, state declares {}",
                requested.as_str(),
                declared
            ),
            Self::StoreBackendMismatchDetail(msg) => write!(f, "store-backend-mismatch: {msg}"),
            Self::StoreIdentityMismatch(msg) => write!(f, "store-identity-mismatch: {msg}"),
            Self::OverlayUnsupported { backend } => write!(
                f,
                "{}-overlay-unsupported: backend cannot compose base stores",
                backend.as_str()
            ),
            Self::CasitaTrustPolicyMissing(msg) => {
                write!(f, "casita-trust-policy-missing: {msg}")
            }
            Self::CasitaTrustPolicyInvalid(msg) => {
                write!(f, "casita-trust-policy-invalid: {msg}")
            }
            Self::CasitaTrustUnsignedUnsupported(msg) => {
                write!(f, "casita-trust-unsigned-unsupported: {msg}")
            }
            Self::CasitaSignerUntrusted(msg) => write!(f, "casita-signer-untrusted: {msg}"),
            Self::CasitaRootConflict(msg) => write!(f, "casita-root-conflict: {msg}"),
            Self::CasitaBatchLimit { count, max } => {
                write!(
                    f,
                    "casita-batch-limit: {count} roots exceed Casita atomic batch limit {max}"
                )
            }
            Self::CasitaEnvelopeInvalid(msg) => write!(f, "casita-envelope-invalid: {msg}"),
            Self::CasitaRootMissing(msg) => write!(f, "casita-root-missing: {msg}"),
            Self::RetentionInterestInvalid(msg) => {
                write!(f, "retention-interest-invalid: {msg}")
            }
            Self::ChunkingInvalid(msg) => write!(f, "castore-chunk-invalid: {msg}"),
            Self::Core(err) => write!(f, "{err}"),
        }
    }
}

impl core::error::Error for MantleError {}

impl From<CoreError> for MantleError {
    fn from(err: CoreError) -> Self {
        Self::Core(err)
    }
}

impl From<MantleError> for StoreError {
    fn from(err: MantleError) -> Self {
        Self::Storage(err.to_string())
    }
}

// ---------------------------------------------------------------------------
// 1. Mantle Store Backends, Capability Profiles & State Identity
// ---------------------------------------------------------------------------

/// Statically declared Mantle backend capability profile; unsupported paths fail closed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct MantleBackendCapabilityProfile {
    pub overlay_composition: bool,
    pub atomic_batch_import: bool,
    pub rust_unit_cache: bool,
    pub unsigned_admission: bool,
    /// Backend-level atomic root-change bound; `None` means unbounded by backend.
    pub max_root_changes: Option<usize>,
}

/// Closed Mantle store backend selector (`snix` or `casita`).
///
/// Never inferred from environment variables, directory contents, or build features.
#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MantleStoreBackend {
    #[serde(rename = "snix")]
    Snix,
    #[serde(rename = "casita")]
    Casita,
}

impl MantleStoreBackend {
    /// Canonical lowercase Mantle backend string.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Snix => "snix",
            Self::Casita => "casita",
        }
    }

    /// Parse a strictly canonical Mantle backend selector, failing closed on unknown values.
    pub fn parse_str(value: &str) -> Result<Self, MantleError> {
        match value {
            "snix" => Ok(Self::Snix),
            "casita" => Ok(Self::Casita),
            other => Err(MantleError::StoreBackendUnknown(other.to_string())),
        }
    }

    /// Return the exact static capability profile matching `OnixResearch/mantle`.
    #[must_use]
    pub const fn profile(self) -> MantleBackendCapabilityProfile {
        match self {
            Self::Snix => MantleBackendCapabilityProfile {
                overlay_composition: true,
                atomic_batch_import: true,
                rust_unit_cache: true,
                unsigned_admission: true,
                max_root_changes: None,
            },
            Self::Casita => MantleBackendCapabilityProfile {
                overlay_composition: false,
                atomic_batch_import: true,
                rust_unit_cache: true,
                unsigned_admission: false,
                max_root_changes: Some(MANTLE_CASITA_MAX_ROOT_CHANGES),
            },
        }
    }

    /// Gate overlay composition against the backend's declared capability profile.
    pub fn require_overlay_composition(self) -> Result<(), MantleError> {
        if self.profile().overlay_composition {
            return Ok(());
        }
        Err(MantleError::OverlayUnsupported { backend: self })
    }

    /// Gate unsigned store admission against the backend's declared capability profile.
    pub fn require_unsigned_admission(self) -> Result<(), MantleError> {
        if self.profile().unsigned_admission {
            return Ok(());
        }
        Err(MantleError::CasitaTrustUnsignedUnsupported(format!(
            "backend `{}` requires signed custody policy ({MANTLE_TRUST_FILE_NAME})",
            self.as_str()
        )))
    }
}

impl FromStr for MantleStoreBackend {
    type Err = MantleError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse_str(s)
    }
}

impl fmt::Display for MantleStoreBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// On-disk `store-identity.json` record matching `OnixResearch/mantle`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleStoreIdentityRecord {
    pub schema: String,
    pub logical_prefix: String,
    pub trust_policy_id: String,
    /// Absent only in legacy `mantle-store-state-v1` records, which unambiguously select `Snix`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub backend: Option<String>,
}

impl MantleStoreIdentityRecord {
    /// Construct a canonical `mantle-store-state-v2` identity record.
    pub fn new_v2(
        backend: MantleStoreBackend,
        logical_prefix: impl Into<String>,
        trust_policy_id: impl Into<String>,
    ) -> Result<Self, MantleError> {
        let logical_prefix = logical_prefix.into();
        let trust_policy_id = trust_policy_id.into();
        validate_logical_prefix(&logical_prefix)?;
        validate_trust_policy_id(&trust_policy_id)?;
        Ok(Self {
            schema: MANTLE_STORE_STATE_SCHEMA_V2.to_string(),
            logical_prefix,
            trust_policy_id,
            backend: Some(backend.as_str().to_string()),
        })
    }

    /// Parse `store-identity.json` bytes with bounded size and strict duplicate-key rejection.
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_MANTLE_IDENTITY_BYTES {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "store-identity.json size {} exceeds maximum {MAX_MANTLE_IDENTITY_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::StoreIdentityMismatch(err.to_string()))?;
        serde_json::from_slice(raw)
            .map_err(|err| MantleError::StoreIdentityMismatch(format!("malformed json: {err}")))
    }

    /// Serialize canonically for atomic persistence.
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        let Self {
            schema,
            logical_prefix,
            trust_policy_id,
            backend,
        } = self;
        validate_logical_prefix(logical_prefix)?;
        validate_trust_policy_id(trust_policy_id)?;
        let _ = (schema, backend);
        let bytes = serde_json::to_vec_pretty(self).map_err(|err| {
            MantleError::StoreIdentityMismatch(format!("serialize store-identity.json: {err}"))
        })?;
        if bytes.len() > MAX_MANTLE_IDENTITY_BYTES {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "serialized store-identity.json size {} exceeds maximum {MAX_MANTLE_IDENTITY_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }
}

/// Outcome of validating an observed `store-identity.json` against caller requirements.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MantleIdentityValidationDecision {
    /// No `store-identity.json` was observed; caller may initialize a new v2 record.
    BindNew,
    /// Observed `store-identity.json` matches requested backend, prefix, and trust policy ID.
    ReuseExisting,
}

fn validate_logical_prefix(prefix: &str) -> Result<(), MantleError> {
    if prefix.is_empty() || prefix.len() > MAX_RETENTION_PATH_BYTES || !prefix.starts_with('/') {
        return Err(MantleError::StoreIdentityMismatch(format!(
            "logical_prefix `{prefix}` must be a non-empty absolute path"
        )));
    }
    if prefix.bytes().any(|b| b == 0 || b < 0x20 || b == 0x7f) {
        return Err(MantleError::StoreIdentityMismatch(
            "logical_prefix contains forbidden control characters".to_string(),
        ));
    }
    for segment in prefix.split('/').skip(1) {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "logical_prefix `{prefix}` contains non-canonical segment"
            )));
        }
    }
    Ok(())
}

fn validate_trust_policy_id(trust_policy_id: &str) -> Result<(), MantleError> {
    if trust_policy_id.is_empty() || trust_policy_id.len() > MAX_RETENTION_OWNER_BYTES {
        return Err(MantleError::StoreIdentityMismatch(
            "trust_policy_id must be non-empty and <= 256 bytes".to_string(),
        ));
    }
    if trust_policy_id
        .bytes()
        .any(|b| b == 0 || b < 0x20 || b == 0x7f)
    {
        return Err(MantleError::StoreIdentityMismatch(
            "trust_policy_id contains forbidden control characters".to_string(),
        ));
    }
    Ok(())
}

/// Validate an observed `store-identity.json` record against requested backend & logical identity.
///
/// Fails closed with exact Mantle prefixes:
/// - `store-backend-unknown: ...`
/// - `store-backend-mismatch: requested <sel>, state declares <rec>`
/// - `store-identity-mismatch: ...`
pub fn validate_mantle_store_identity(
    observed: Option<&MantleStoreIdentityRecord>,
    requested_backend: MantleStoreBackend,
    requested_logical_prefix: &str,
    requested_trust_policy_id: &str,
) -> Result<MantleIdentityValidationDecision, MantleError> {
    validate_logical_prefix(requested_logical_prefix)?;
    validate_trust_policy_id(requested_trust_policy_id)?;

    let Some(record) = observed else {
        return Ok(MantleIdentityValidationDecision::BindNew);
    };

    let MantleStoreIdentityRecord {
        schema,
        logical_prefix,
        trust_policy_id,
        backend,
    } = record;

    let observed_backend = match (schema.as_str(), backend.as_deref()) {
        (MANTLE_STORE_STATE_SCHEMA_V1, None) => MantleStoreBackend::Snix,
        (MANTLE_STORE_STATE_SCHEMA_V1, Some(explicit)) => {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "legacy schema `{MANTLE_STORE_STATE_SCHEMA_V1}` must not declare backend `{explicit}`"
            )));
        }
        (MANTLE_STORE_STATE_SCHEMA_V2, Some(explicit)) => MantleStoreBackend::parse_str(explicit)?,
        (MANTLE_STORE_STATE_SCHEMA_V2, None) => {
            return Err(MantleError::StoreBackendMismatchDetail(
                "missing backend in mantle-store-state-v2".to_string(),
            ));
        }
        (other_schema, _) => {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "unsupported store identity schema `{other_schema}`"
            )));
        }
    };

    if observed_backend != requested_backend {
        return Err(MantleError::StoreBackendMismatch {
            requested: requested_backend,
            declared: observed_backend.as_str().to_string(),
        });
    }

    if logical_prefix != requested_logical_prefix || trust_policy_id != requested_trust_policy_id {
        return Err(MantleError::StoreIdentityMismatch(format!(
            "requested prefix={requested_logical_prefix} trust={requested_trust_policy_id}, observed prefix={logical_prefix} trust={trust_policy_id}"
        )));
    }

    Ok(MantleIdentityValidationDecision::ReuseExisting)
}

// ---------------------------------------------------------------------------
// 2. Exact Mantle Root Naming & Canonical Castore Node Envelopes
// ---------------------------------------------------------------------------

/// Format a 20-byte store-path digest as a canonical Mantle output root (`mantle/outputs/<40-hex>`).
#[must_use]
pub fn mantle_output_root_name(digest20: &[u8; 20]) -> String {
    format!("{MANTLE_OUTPUT_ROOT_PREFIX}{}", encode_hex_lower(digest20))
}

/// Strictly parse and validate a canonical Mantle output root name (`mantle/outputs/<40-hex>`).
pub fn parse_mantle_output_root_name(name: &str) -> Result<[u8; 20], MantleError> {
    let hex = name.strip_prefix(MANTLE_OUTPUT_ROOT_PREFIX).ok_or_else(|| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "output root `{name}` missing `{MANTLE_OUTPUT_ROOT_PREFIX}` prefix"
        ))
    })?;
    if hex.len() != 40 {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "output root `{name}` digest must be 40 lowercase hex chars, got {}",
            hex.len()
        )));
    }
    let bytes = hex.as_bytes();
    let mut out = [0u8; 20];
    for (idx, slot) in out.iter_mut().enumerate() {
        let hi_idx = idx.checked_mul(2).ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid("output root index overflow".to_string())
        })?;
        let lo_idx = hi_idx.checked_add(1).ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid("output root index overflow".to_string())
        })?;
        let hi = decode_lower_hex_nibble(bytes[hi_idx]).ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "output root `{name}` contains non-lowercase-hex byte"
            ))
        })?;
        let lo = decode_lower_hex_nibble(bytes[lo_idx]).ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "output root `{name}` contains non-lowercase-hex byte"
            ))
        })?;
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

fn decode_lower_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

/// Compute the canonical Mantle castore root name (`mantle/castore/<64-hex>`) matching
/// `CasitaStore::castore_root_name` (`BLAKE3(node_postcard_bytes)`).
#[must_use]
pub fn mantle_castore_root_name(node_postcard_bytes: &[u8]) -> (String, Blake3Hex32) {
    let digest = Blake3Hex32::of_bytes(node_postcard_bytes);
    let root = format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", digest.to_hex());
    (root, digest)
}

/// Strictly parse and validate a canonical Mantle castore root name (`mantle/castore/<64-hex>`).
pub fn parse_mantle_castore_root_name(name: &str) -> Result<Blake3Hex32, MantleError> {
    let hex = name
        .strip_prefix(MANTLE_CASTORE_ROOT_PREFIX)
        .ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "castore root `{name}` missing `{MANTLE_CASTORE_ROOT_PREFIX}` prefix"
            ))
        })?;
    Blake3Hex32::parse_hex(hex).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!("invalid castore root `{name}`: {err}"))
    })
}

/// Validate that `name` is either a valid `mantle/outputs/<40-hex>` or `mantle/castore/<64-hex>` root.
pub fn validate_mantle_root_name(name: &str) -> Result<(), MantleError> {
    if name.starts_with(MANTLE_OUTPUT_ROOT_PREFIX) {
        let _ = parse_mantle_output_root_name(name)?;
        return Ok(());
    }
    if name.starts_with(MANTLE_CASTORE_ROOT_PREFIX) {
        let _ = parse_mantle_castore_root_name(name)?;
        return Ok(());
    }
    Err(MantleError::CasitaEnvelopeInvalid(format!(
        "root `{name}` must start with `{MANTLE_OUTPUT_ROOT_PREFIX}` or `{MANTLE_CASTORE_ROOT_PREFIX}`"
    )))
}

/// Closed payload kind tag carried inside `MantleCastoreNode` (`node.postcard`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MantlePayloadKind {
    Contract,
    ArtifactBytes,
    ProofBaseChunk,
    ProofDeltaChunk,
    ProofManifest,
    SlotIndex,
    RecipeManifest,
    RecipeRealization,
}

impl MantlePayloadKind {
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        match self {
            Self::Contract => 1,
            Self::ArtifactBytes => 2,
            Self::ProofBaseChunk => 3,
            Self::ProofDeltaChunk => 4,
            Self::ProofManifest => 5,
            Self::SlotIndex => 6,
            Self::RecipeManifest => 7,
            Self::RecipeRealization => 8,
        }
    }

    pub fn from_tag(tag: u8) -> Result<Self, MantleError> {
        match tag {
            1 => Ok(Self::Contract),
            2 => Ok(Self::ArtifactBytes),
            3 => Ok(Self::ProofBaseChunk),
            4 => Ok(Self::ProofDeltaChunk),
            5 => Ok(Self::ProofManifest),
            6 => Ok(Self::SlotIndex),
            7 => Ok(Self::RecipeManifest),
            8 => Ok(Self::RecipeRealization),
            other => Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unknown MantlePayloadKind tag {other}"
            ))),
        }
    }
}

/// Deterministic canonical binary castore node persisted as `node.postcard` inside
/// `mantle/castore/<64-hex>/{content, node.postcard}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MantleCastoreNode {
    pub payload_blake3: Blake3Hex32,
    pub size: u64,
    pub executable: bool,
    pub kind: MantlePayloadKind,
}

impl MantleCastoreNode {
    /// Encode canonically with explicit domain tag, version, payload kind, executable bit,
    /// little-endian size, and 32-byte payload BLAKE3 digest.
    #[must_use]
    pub fn encode_canonical_bytes(&self) -> Vec<u8> {
        let Self {
            payload_blake3,
            size,
            executable,
            kind,
        } = self;
        let mut out = Vec::with_capacity(MANTLE_CASTORE_NODE_ENCODED_LEN);
        out.extend_from_slice(&MANTLE_CASTORE_NODE_MAGIC);
        out.push(MANTLE_CASTORE_NODE_VERSION);
        out.push(kind.to_tag());
        out.push(u8::from(*executable));
        out.extend_from_slice(&size.to_le_bytes());
        out.extend_from_slice(payload_blake3.as_bytes());
        out
    }

    /// Decode strictly from canonical binary bytes, rejecting truncated, trailing, or oversized inputs.
    pub fn decode_canonical_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_CASTORE_NODE_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "node.postcard size {} exceeds maximum {MAX_CASTORE_NODE_BYTES}",
                raw.len()
            )));
        }
        if raw.len() != MANTLE_CASTORE_NODE_ENCODED_LEN {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "node.postcard must be exactly {MANTLE_CASTORE_NODE_ENCODED_LEN} bytes (got {}; trailing/truncated bytes rejected)",
                raw.len()
            )));
        }
        if raw[0..16] != MANTLE_CASTORE_NODE_MAGIC {
            return Err(MantleError::CasitaEnvelopeInvalid(
                "node.postcard magic domain tag mismatch".to_string(),
            ));
        }
        if raw[16] != MANTLE_CASTORE_NODE_VERSION {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unsupported node.postcard version {}",
                raw[16]
            )));
        }
        let kind = MantlePayloadKind::from_tag(raw[17])?;
        let executable = match raw[18] {
            0 => false,
            1 => true,
            other => {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid node.postcard executable flag byte {other}"
                )));
            }
        };
        let mut size_le = [0u8; 8];
        size_le.copy_from_slice(&raw[19..27]);
        let size = u64::from_le_bytes(size_le);
        if size > MAX_CASTORE_PAYLOAD_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "node.postcard payload size {size} exceeds maximum {MAX_CASTORE_PAYLOAD_BYTES}"
            )));
        }
        let mut digest_bytes = [0u8; 32];
        digest_bytes.copy_from_slice(&raw[27..59]);
        Ok(Self {
            payload_blake3: Blake3Hex32::from_bytes(digest_bytes),
            size,
            executable,
            kind,
        })
    }

    /// Compute the deterministic `mantle/castore/<64-hex>` root name and digest for this node.
    #[must_use]
    pub fn castore_root_name(&self) -> (String, Blake3Hex32) {
        mantle_castore_root_name(&self.encode_canonical_bytes())
    }
}

// ---------------------------------------------------------------------------
// 3. Streaming Chunked Option B Proof Deduplication
// ---------------------------------------------------------------------------

/// One chunk reference inside a [`MantleChunkedBlobManifest`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleChunkEntry {
    pub chunk_digest_hex: String,
    pub castore_root: String,
    pub byte_len: u64,
    pub kind: MantlePayloadKind,
}

/// Content-addressed manifest describing a newline-aligned chunked Option B export or blob.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleChunkedBlobManifest {
    pub schema: String,
    pub full_blob_blake3: String,
    pub total_bytes: u64,
    pub chunk_target_bytes: u64,
    pub chunks: Vec<MantleChunkEntry>,
}

impl MantleChunkedBlobManifest {
    /// Validate schema, bounds, chunk roots, and exact checked byte sum.
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema,
            full_blob_blake3,
            total_bytes,
            chunk_target_bytes,
            chunks,
        } = self;

        if schema != MANTLE_CHUNKED_BLOB_MANIFEST_SCHEMA {
            return Err(MantleError::ChunkingInvalid(format!(
                "unexpected chunk manifest schema `{schema}`"
            )));
        }
        let _ = Blake3Hex32::parse_hex(full_blob_blake3).map_err(|err| {
            MantleError::ChunkingInvalid(format!("invalid full_blob_blake3: {err}"))
        })?;
        if *chunk_target_bytes == 0 {
            return Err(MantleError::ChunkingInvalid(
                "chunk_target_bytes must be non-zero".to_string(),
            ));
        }
        if *total_bytes > MAX_CASTORE_PAYLOAD_BYTES {
            return Err(MantleError::ChunkingInvalid(format!(
                "total_bytes {total_bytes} exceeds maximum {MAX_CASTORE_PAYLOAD_BYTES}"
            )));
        }
        if chunks.len() > MAX_CASTORE_CHUNKS {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk count {} exceeds maximum {MAX_CASTORE_CHUNKS}",
                chunks.len()
            )));
        }

        let mut running_total = 0u64;
        for chunk in chunks {
            let MantleChunkEntry {
                chunk_digest_hex,
                castore_root,
                byte_len,
                kind,
            } = chunk;
            if *byte_len == 0 {
                return Err(MantleError::ChunkingInvalid(
                    "chunk entry byte_len must be non-zero".to_string(),
                ));
            }
            let digest = Blake3Hex32::parse_hex(chunk_digest_hex).map_err(|err| {
                MantleError::ChunkingInvalid(format!("invalid chunk digest: {err}"))
            })?;
            let expected_node = MantleCastoreNode {
                payload_blake3: digest,
                size: *byte_len,
                executable: false,
                kind: *kind,
            };
            let (expected_root, _) = expected_node.castore_root_name();
            if castore_root != &expected_root {
                return Err(MantleError::ChunkingInvalid(format!(
                    "chunk castore_root `{castore_root}` disagrees with canonical node root `{expected_root}`"
                )));
            }
            running_total = running_total.checked_add(*byte_len).ok_or_else(|| {
                MantleError::ChunkingInvalid("chunk total_bytes overflow".to_string())
            })?;
        }
        if running_total != *total_bytes {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk byte sum {running_total} disagrees with declared total_bytes {total_bytes}"
            )));
        }
        Ok(())
    }

    /// Encode canonically as JSON bytes (validated before serialization).
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec(self)
            .map_err(|err| MantleError::ChunkingInvalid(format!("serialize manifest: {err}")))?;
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(MantleError::ChunkingInvalid(format!(
                "serialized chunk manifest size {} exceeds maximum {MAX_BUNDLE_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Decode and strictly validate from JSON bytes (rejects duplicate JSON keys and unknown fields).
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_BUNDLE_BYTES {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk manifest size {} exceeds maximum {MAX_BUNDLE_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::ChunkingInvalid(err.to_string()))?;
        let manifest: Self = serde_json::from_slice(raw)
            .map_err(|err| MantleError::ChunkingInvalid(format!("parse manifest: {err}")))?;
        manifest.validate()?;
        Ok(manifest)
    }
}

/// Deterministically split `raw_bytes` into newline-aligned castore chunks so shared Option B
/// `leanexport` stdlib/semantics base prefixes hash to identical `mantle/castore/<64-hex>` roots
/// across distinct kernels.
pub fn split_into_castore_chunks(
    raw_bytes: &[u8],
    chunk_target_bytes: usize,
) -> Result<(MantleChunkedBlobManifest, Vec<(Blake3Hex32, Vec<u8>)>), MantleError> {
    split_into_castore_chunks_with_kind(
        raw_bytes,
        chunk_target_bytes,
        MantlePayloadKind::ProofBaseChunk,
    )
}

/// Alias for [`split_into_castore_chunks`] specialized for Option B `leanexport` NDJSON blobs.
pub fn chunk_option_b_export(
    raw_bytes: &[u8],
    chunk_target_bytes: usize,
) -> Result<(MantleChunkedBlobManifest, Vec<(Blake3Hex32, Vec<u8>)>), MantleError> {
    split_into_castore_chunks(raw_bytes, chunk_target_bytes)
}

/// Deterministically split `raw_bytes` into newline-aligned castore chunks tagged with `kind`.
pub fn split_into_castore_chunks_with_kind(
    raw_bytes: &[u8],
    chunk_target_bytes: usize,
    kind: MantlePayloadKind,
) -> Result<(MantleChunkedBlobManifest, Vec<(Blake3Hex32, Vec<u8>)>), MantleError> {
    if chunk_target_bytes == 0 {
        return Err(MantleError::ChunkingInvalid(
            "chunk_target_bytes must be > 0".to_string(),
        ));
    }
    let total_bytes = u64::try_from(raw_bytes.len())
        .map_err(|_| MantleError::ChunkingInvalid("raw_bytes length exceeds u64".to_string()))?;
    if total_bytes > MAX_CASTORE_PAYLOAD_BYTES {
        return Err(MantleError::ChunkingInvalid(format!(
            "raw_bytes length {total_bytes} exceeds maximum {MAX_CASTORE_PAYLOAD_BYTES}"
        )));
    }
    let chunk_target_u64 = u64::try_from(chunk_target_bytes)
        .map_err(|_| MantleError::ChunkingInvalid("chunk_target_bytes exceeds u64".to_string()))?;

    let full_blob_blake3 = Blake3Hex32::of_bytes(raw_bytes);
    let mut entries: Vec<MantleChunkEntry> = Vec::new();
    let mut chunks_out: Vec<(Blake3Hex32, Vec<u8>)> = Vec::new();

    let mut pos = 0usize;
    while pos < raw_bytes.len() {
        if entries.len() >= MAX_CASTORE_CHUNKS {
            return Err(MantleError::ChunkingInvalid(format!(
                "blob requires more than MAX_CASTORE_CHUNKS ({MAX_CASTORE_CHUNKS}) chunks at target {chunk_target_bytes}"
            )));
        }
        let max_end = pos.saturating_add(chunk_target_bytes).min(raw_bytes.len());
        let split_end = if max_end == raw_bytes.len() {
            raw_bytes.len()
        } else {
            let window = &raw_bytes[pos..max_end];
            match window.iter().rposition(|&b| b == b'\n') {
                Some(nl_rel) => pos
                    .checked_add(nl_rel)
                    .and_then(|v| v.checked_add(1))
                    .ok_or_else(|| {
                        MantleError::ChunkingInvalid("chunk split index overflow".to_string())
                    })?,
                None => max_end,
            }
        };
        let slice = &raw_bytes[pos..split_end];
        let slice_len = u64::try_from(slice.len())
            .map_err(|_| MantleError::ChunkingInvalid("chunk slice len exceeds u64".to_string()))?;
        let chunk_digest = Blake3Hex32::of_bytes(slice);
        let node = MantleCastoreNode {
            payload_blake3: chunk_digest.clone(),
            size: slice_len,
            executable: false,
            kind,
        };
        let (castore_root, _) = node.castore_root_name();
        entries.push(MantleChunkEntry {
            chunk_digest_hex: chunk_digest.to_hex(),
            castore_root,
            byte_len: slice_len,
            kind,
        });
        chunks_out.push((chunk_digest, slice.to_vec()));
        pos = split_end;
    }

    let manifest = MantleChunkedBlobManifest {
        schema: MANTLE_CHUNKED_BLOB_MANIFEST_SCHEMA.to_string(),
        full_blob_blake3: full_blob_blake3.to_hex(),
        total_bytes,
        chunk_target_bytes: chunk_target_u64,
        chunks: entries,
    };
    manifest.validate()?;
    Ok((manifest, chunks_out))
}

/// Reassemble chunked bytes after verifying EVERY chunk's BLAKE3 digest, its canonical
/// `MantleCastoreNode` root name, and the full reassembled blob's `Blake3Hex32` digest.
pub fn reassemble_castore_chunks(
    manifest: &MantleChunkedBlobManifest,
    chunks: &[Vec<u8>],
) -> Result<Vec<u8>, MantleError> {
    manifest.validate()?;
    if chunks.len() != manifest.chunks.len() {
        return Err(MantleError::ChunkingInvalid(format!(
            "chunk count mismatch: manifest declares {}, supplied {}",
            manifest.chunks.len(),
            chunks.len()
        )));
    }
    let expected_total = usize::try_from(manifest.total_bytes).map_err(|_| {
        MantleError::ChunkingInvalid("manifest total_bytes exceeds platform usize".to_string())
    })?;
    let mut out = Vec::with_capacity(expected_total);
    for (idx, (entry, bytes)) in manifest.chunks.iter().zip(chunks.iter()).enumerate() {
        let MantleChunkEntry {
            chunk_digest_hex,
            castore_root,
            byte_len,
            kind,
        } = entry;
        let actual_len = u64::try_from(bytes.len()).map_err(|_| {
            MantleError::ChunkingInvalid("chunk length exceeds u64".to_string())
        })?;
        if actual_len != *byte_len {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk {idx} length mismatch: expected {byte_len}, actual {actual_len}"
            )));
        }
        let expected_digest = Blake3Hex32::parse_hex(chunk_digest_hex)
            .map_err(|err| MantleError::ChunkingInvalid(format!("chunk {idx} digest: {err}")))?;
        let actual_digest = Blake3Hex32::of_bytes(bytes);
        if actual_digest != expected_digest {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk {idx} BLAKE3 mismatch: expected {}, actual {}",
                expected_digest.to_hex(),
                actual_digest.to_hex()
            )));
        }
        let node = MantleCastoreNode {
            payload_blake3: actual_digest,
            size: actual_len,
            executable: false,
            kind: *kind,
        };
        let (actual_root, _) = node.castore_root_name();
        if &actual_root != castore_root {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunk {idx} castore root mismatch: expected {castore_root}, actual {actual_root}"
            )));
        }
        let next_len = out.len().checked_add(bytes.len()).ok_or_else(|| {
            MantleError::ChunkingInvalid("reassembled length overflow".to_string())
        })?;
        if next_len > expected_total {
            return Err(MantleError::ChunkingInvalid(format!(
                "reassembled length {next_len} exceeds declared total_bytes {expected_total}"
            )));
        }
        out.extend_from_slice(bytes);
    }
    if out.len() != expected_total {
        return Err(MantleError::ChunkingInvalid(format!(
            "reassembled length {} disagrees with declared total_bytes {expected_total}",
            out.len()
        )));
    }
    let expected_full = Blake3Hex32::parse_hex(&manifest.full_blob_blake3)
        .map_err(|err| MantleError::ChunkingInvalid(format!("full_blob_blake3: {err}")))?;
    let actual_full = Blake3Hex32::of_bytes(&out);
    if actual_full != expected_full {
        return Err(MantleError::ChunkingInvalid(format!(
            "reassembled full blob BLAKE3 mismatch: expected {}, actual {}",
            expected_full.to_hex(),
            actual_full.to_hex()
        )));
    }
    Ok(out)
}

/// Alias for [`reassemble_castore_chunks`] for Option B `leanexport` NDJSON blobs.
pub fn reassemble_option_b_export(
    manifest: &MantleChunkedBlobManifest,
    chunks: &[Vec<u8>],
) -> Result<Vec<u8>, MantleError> {
    reassemble_castore_chunks(manifest, chunks)
}

// ---------------------------------------------------------------------------
// 4. Casita 1,024-Root Conditional Batch Planner
// ---------------------------------------------------------------------------

/// One conditional root publication entry `(root_name -> target_digest)`.
#[derive(Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
pub struct MantleRootChange {
    pub root_name: String,
    pub target_digest: Blake3Hex32,
}

/// One planned conditional publication batch respecting the backend's atomic root limit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MantleCommitBatch {
    pub batch_index: usize,
    pub changes: Vec<MantleRootChange>,
}

/// Pure deterministic planner enforcing Casita's 1,024-root atomic batch bound and conflict rejection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CasitaBatchPlanner {
    backend: MantleStoreBackend,
}

impl CasitaBatchPlanner {
    #[must_use]
    pub const fn new(backend: MantleStoreBackend) -> Self {
        Self { backend }
    }

    #[must_use]
    pub const fn backend(self) -> MantleStoreBackend {
        self.backend
    }

    pub fn validate_single_atomic_batch(
        self,
        root_changes: &[MantleRootChange],
    ) -> Result<Vec<MantleRootChange>, MantleError> {
        validate_single_atomic_batch(self.backend, root_changes)
    }

    pub fn plan_batches(
        self,
        root_changes: &[MantleRootChange],
    ) -> Result<Vec<MantleCommitBatch>, MantleError> {
        plan_casita_publication_batches(self.backend, root_changes)
    }
}

fn deduplicate_and_validate_root_changes(
    root_changes: &[MantleRootChange],
) -> Result<Vec<MantleRootChange>, MantleError> {
    if root_changes.len() > MAX_MANTLE_BATCH_PLAN_ROOTS {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "root_changes count {} exceeds planner bound {MAX_MANTLE_BATCH_PLAN_ROOTS}",
            root_changes.len()
        )));
    }
    let mut by_root: BTreeMap<String, Blake3Hex32> = BTreeMap::new();
    for change in root_changes {
        let MantleRootChange {
            root_name,
            target_digest,
        } = change;
        validate_mantle_root_name(root_name)?;
        if let Some(existing) = by_root.get(root_name) {
            if existing != target_digest {
                return Err(MantleError::CasitaRootConflict(format!(
                    "root `{root_name}` mapped to conflicting digests {} and {}",
                    existing.to_hex(),
                    target_digest.to_hex()
                )));
            }
        } else {
            by_root.insert(root_name.clone(), target_digest.clone());
        }
    }
    Ok(by_root
        .into_iter()
        .map(|(root_name, target_digest)| MantleRootChange {
            root_name,
            target_digest,
        })
        .collect())
}

/// Validate that `root_changes` fits inside a single atomic publication batch for `backend`.
///
/// Deduplicates identical `(root_name, target_digest)` pairs, fails closed with
/// `casita-root-conflict: ...` on conflicting target digests for the same root, and fails closed
/// with `casita-batch-limit: ...` when deduplicated count exceeds `1024` under `Casita`.
pub fn validate_single_atomic_batch(
    backend: MantleStoreBackend,
    root_changes: &[MantleRootChange],
) -> Result<Vec<MantleRootChange>, MantleError> {
    let deduped = deduplicate_and_validate_root_changes(root_changes)?;
    if let Some(max) = backend.profile().max_root_changes {
        if deduped.len() > max {
            return Err(MantleError::CasitaBatchLimit {
                count: deduped.len(),
                max,
            });
        }
    }
    Ok(deduped)
}

/// Plan conditional publication batches for `backend`, deduplicating identical root changes,
/// rejecting conflicting target digests (`casita-root-conflict`), and partitioning into
/// `<= 1024`-root batches under `Casita` (single unbounded batch under `Snix`).
pub fn plan_casita_publication_batches(
    backend: MantleStoreBackend,
    root_changes: &[MantleRootChange],
) -> Result<Vec<MantleCommitBatch>, MantleError> {
    let deduped = deduplicate_and_validate_root_changes(root_changes)?;
    if deduped.is_empty() {
        return Ok(Vec::new());
    }
    match backend.profile().max_root_changes {
        None => Ok(vec![MantleCommitBatch {
            batch_index: 0,
            changes: deduped,
        }]),
        Some(max) => {
            if max == 0 {
                return Err(MantleError::CasitaBatchLimit {
                    count: deduped.len(),
                    max: 0,
                });
            }
            let mut batches = Vec::new();
            let mut idx = 0usize;
            for chunk in deduped.chunks(max) {
                batches.push(MantleCommitBatch {
                    batch_index: idx,
                    changes: chunk.to_vec(),
                });
                idx = idx.checked_add(1).ok_or_else(|| {
                    MantleError::CasitaEnvelopeInvalid("batch_index overflow".to_string())
                })?;
            }
            Ok(batches)
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Strict RFC 4648 Base64 Decoder & Mantle Trust Policy Parser
// ---------------------------------------------------------------------------

/// One parsed Ed25519 verifying key from `casita-trusted-public-keys`.
///
/// Authenticates Mantle transport/storage custody ONLY — NEVER grants Noble execution admission.
#[derive(Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
pub struct MantleTrustedPublicKey {
    name: String,
    ed25519_pubkey: [u8; 32],
}

impl MantleTrustedPublicKey {
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    #[must_use]
    pub const fn ed25519_pubkey(&self) -> &[u8; 32] {
        &self.ed25519_pubkey
    }
}

/// Parsed and validated `casita-trusted-public-keys` policy (`1..=64` Ed25519 keys, `<= 64 KiB`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MantleTrustPolicy {
    keys: Vec<MantleTrustedPublicKey>,
    policy_blake3: Blake3Hex32,
}

impl MantleTrustPolicy {
    #[must_use]
    pub fn keys(&self) -> &[MantleTrustedPublicKey] {
        &self.keys
    }

    #[must_use]
    pub const fn policy_blake3(&self) -> &Blake3Hex32 {
        &self.policy_blake3
    }

    #[must_use]
    pub fn find_key(&self, name: &str) -> Option<&MantleTrustedPublicKey> {
        self.keys.iter().find(|k| k.name == name)
    }

    /// Require that `signer_name` appears in this trust policy, failing closed with
    /// `casita-signer-untrusted: ...` otherwise.
    pub fn require_trusted_signer_name(
        &self,
        signer_name: &str,
    ) -> Result<&MantleTrustedPublicKey, MantleError> {
        self.find_key(signer_name).ok_or_else(|| {
            MantleError::CasitaSignerUntrusted(format!(
                "signer `{signer_name}` is not authorized by {MANTLE_TRUST_FILE_NAME}"
            ))
        })
    }
}

/// Schema tag for Noble's content-bound `mantle/outputs/<40-hex>/pathinfo.json` metadata.
pub const MANTLE_OUTPUT_PATHINFO_SCHEMA: &str = "noble-mantle-output-pathinfo/v1";

/// Content-bound `pathinfo.json` metadata for `mantle/outputs/<40-hex>/{content, pathinfo.json}`.
///
/// Binds the 40-hex output root digest, exact `BLAKE3(content)`, exact `content.len()`, and
/// optional trusted signer name so `read_output_envelope` verifies integrity fail-closed on every read.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleOutputPathInfo {
    pub schema: String,
    pub digest20_hex: String,
    pub content_blake3: String,
    pub content_size: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signer_name: Option<String>,
}

impl MantleOutputPathInfo {
    /// Build a content-bound [`MantleOutputPathInfo`] for `(digest20, content, signer_name)`.
    pub fn for_content(
        digest20: &[u8; 20],
        content: &[u8],
        signer_name: Option<&str>,
    ) -> Result<Self, MantleError> {
        let content_size = u64::try_from(content.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("output content length exceeds u64".to_string())
        })?;
        let signer = match signer_name {
            Some(name) => {
                if name.is_empty() || name.len() > MAX_TRUST_KEY_NAME_BYTES {
                    return Err(MantleError::CasitaEnvelopeInvalid(format!(
                        "output pathinfo signer_name length {} out of bounds",
                        name.len()
                    )));
                }
                Some(name.to_string())
            }
            None => None,
        };
        Ok(Self {
            schema: MANTLE_OUTPUT_PATHINFO_SCHEMA.to_string(),
            digest20_hex: encode_hex_lower(digest20),
            content_blake3: Blake3Hex32::of_bytes(content).to_hex(),
            content_size,
            signer_name: signer,
        })
    }

    /// Serialize to canonical JSON bytes.
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        serde_json::to_vec(self).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serializing output pathinfo.json: {err}"))
        })
    }

    /// Parse duplicate-key-free `pathinfo.json` bytes and verify exact binding against
    /// `(expected_digest20, content)`.
    pub fn parse_and_verify(
        bytes: &[u8],
        expected_digest20: &[u8; 20],
        content: &[u8],
    ) -> Result<Self, MantleError> {
        reject_duplicate_json_keys(bytes)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let parsed: Self = serde_json::from_slice(bytes).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("malformed pathinfo.json: {err}"))
        })?;
        let Self {
            schema,
            digest20_hex,
            content_blake3,
            content_size,
            signer_name,
        } = &parsed;
        if schema != MANTLE_OUTPUT_PATHINFO_SCHEMA {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unsupported pathinfo.json schema `{schema}` (expected `{MANTLE_OUTPUT_PATHINFO_SCHEMA}`)"
            )));
        }
        let expected_hex40 = encode_hex_lower(expected_digest20);
        if digest20_hex != &expected_hex40 {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "pathinfo.json digest20_hex `{digest20_hex}` does not match root `{expected_hex40}`"
            )));
        }
        let actual_len = u64::try_from(content.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("output content length exceeds u64".to_string())
        })?;
        if *content_size != actual_len {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "pathinfo.json content_size {content_size} != actual content length {actual_len}"
            )));
        }
        let expected_digest = Blake3Hex32::parse_hex(content_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid pathinfo.json content_blake3: {err}"))
        })?;
        let actual_digest = Blake3Hex32::of_bytes(content);
        if actual_digest != expected_digest {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "output content BLAKE3 mismatch: expected {}, actual {}",
                expected_digest.to_hex(),
                actual_digest.to_hex()
            )));
        }
        if let Some(signer) = signer_name {
            if signer.is_empty() || signer.len() > MAX_TRUST_KEY_NAME_BYTES {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "pathinfo.json signer_name length {} out of bounds",
                    signer.len()
                )));
            }
        }
        Ok(parsed)
    }
}

/// Pure transport/storage policy-membership custody record backed by a trusted Mantle key name.
///
/// Records key-name membership against a validated `casita-trusted-public-keys` policy (without
/// performing Ed25519 signature verification in this `#![no_std]` zero-extra-crypto-dep crate;
/// cryptographic Ed25519 verification belongs to Mantle's `crunch-store` host daemon).
/// Intentionally carries ZERO path to construct [`crate::core::AdmissionReceipt`] or
/// [`VerifiedImplSlot`]: Mantle custody metadata NEVER bypasses Noble Lean/PCC verification!
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MantleCustodyAttestation {
    signer_name: String,
    policy_blake3: Blake3Hex32,
    payload_blake3: Blake3Hex32,
}

impl MantleCustodyAttestation {
    /// Record custody attestation after checking `signer_name` against `policy`.
    pub fn attest_custody_only(
        policy: &MantleTrustPolicy,
        signer_name: &str,
        payload_blake3: Blake3Hex32,
    ) -> Result<Self, MantleError> {
        let key = policy.require_trusted_signer_name(signer_name)?;
        Ok(Self {
            signer_name: key.name().to_string(),
            policy_blake3: policy.policy_blake3().clone(),
            payload_blake3,
        })
    }

    #[must_use]
    pub fn signer_name(&self) -> &str {
        &self.signer_name
    }

    #[must_use]
    pub const fn policy_blake3(&self) -> &Blake3Hex32 {
        &self.policy_blake3
    }

    #[must_use]
    pub const fn payload_blake3(&self) -> &Blake3Hex32 {
        &self.payload_blake3
    }
}

fn decode_b64_sextet(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// Strict zero-dependency RFC 4648 standard base64 decoder (`#![forbid(unsafe_code)]`).
///
/// Rejects unpadded inputs, embedded whitespace, non-alphabet characters, non-final padding,
/// and non-zero canonical padding bits.
pub fn decode_base64_standard_strict(input: &str) -> Result<Vec<u8>, MantleError> {
    let bytes = input.as_bytes();
    if bytes.is_empty() || !bytes.len().is_multiple_of(4) {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "invalid base64 length {}",
            bytes.len()
        )));
    }
    let quartet_count = bytes.len() / 4;
    let mut out = Vec::with_capacity(quartet_count.saturating_mul(3));
    for (q_idx, chunk) in bytes.chunks_exact(4).enumerate() {
        let is_last = q_idx.saturating_add(1) == quartet_count;
        let a = decode_b64_sextet(chunk[0]).ok_or_else(|| {
            MantleError::CasitaTrustPolicyInvalid("invalid base64 character".to_string())
        })?;
        let b = decode_b64_sextet(chunk[1]).ok_or_else(|| {
            MantleError::CasitaTrustPolicyInvalid("invalid base64 character".to_string())
        })?;
        if chunk[2] == b'=' {
            if !is_last || chunk[3] != b'=' {
                return Err(MantleError::CasitaTrustPolicyInvalid(
                    "invalid base64 padding".to_string(),
                ));
            }
            if (b & 0x0f) != 0 {
                return Err(MantleError::CasitaTrustPolicyInvalid(
                    "non-canonical base64 trailing bits".to_string(),
                ));
            }
            out.push((a << 2) | (b >> 4));
        } else if chunk[3] == b'=' {
            if !is_last {
                return Err(MantleError::CasitaTrustPolicyInvalid(
                    "invalid base64 padding".to_string(),
                ));
            }
            let c = decode_b64_sextet(chunk[2]).ok_or_else(|| {
                MantleError::CasitaTrustPolicyInvalid("invalid base64 character".to_string())
            })?;
            if (c & 0x03) != 0 {
                return Err(MantleError::CasitaTrustPolicyInvalid(
                    "non-canonical base64 trailing bits".to_string(),
                ));
            }
            out.push((a << 2) | (b >> 4));
            out.push(((b & 0x0f) << 4) | (c >> 2));
        } else {
            let c = decode_b64_sextet(chunk[2]).ok_or_else(|| {
                MantleError::CasitaTrustPolicyInvalid("invalid base64 character".to_string())
            })?;
            let d = decode_b64_sextet(chunk[3]).ok_or_else(|| {
                MantleError::CasitaTrustPolicyInvalid("invalid base64 character".to_string())
            })?;
            out.push((a << 2) | (b >> 4));
            out.push(((b & 0x0f) << 4) | (c >> 2));
            out.push(((c & 0x03) << 6) | d);
        }
    }
    Ok(out)
}

fn validate_trust_key_name(name: &str) -> Result<(), MantleError> {
    if name.is_empty() || name.len() > MAX_TRUST_KEY_NAME_BYTES {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "key name length {} must be in 1..={MAX_TRUST_KEY_NAME_BYTES}",
            name.len()
        )));
    }
    if !name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "key name `{name}` contains forbidden characters"
        )));
    }
    Ok(())
}

/// Parse and strictly validate `casita-trusted-public-keys` policy bytes (`<= 64 KiB`, `1..=64` keys).
///
/// Fails closed with `casita-trust-policy-invalid: ...` on oversized files, empty policies,
/// `> 64` keys, duplicate key names, malformed lines, invalid base64, or non-32-byte keys.
pub fn parse_mantle_trust_policy_bytes(bytes: &[u8]) -> Result<MantleTrustPolicy, MantleError> {
    if bytes.len() > MANTLE_MAX_TRUST_FILE_BYTES {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "policy size {} exceeds maximum {MANTLE_MAX_TRUST_FILE_BYTES} bytes",
            bytes.len()
        )));
    }
    let text = core::str::from_utf8(bytes).map_err(|err| {
        MantleError::CasitaTrustPolicyInvalid(format!("policy is not valid UTF-8: {err}"))
    })?;

    let mut keys: Vec<MantleTrustedPublicKey> = Vec::new();
    let mut seen_names: BTreeSet<String> = BTreeSet::new();

    for raw_line in text.lines() {
        let line = raw_line
            .split_once('#')
            .map_or(raw_line, |(prefix, _)| prefix);
        for token in line.split(|c: char| c.is_whitespace() || c == ',') {
            if token.is_empty() {
                continue;
            }
            if keys.len() >= MANTLE_MAX_TRUST_KEYS {
                return Err(MantleError::CasitaTrustPolicyInvalid(format!(
                    "key count exceeds maximum {MANTLE_MAX_TRUST_KEYS}"
                )));
            }
            let Some((name, b64_key)) = token.split_once(':') else {
                return Err(MantleError::CasitaTrustPolicyInvalid(format!(
                    "malformed trust key entry `{token}` (expected `<name>:<base64-ed25519>`)"
                )));
            };
            validate_trust_key_name(name)?;
            if !seen_names.insert(name.to_string()) {
                return Err(MantleError::CasitaTrustPolicyInvalid(format!(
                    "duplicate trust key name `{name}`"
                )));
            }
            let decoded = decode_base64_standard_strict(b64_key)?;
            let ed25519_pubkey: [u8; 32] = decoded.try_into().map_err(|bad: Vec<u8>| {
                MantleError::CasitaTrustPolicyInvalid(format!(
                    "Ed25519 key `{name}` decoded to {} bytes, expected 32",
                    bad.len()
                ))
            })?;
            keys.push(MantleTrustedPublicKey {
                name: name.to_string(),
                ed25519_pubkey,
            });
        }
    }

    if keys.is_empty() {
        return Err(MantleError::CasitaTrustPolicyInvalid(
            "trust policy contains zero keys".to_string(),
        ));
    }

    Ok(MantleTrustPolicy {
        keys,
        policy_blake3: Blake3Hex32::of_bytes(bytes),
    })
}

// ---------------------------------------------------------------------------
// 6. Mantle Retention Interest Record
// ---------------------------------------------------------------------------

/// Mantle GC retention-interest record pinning an active Noble slot's castore roots.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleRetentionInterest {
    pub schema_version: u32,
    pub owner: String,
    pub logical_path: String,
    pub reason: String,
    pub pinned_roots: Vec<String>,
    pub abi_id: String,
    pub slot_receipt_blake3: String,
}

impl MantleRetentionInterest {
    /// Strictly validate all schema bounds, canonical path syntax, root names, and digests.
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema_version,
            owner,
            logical_path,
            reason,
            pinned_roots,
            abi_id,
            slot_receipt_blake3,
        } = self;

        if *schema_version != MANTLE_INTEREST_SCHEMA_VERSION {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "unsupported schema_version {schema_version} (expected {MANTLE_INTEREST_SCHEMA_VERSION})"
            )));
        }
        if owner.is_empty() || owner.len() > MAX_RETENTION_OWNER_BYTES {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "owner length {} must be in 1..={MAX_RETENTION_OWNER_BYTES}",
                owner.len()
            )));
        }
        if owner.bytes().any(|b| b == 0 || b < 0x20 || b == 0x7f) {
            return Err(MantleError::RetentionInterestInvalid(
                "owner contains control characters".to_string(),
            ));
        }
        if reason.is_empty() || reason.len() > MAX_RETENTION_REASON_BYTES {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "reason length {} must be in 1..={MAX_RETENTION_REASON_BYTES}",
                reason.len()
            )));
        }
        if reason.bytes().any(|b| b == 0 || b < 0x20 || b == 0x7f) {
            return Err(MantleError::RetentionInterestInvalid(
                "reason contains control characters".to_string(),
            ));
        }
        validate_logical_prefix(logical_path).map_err(|err| {
            MantleError::RetentionInterestInvalid(format!("invalid logical_path: {err}"))
        })?;
        if pinned_roots.is_empty() || pinned_roots.len() > MAX_RETENTION_PINNED_ROOTS {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "pinned_roots count {} must be in 1..={MAX_RETENTION_PINNED_ROOTS}",
                pinned_roots.len()
            )));
        }
        let mut seen = BTreeSet::new();
        for root in pinned_roots {
            validate_mantle_root_name(root).map_err(|err| {
                MantleError::RetentionInterestInvalid(format!("invalid pinned root: {err}"))
            })?;
            if !seen.insert(root.as_str()) {
                return Err(MantleError::RetentionInterestInvalid(format!(
                    "duplicate pinned root `{root}`"
                )));
            }
        }
        let _ = AbiId::parse_hex(abi_id).map_err(|err| {
            MantleError::RetentionInterestInvalid(format!("invalid abi_id: {err}"))
        })?;
        let _ = Blake3Hex32::parse_hex(slot_receipt_blake3).map_err(|err| {
            MantleError::RetentionInterestInvalid(format!("invalid slot_receipt_blake3: {err}"))
        })?;
        Ok(())
    }

    /// Validate and serialize canonically as JSON bytes.
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec(self).map_err(|err| {
            MantleError::RetentionInterestInvalid(format!("serialize retention interest: {err}"))
        })?;
        if bytes.len() > MAX_RETENTION_INTEREST_BYTES {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "serialized retention interest size {} exceeds maximum {MAX_RETENTION_INTEREST_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Parse and validate from JSON bytes, rejecting duplicate JSON keys and unknown fields.
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_RETENTION_INTEREST_BYTES {
            return Err(MantleError::RetentionInterestInvalid(format!(
                "retention interest size {} exceeds maximum {MAX_RETENTION_INTEREST_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::RetentionInterestInvalid(err.to_string()))?;
        let record: Self = serde_json::from_slice(raw).map_err(|err| {
            MantleError::RetentionInterestInvalid(format!("parse retention interest: {err}"))
        })?;
        record.validate()?;
        Ok(record)
    }
}

// ---------------------------------------------------------------------------
// 7. Concrete Private-Field Capability Views (Mirroring Mantle Authority Docs)
// ---------------------------------------------------------------------------

/// Untrusted O(1) castore discovery index entry keyed by `(contract_id, abi_id, text_blake3)`.
///
/// Strictly untrusted discovery metadata — NEVER constructs a [`VerifiedImplSlot`].
#[derive(Clone, Debug, Eq, PartialEq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleCastoreIndexEntry {
    pub contract_id: String,
    pub abi_id: String,
    pub text_blake3: String,
    pub castore_root: String,
    pub payload_blake3: String,
    pub bundle_blake3: String,
}

impl MantleCastoreIndexEntry {
    /// Compute the deterministic O(1) index bucket key for `(contract_id, abi_id, text_blake3)`.
    #[must_use]
    pub fn lookup_bucket_key(
        contract_id: &ContractId,
        abi_id: &AbiId,
        text_blake3: &TextHash,
    ) -> Blake3Hex32 {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-mantle-index-key/v1\0");
        h.update(contract_id.as_digest().as_bytes());
        h.update(abi_id.as_digest().as_bytes());
        h.update(text_blake3.as_digest().as_bytes());
        Blake3Hex32::from_bytes(*h.finalize().as_bytes())
    }

    /// Validate all fields structurally (exhaustive destructuring).
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            contract_id,
            abi_id,
            text_blake3,
            castore_root,
            payload_blake3,
            bundle_blake3,
        } = self;
        let _ = ContractId::parse_hex(contract_id)?;
        let _ = AbiId::parse_hex(abi_id)?;
        let _ = TextHash::parse_hex(text_blake3)?;
        let _ = parse_mantle_castore_root_name(castore_root)?;
        let _ = Blake3Hex32::parse_hex(payload_blake3)?;
        let _ = Blake3Hex32::parse_hex(bundle_blake3)?;
        Ok(())
    }
}

/// Pure `#![no_std]` hexagonal port for O(1) untrusted candidate discovery in Mantle castore.
pub trait MantleDiscoveryPort {
    fn discover_by_contract_abi_text(
        &self,
        contract_id: &ContractId,
        abi_id: &AbiId,
        text_blake3: &TextHash,
    ) -> Result<Vec<MantleCastoreIndexEntry>, StoreError>;
}

/// Pure `#![no_std]` hexagonal port for persisting Mantle retention-interest pins.
pub trait MantleRetentionPort {
    fn pin_retention_interest(
        &mut self,
        interest: &MantleRetentionInterest,
    ) -> Result<Blake3Hex32, StoreError>;
}

/// Read-only Mantle output lookup capability view.
///
/// Private field prevents callers from mutating roots, pinning retention interests,
/// or admitting slots through this view.
#[derive(Debug)]
pub struct MantleOutputLookup<'a, S> {
    store: &'a S,
}

impl<'a, S> MantleOutputLookup<'a, S> {
    #[must_use]
    pub const fn new(store: &'a S) -> Self {
        Self { store }
    }
}

impl<'a, S: SlotStoragePort> MantleOutputLookup<'a, S> {
    pub fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.store.get_contract(contract_id)
    }

    pub fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        self.store.get_blob(digest)
    }

    pub fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        self.store.read_active_slot(abi_id)
    }
}

/// Untrusted candidate discovery capability view (`(contract_id, abi_id, text_blake3)`).
///
/// Private field prevents callers from mutating roots or admitting slots through this view.
#[derive(Debug)]
pub struct MantleDiscoveryView<'a, S> {
    store: &'a S,
}

impl<'a, S> MantleDiscoveryView<'a, S> {
    #[must_use]
    pub const fn new(store: &'a S) -> Self {
        Self { store }
    }
}

impl<'a, S: MantleDiscoveryPort> MantleDiscoveryView<'a, S> {
    pub fn discover_candidates(
        &self,
        contract_id: &ContractId,
        abi_id: &AbiId,
        text_blake3: &TextHash,
    ) -> Result<Vec<MantleCastoreIndexEntry>, StoreError> {
        self.store
            .discover_by_contract_abi_text(contract_id, abi_id, text_blake3)
    }
}

/// Consumer-owned root/slot publication and retention-interest registry capability view.
///
/// Slot publication strictly accepts ONLY [`VerifiedImplSlot`] constructed via Noble's
/// `AdmissionReceipt` (`AdmissionCapability` + `ProvenBound`). Mantle Ed25519 custody signatures
/// (`casita-trusted-public-keys`) NEVER bypass Noble verification.
#[derive(Debug)]
pub struct MantleRootRegistry<'a, S> {
    store: &'a mut S,
}

impl<'a, S> MantleRootRegistry<'a, S> {
    #[must_use]
    pub fn new(store: &'a mut S) -> Self {
        Self { store }
    }
}

impl<'a, S: SlotStoragePort> MantleRootRegistry<'a, S> {
    pub fn freeze_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.store.put_contract(entry)
    }

    pub fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.store.put_blob_verified(expected_digest, bytes)
    }

    pub fn commit_verified_slot(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        self.store.commit_slot_atomic(slot)
    }
}

impl<'a, S: MantleRetentionPort> MantleRootRegistry<'a, S> {
    pub fn pin_retention_interest(
        &mut self,
        interest: &MantleRetentionInterest,
    ) -> Result<Blake3Hex32, StoreError> {
        self.store.pin_retention_interest(interest)
    }
}

// ---------------------------------------------------------------------------
// 8. Cross-Restart Active-Slot Incumbent Metadata & Bound Preference
// ---------------------------------------------------------------------------

/// Serializable parameter range matching [`InputParamRange`] for persisted incumbent metadata.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleInputParamRange {
    pub min: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max: Option<u64>,
}

/// Serializable named input domain matching [`InputDomain`] for persisted incumbent metadata.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleInputDomain {
    pub name: String,
    pub params: BTreeMap<String, MantleInputParamRange>,
}

impl MantleInputDomain {
    /// Convert from a validated [`InputDomain`].
    pub fn from_input_domain(domain: &InputDomain) -> Result<Self, MantleError> {
        let InputDomain { name, params } = domain;
        domain.validate().map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid InputDomain: {err}"))
        })?;
        if params.len() > MAX_INPUT_DOMAIN_PARAMS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "InputDomain param count {} exceeds maximum {MAX_INPUT_DOMAIN_PARAMS}",
                params.len()
            )));
        }
        let mut out_params = BTreeMap::new();
        for (k, InputParamRange { min, max }) in params {
            out_params.insert(k.clone(), MantleInputParamRange { min: *min, max: *max });
        }
        Ok(Self {
            name: name.clone(),
            params: out_params,
        })
    }

    /// Parse and strictly validate back into a [`InputDomain`].
    pub fn to_input_domain(&self) -> Result<InputDomain, MantleError> {
        let Self { name, params } = self;
        if params.len() > MAX_INPUT_DOMAIN_PARAMS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "MantleInputDomain param count {} exceeds maximum {MAX_INPUT_DOMAIN_PARAMS}",
                params.len()
            )));
        }
        let mut out_params = BTreeMap::new();
        for (k, MantleInputParamRange { min, max }) in params {
            out_params.insert(k.clone(), InputParamRange { min: *min, max: *max });
        }
        InputDomain::new(name.clone(), out_params).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid MantleInputDomain: {err}"))
        })
    }
}

fn parse_accounting_rule_strict(raw: &str) -> Result<AccountingRule, MantleError> {
    match raw {
        "inclusive_native_insn_count" => Ok(AccountingRule::InclusiveNativeInsnCount),
        "region_fragment_executions" => Ok(AccountingRule::RegionFragmentExecutions),
        "source_step_fuel" => Ok(AccountingRule::SourceStepFuel),
        "static_peak_stack_bytes" => Ok(AccountingRule::StaticPeakStackBytes),
        other => Err(MantleError::CasitaEnvelopeInvalid(format!(
            "unsupported step_bound_accounting_rule `{other}`"
        ))),
    }
}

fn parse_admitted_execution_model_strict(raw: &str) -> Result<ExecutionModel, MantleError> {
    match raw {
        "x86_64_store_world" => Ok(ExecutionModel::X86_64StoreWorld),
        "x86_64_regalloc_linked" => Ok(ExecutionModel::X86_64RegAllocLinked),
        "x86_64_native_admitted" => Ok(ExecutionModel::X86_64NativeAdmitted),
        other => Err(MantleError::CasitaEnvelopeInvalid(format!(
            "unsupported or non-admitted execution_model `{other}`"
        ))),
    }
}

/// Persisted cross-restart active-slot incumbent metadata (`noble-index/active-meta/<abi_id>.json`).
///
/// SECURITY BOUNDARY (Noble Never-Regress #1/#3/#16):
/// Strictly an *incumbent comparison & castore-verified pointer record*. It NEVER constructs or
/// bypasses [`crate::core::AdmissionReceipt`], [`VerifiedImplSlot`], [`InstalledSlotReceipt`], or
/// `noble_verify_core::evidence::AdmissionCapability`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleActiveSlotMetadata {
    pub schema: String,
    pub abi_id: String,
    pub contract_id: String,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub bundle_blake3: String,
    pub artifact_castore_root: String,
    pub step_bound_unit: String,
    pub step_bound_accounting_rule: String,
    pub step_bound_domain: MantleInputDomain,
    pub step_bound_expr_json: String,
    pub proven_step_bound_at_min: u64,
    pub proven_stack_bytes: u64,
    pub execution_model: String,
    pub slot_receipt_blake3: String,
}

impl MantleActiveSlotMetadata {
    /// Construct validated incumbent metadata from an admitted [`VerifiedImplSlot`], its published
    /// castore root, and its Step-3 [`InstalledSlotReceipt`].
    pub fn from_verified_slot(
        slot: &VerifiedImplSlot,
        artifact_castore_root: &str,
        receipt: &InstalledSlotReceipt,
    ) -> Result<Self, MantleError> {
        if receipt.abi_id() != slot.abi_id()
            || receipt.contract_id() != slot.contract_id()
            || receipt.spec_id() != slot.spec_id()
            || receipt.artifact_blake3() != slot.artifact_blake3()
        {
            return Err(MantleError::CasitaEnvelopeInvalid(
                "InstalledSlotReceipt identity disagrees with VerifiedImplSlot".to_string(),
            ));
        }
        let _ = parse_mantle_castore_root_name(artifact_castore_root)?;
        let step_bound = slot.proven_step_bound();
        let step_bound_domain = MantleInputDomain::from_input_domain(step_bound.input_domain())?;
        let meta = Self {
            schema: MANTLE_ACTIVE_SLOT_META_SCHEMA.to_string(),
            abi_id: slot.abi_id().to_hex(),
            contract_id: slot.contract_id().to_hex(),
            spec_id: slot.spec_id().to_hex(),
            artifact_blake3: slot.artifact_blake3().to_hex(),
            bundle_blake3: slot.bundle_blake3().to_hex(),
            artifact_castore_root: artifact_castore_root.to_string(),
            step_bound_unit: step_bound.unit().as_str().to_string(),
            step_bound_accounting_rule: step_bound.accounting_rule().as_str().to_string(),
            step_bound_domain,
            step_bound_expr_json: step_bound.expr().to_canonical_json(),
            proven_step_bound_at_min: slot.proven_step_bound_at_min(),
            proven_stack_bytes: slot.proven_stack_bytes(),
            execution_model: slot.execution_model().label().to_string(),
            slot_receipt_blake3: receipt.slot_receipt_blake3().to_hex(),
        };
        meta.validate()?;
        Ok(meta)
    }

    /// Parse the recorded [`ResourceUnit`] strictly.
    pub fn parse_step_bound_unit(&self) -> Result<ResourceUnit, MantleError> {
        ResourceUnit::parse_strict(&self.step_bound_unit).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid step_bound_unit: {err}"))
        })
    }

    /// Parse the recorded [`AccountingRule`] strictly.
    pub fn parse_step_bound_accounting_rule(&self) -> Result<AccountingRule, MantleError> {
        parse_accounting_rule_strict(&self.step_bound_accounting_rule)
    }

    /// Parse the recorded [`InputDomain`] strictly.
    pub fn parse_step_bound_domain(&self) -> Result<InputDomain, MantleError> {
        self.step_bound_domain.to_input_domain()
    }

    /// Parse the recorded [`BoundExpr`] strictly.
    pub fn parse_step_bound_expr(&self) -> Result<BoundExpr, MantleError> {
        BoundExpr::from_canonical_json(&self.step_bound_expr_json).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid step_bound_expr_json: {err}"))
        })
    }

    /// Parse the recorded admitted [`ExecutionModel`] strictly (rejects model-only).
    pub fn parse_execution_model(&self) -> Result<ExecutionModel, MantleError> {
        parse_admitted_execution_model_strict(&self.execution_model)
    }

    /// Strictly validate every field (exhaustive destructuring, zero `..` wildcards).
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema,
            abi_id,
            contract_id,
            spec_id,
            artifact_blake3,
            bundle_blake3,
            artifact_castore_root,
            step_bound_unit,
            step_bound_accounting_rule,
            step_bound_domain,
            step_bound_expr_json,
            proven_step_bound_at_min,
            proven_stack_bytes,
            execution_model,
            slot_receipt_blake3,
        } = self;

        if schema != MANTLE_ACTIVE_SLOT_META_SCHEMA {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unsupported active slot metadata schema `{schema}` (expected `{MANTLE_ACTIVE_SLOT_META_SCHEMA}`)"
            )));
        }
        let _ = AbiId::parse_hex(abi_id).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid active slot abi_id: {err}"))
        })?;
        let _ = ContractId::parse_hex(contract_id).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid active slot contract_id: {err}"))
        })?;
        let _ = SpecId::parse_hex(spec_id).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid active slot spec_id: {err}"))
        })?;
        let _ = Blake3Hex32::parse_hex(artifact_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "invalid active slot artifact_blake3: {err}"
            ))
        })?;
        let _ = Blake3Hex32::parse_hex(bundle_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid active slot bundle_blake3: {err}"))
        })?;
        let _ = parse_mantle_castore_root_name(artifact_castore_root)?;
        let _ = Blake3Hex32::parse_hex(slot_receipt_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "invalid active slot slot_receipt_blake3: {err}"
            ))
        })?;

        let unit = ResourceUnit::parse_strict(step_bound_unit).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid step_bound_unit: {err}"))
        })?;
        let rule = parse_accounting_rule_strict(step_bound_accounting_rule)?;
        if rule.expected_unit() != unit {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "step_bound_accounting_rule `{}` disagrees with unit `{}`",
                rule.as_str(),
                unit.as_str()
            )));
        }
        let domain = step_bound_domain.to_input_domain()?;
        let expr = BoundExpr::from_canonical_json(step_bound_expr_json).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid step_bound_expr_json: {err}"))
        })?;
        expr.validate_no_placeholder().map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid step_bound_expr_json: {err}"))
        })?;
        expr.validate_vars_declared(&domain).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("step_bound_expr_json domain mismatch: {err}"))
        })?;
        let mut min_env = BTreeMap::new();
        for (k, range) in &domain.params {
            min_env.insert(k.clone(), range.min);
        }
        let computed_at_min = expr.eval_u64(&min_env).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "failed evaluating step_bound_expr_json at domain min: {err}"
            ))
        })?;
        if computed_at_min != *proven_step_bound_at_min {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "proven_step_bound_at_min ({proven_step_bound_at_min}) disagrees with expr at domain min ({computed_at_min})"
            )));
        }
        if *proven_stack_bytes == 0 || *proven_stack_bytes == u64::MAX {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "proven_stack_bytes ({proven_stack_bytes}) must be finite and non-zero"
            )));
        }
        let _ = parse_admitted_execution_model_strict(execution_model)?;
        Ok(())
    }

    /// Validate and serialize canonically as JSON bytes.
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec(self).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize active slot metadata: {err}"))
        })?;
        if bytes.len() > MAX_ACTIVE_SLOT_META_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "serialized active slot metadata size {} exceeds maximum {MAX_ACTIVE_SLOT_META_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Parse and strictly validate from JSON bytes (rejects duplicate keys and unknown fields).
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_ACTIVE_SLOT_META_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "active slot metadata size {} exceeds maximum {MAX_ACTIVE_SLOT_META_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let meta: Self = serde_json::from_slice(raw).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("parse active slot metadata: {err}"))
        })?;
        meta.validate()?;
        Ok(meta)
    }
}

/// Pure `#![no_std]` incumbent preference check comparing a newly verified [`VerifiedImplSlot`]
/// against a persisted cross-restart [`MantleActiveSlotMetadata`] record using
/// [`noble_verify_core::resource_bound::compare_bounds`] over a common input domain.
///
/// Refuses to clobber a strictly tighter, equal, crossing, or domain/unit-incomparable incumbent!
pub fn compare_candidate_against_persisted_incumbent(
    incumbent: &MantleActiveSlotMetadata,
    candidate: &VerifiedImplSlot,
) -> Result<PreferenceDecision, StoreError> {
    incumbent.validate()?;

    let incumbent_abi = AbiId::parse_hex(&incumbent.abi_id)?;
    if &incumbent_abi != candidate.abi_id() {
        return Err(StoreError::Core(CoreError::EligibilityRejected(
            EligibilityRejection::new(
                E_STORE_CONTRACT_OR_ABI_MISMATCH,
                format!(
                    "candidate abi_id `{}` disagrees with persisted incumbent `{}`",
                    candidate.abi_id().to_hex(),
                    incumbent_abi.to_hex()
                ),
            ),
        )));
    }
    let incumbent_contract = ContractId::parse_hex(&incumbent.contract_id)?;
    if &incumbent_contract != candidate.contract_id() {
        return Err(StoreError::Core(CoreError::EligibilityRejected(
            EligibilityRejection::new(
                E_STORE_CONTRACT_OR_ABI_MISMATCH,
                format!(
                    "candidate contract_id `{}` disagrees with persisted incumbent `{}`",
                    candidate.contract_id().to_hex(),
                    incumbent_contract.to_hex()
                ),
            ),
        )));
    }
    let incumbent_spec = SpecId::parse_hex(&incumbent.spec_id)?;
    if &incumbent_spec != candidate.spec_id() {
        return Err(StoreError::Core(CoreError::EligibilityRejected(
            EligibilityRejection::new(
                E_STORE_CONTRACT_OR_ABI_MISMATCH,
                format!(
                    "candidate spec_id `{}` disagrees with persisted incumbent `{}`",
                    candidate.spec_id().to_hex(),
                    incumbent_spec.to_hex()
                ),
            ),
        )));
    }

    let unit = incumbent.parse_step_bound_unit()?;
    let rule = incumbent.parse_step_bound_accounting_rule()?;
    let domain = incumbent.parse_step_bound_domain()?;
    let expr = incumbent.parse_step_bound_expr()?;
    let exec_model = incumbent.parse_execution_model()?;

    // Ephemeral comparison-only ProvenBound: never returned and never constructs any admission token.
    let incumbent_bound = ProvenBound::new(
        unit,
        domain,
        expr,
        exec_model,
        rule,
        "MantleActiveSlotMetadata.incumbent_comparison_only",
    )
    .map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "failed reconstructing incumbent comparison bound: {err}"
        ))
    })?;

    let mut min_point = BTreeMap::new();
    for (k, range) in &candidate.proven_step_bound().input_domain().params {
        min_point.insert(k.clone(), range.min);
    }

    match compare_bounds(candidate.proven_step_bound(), &incumbent_bound, &[min_point]) {
        Ok(BoundOrder::LhsStrictlyTighter) => Ok(PreferenceDecision::PreferCandidate(
            SelectionBasis::ProvenStepBoundStrictlyTighter,
        )),
        Ok(BoundOrder::RhsStrictlyTighter) => Ok(PreferenceDecision::RetainCurrent),
        Ok(BoundOrder::EqualOnDomain) => {
            if candidate.proven_stack_bytes() < incumbent.proven_stack_bytes {
                Ok(PreferenceDecision::PreferCandidate(
                    SelectionBasis::ProvenStackBoundStrictlyTighter,
                ))
            } else {
                Ok(PreferenceDecision::RetainCurrent)
            }
        }
        Ok(BoundOrder::IncomparableCrossing {
            lhs_smaller_at: _,
            rhs_smaller_at: _,
            lhs_at_first: _,
            rhs_at_first: _,
            lhs_at_second: _,
            rhs_at_second: _,
        }) => Ok(PreferenceDecision::RetainCurrent),
        Err(err)
            if err.code == E_BOUND_UNIT_MISMATCH
                || err.code == E_BOUND_DOMAIN_MISMATCH
                || err.code == E_BOUND_ACCOUNTING_MISMATCH =>
        {
            Ok(PreferenceDecision::RetainCurrent)
        }
        Err(err) => Err(MantleError::CasitaEnvelopeInvalid(format!(
            "incumbent bound comparison failed: {err}"
        ))
        .into()),
    }
}

// ---------------------------------------------------------------------------
// 9. Mantle `crunch-store` Bridge Export & Verification Codec
// ---------------------------------------------------------------------------

const MANTLE_CRUNCH_BRIDGE_DIGEST_DOMAIN: &[u8] = b"noble-mantle-crunch-bridge/v1\0";

/// Pure `#![no_std]` content-addressed export manifest bridging a Noble Mantle state directory
/// with Mantle's `crunch-store` root & retention-interest model.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleCrunchBridgeExport {
    pub schema: String,
    pub store_identity: MantleStoreIdentityRecord,
    pub logical_prefix: String,
    pub backend: MantleStoreBackend,
    pub exported_slots: Vec<MantleActiveSlotMetadata>,
    pub castore_roots: Vec<String>,
    pub output_roots: Vec<String>,
    pub retention_interests: Vec<MantleRetentionInterest>,
    pub export_blake3: String,
}

impl MantleCrunchBridgeExport {
    /// Build a deterministically ordered, validated, and canonically hashed bridge export.
    pub fn build(
        store_identity: MantleStoreIdentityRecord,
        logical_prefix: String,
        backend: MantleStoreBackend,
        mut exported_slots: Vec<MantleActiveSlotMetadata>,
        mut castore_roots: Vec<String>,
        mut output_roots: Vec<String>,
        mut retention_interests: Vec<MantleRetentionInterest>,
    ) -> Result<Self, MantleError> {
        exported_slots.sort_by(|a, b| a.abi_id.cmp(&b.abi_id));
        castore_roots.sort();
        output_roots.sort();
        retention_interests.sort_by(|a, b| a.abi_id.cmp(&b.abi_id));

        let mut export = Self {
            schema: MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA.to_string(),
            store_identity,
            logical_prefix,
            backend,
            exported_slots,
            castore_roots,
            output_roots,
            retention_interests,
            export_blake3: String::new(),
        };
        let digest = export.compute_export_blake3()?;
        export.export_blake3 = digest.to_hex();
        export.validate()?;
        Ok(export)
    }

    /// Compute the canonical BLAKE3 digest over EVERY field (exhaustive destructuring, zero `..`).
    pub fn compute_export_blake3(&self) -> Result<Blake3Hex32, MantleError> {
        let Self {
            schema,
            store_identity,
            logical_prefix,
            backend,
            exported_slots,
            castore_roots,
            output_roots,
            retention_interests,
            export_blake3: _,
        } = self;

        let MantleStoreIdentityRecord {
            schema: id_schema,
            logical_prefix: id_prefix,
            trust_policy_id: id_trust,
            backend: id_backend,
        } = store_identity;

        let mut h = blake3::Hasher::new();
        h.update(MANTLE_CRUNCH_BRIDGE_DIGEST_DOMAIN);
        hash_len_prefixed_str(&mut h, schema)?;
        hash_len_prefixed_str(&mut h, id_schema)?;
        hash_len_prefixed_str(&mut h, id_prefix)?;
        hash_len_prefixed_str(&mut h, id_trust)?;
        match id_backend {
            Some(b) => {
                h.update(&[1u8]);
                hash_len_prefixed_str(&mut h, b)?;
            }
            None => {
                h.update(&[0u8]);
            }
        }
        hash_len_prefixed_str(&mut h, logical_prefix)?;
        hash_len_prefixed_str(&mut h, backend.as_str())?;

        hash_count(&mut h, exported_slots.len())?;
        for slot in exported_slots {
            let slot_bytes = slot.to_canonical_json_bytes()?;
            hash_len_prefixed_bytes(&mut h, &slot_bytes)?;
        }

        hash_count(&mut h, castore_roots.len())?;
        for root in castore_roots {
            hash_len_prefixed_str(&mut h, root)?;
        }

        hash_count(&mut h, output_roots.len())?;
        for root in output_roots {
            hash_len_prefixed_str(&mut h, root)?;
        }

        hash_count(&mut h, retention_interests.len())?;
        for interest in retention_interests {
            let interest_bytes = interest.to_canonical_json_bytes()?;
            hash_len_prefixed_bytes(&mut h, &interest_bytes)?;
        }

        Ok(Blake3Hex32::from_bytes(*h.finalize().as_bytes()))
    }

    /// Validate schema, store identity, bounds, cross-references, and `export_blake3`
    /// (exhaustive destructuring, zero `..` wildcards).
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema,
            store_identity,
            logical_prefix,
            backend,
            exported_slots,
            castore_roots,
            output_roots,
            retention_interests,
            export_blake3,
        } = self;

        if schema != MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unsupported crunch bridge export schema `{schema}` (expected `{MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA}`)"
            )));
        }
        let _ = validate_mantle_store_identity(
            Some(store_identity),
            *backend,
            logical_prefix,
            &store_identity.trust_policy_id,
        )?;
        if exported_slots.len() > MAX_BRIDGE_EXPORT_SLOTS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "exported_slots count {} exceeds maximum {MAX_BRIDGE_EXPORT_SLOTS}",
                exported_slots.len()
            )));
        }
        if castore_roots.len() > MAX_BRIDGE_EXPORT_ROOTS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "castore_roots count {} exceeds maximum {MAX_BRIDGE_EXPORT_ROOTS}",
                castore_roots.len()
            )));
        }
        if output_roots.len() > MAX_BRIDGE_EXPORT_ROOTS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "output_roots count {} exceeds maximum {MAX_BRIDGE_EXPORT_ROOTS}",
                output_roots.len()
            )));
        }
        if retention_interests.len() > MAX_BRIDGE_EXPORT_SLOTS {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "retention_interests count {} exceeds maximum {MAX_BRIDGE_EXPORT_SLOTS}",
                retention_interests.len()
            )));
        }

        let mut castore_set: BTreeSet<&str> = BTreeSet::new();
        for root in castore_roots {
            let _ = parse_mantle_castore_root_name(root)?;
            if !castore_set.insert(root.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "duplicate castore root `{root}` in bridge export"
                )));
            }
        }

        let mut output_set: BTreeSet<&str> = BTreeSet::new();
        for root in output_roots {
            let _ = parse_mantle_output_root_name(root)?;
            if !output_set.insert(root.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "duplicate output root `{root}` in bridge export"
                )));
            }
        }

        let mut seen_slot_abis: BTreeSet<&str> = BTreeSet::new();
        for slot in exported_slots {
            slot.validate()?;
            if !seen_slot_abis.insert(slot.abi_id.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "duplicate exported slot abi_id `{}`",
                    slot.abi_id
                )));
            }
            if !castore_set.contains(slot.artifact_castore_root.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "exported slot `{}` references castore root `{}` absent from castore_roots",
                    slot.abi_id, slot.artifact_castore_root
                )));
            }
        }

        let mut seen_interest_abis: BTreeSet<&str> = BTreeSet::new();
        for interest in retention_interests {
            interest.validate()?;
            if !seen_interest_abis.insert(interest.abi_id.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "duplicate retention interest abi_id `{}`",
                    interest.abi_id
                )));
            }
            for pinned in &interest.pinned_roots {
                if !castore_set.contains(pinned.as_str()) && !output_set.contains(pinned.as_str()) {
                    return Err(MantleError::CasitaEnvelopeInvalid(format!(
                        "retention interest `{}` pins root `{pinned}` absent from bridge export",
                        interest.abi_id
                    )));
                }
            }
        }

        let declared = Blake3Hex32::parse_hex(export_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid export_blake3: {err}"))
        })?;
        let expected = self.compute_export_blake3()?;
        if declared != expected {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "bridge export_blake3 mismatch: declared {}, computed {}",
                declared.to_hex(),
                expected.to_hex()
            )));
        }
        Ok(())
    }

    /// Validate and serialize canonically as pretty JSON bytes.
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec_pretty(self).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize bridge export: {err}"))
        })?;
        if bytes.len() > MAX_BRIDGE_EXPORT_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "serialized bridge export size {} exceeds maximum {MAX_BRIDGE_EXPORT_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Parse and strictly validate from JSON bytes (rejects duplicate keys and unknown fields).
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_BRIDGE_EXPORT_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "bridge export size {} exceeds maximum {MAX_BRIDGE_EXPORT_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let parsed: Self = serde_json::from_slice(raw).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("parse bridge export: {err}"))
        })?;
        parsed.validate()?;
        Ok(parsed)
    }
}

/// Pure `#![no_std]` recipe-indexed castore realization cache pointer persisted under
/// `noble-index/recipes/<recipe_blake3>.json`.
///
/// SECURITY BOUNDARY (Noble Never-Regress #1/#3/#16):
/// Strictly a **reproducible artifact cache pointer**. It NEVER constructs or bypasses
/// [`crate::core::AdmissionReceipt`], [`VerifiedImplSlot`], or
/// `noble_verify_core::evidence::AdmissionCapability`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MantleRecipeCachePointer {
    pub schema: String,
    pub recipe_blake3: String,
    pub recipe_castore_root: String,
    pub expected_output_blake3: String,
    pub output_castore_root: String,
    pub output_is_chunked: bool,
    pub output_byte_len: u64,
}

impl MantleRecipeCachePointer {
    /// Strictly validate every field (exhaustive destructuring, ZERO `..` wildcards).
    pub fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema,
            recipe_blake3,
            recipe_castore_root,
            expected_output_blake3,
            output_castore_root,
            output_is_chunked: _,
            output_byte_len,
        } = self;

        if schema != MANTLE_RECIPE_CACHE_POINTER_SCHEMA {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "unsupported recipe cache pointer schema `{schema}` (expected `{MANTLE_RECIPE_CACHE_POINTER_SCHEMA}`)"
            )));
        }
        let _ = Blake3Hex32::parse_hex(recipe_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid recipe_blake3: {err}"))
        })?;
        let _ = parse_mantle_castore_root_name(recipe_castore_root)?;
        let _ = Blake3Hex32::parse_hex(expected_output_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid expected_output_blake3: {err}"))
        })?;
        let _ = parse_mantle_castore_root_name(output_castore_root)?;
        if *output_byte_len > MAX_CASTORE_PAYLOAD_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "recipe cache output_byte_len {output_byte_len} exceeds maximum {MAX_CASTORE_PAYLOAD_BYTES}"
            )));
        }
        Ok(())
    }

    /// Validate and serialize canonically as JSON bytes.
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec(self).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize recipe cache pointer: {err}"))
        })?;
        if bytes.len() > MAX_RECIPE_CACHE_POINTER_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "serialized recipe cache pointer size {} exceeds maximum {MAX_RECIPE_CACHE_POINTER_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Parse and strictly validate from JSON bytes (rejects duplicate keys and unknown fields).
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_RECIPE_CACHE_POINTER_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "recipe cache pointer size {} exceeds maximum {MAX_RECIPE_CACHE_POINTER_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let ptr: Self = serde_json::from_slice(raw).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("parse recipe cache pointer: {err}"))
        })?;
        ptr.validate()?;
        Ok(ptr)
    }
}

fn hash_count(h: &mut blake3::Hasher, count: usize) -> Result<(), MantleError> {
    let n = u64::try_from(count).map_err(|_| {
        MantleError::CasitaEnvelopeInvalid("collection length exceeds u64".to_string())
    })?;
    h.update(&n.to_le_bytes());
    Ok(())
}

fn hash_len_prefixed_bytes(h: &mut blake3::Hasher, bytes: &[u8]) -> Result<(), MantleError> {
    hash_count(h, bytes.len())?;
    h.update(bytes);
    Ok(())
}

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) -> Result<(), MantleError> {
    hash_len_prefixed_bytes(h, s.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_ed25519_b64() -> &'static str {
        // 32 bytes of 0x11 encoded in canonical RFC 4648 standard base64 (44 chars, 1 `=` pad)
        "ERERERERERERERERERERERERERERERERERERERERERE="
    }

    #[test]
    fn backend_profiles_and_parsing_match_mantle() {
        assert_eq!(
            MantleStoreBackend::parse_str("snix"),
            Ok(MantleStoreBackend::Snix)
        );
        assert_eq!(
            MantleStoreBackend::parse_str("casita"),
            Ok(MantleStoreBackend::Casita)
        );
        let err = MantleStoreBackend::parse_str("sqlite").unwrap_err();
        assert!(err.to_string().starts_with("store-backend-unknown: sqlite"));

        let snix = MantleStoreBackend::Snix.profile();
        assert!(snix.overlay_composition);
        assert!(snix.atomic_batch_import);
        assert!(snix.rust_unit_cache);
        assert!(snix.unsigned_admission);
        assert_eq!(snix.max_root_changes, None);

        let casita = MantleStoreBackend::Casita.profile();
        assert!(!casita.overlay_composition);
        assert!(casita.atomic_batch_import);
        assert!(casita.rust_unit_cache);
        assert!(!casita.unsigned_admission);
        assert_eq!(casita.max_root_changes, Some(1024));
    }

    #[test]
    fn identity_validation_enforces_v1_v2_and_exact_error_prefixes() {
        let v1 = MantleStoreIdentityRecord {
            schema: MANTLE_STORE_STATE_SCHEMA_V1.to_string(),
            logical_prefix: "/nix/store".to_string(),
            trust_policy_id: "noble-pcc-v1".to_string(),
            backend: None,
        };
        assert_eq!(
            validate_mantle_store_identity(
                Some(&v1),
                MantleStoreBackend::Snix,
                "/nix/store",
                "noble-pcc-v1"
            ),
            Ok(MantleIdentityValidationDecision::ReuseExisting)
        );
        let mismatch = validate_mantle_store_identity(
            Some(&v1),
            MantleStoreBackend::Casita,
            "/nix/store",
            "noble-pcc-v1",
        )
        .unwrap_err();
        assert_eq!(
            mismatch.to_string(),
            "store-backend-mismatch: requested casita, state declares snix"
        );

        let id_mismatch = validate_mantle_store_identity(
            Some(&v1),
            MantleStoreBackend::Snix,
            "/other/store",
            "noble-pcc-v1",
        )
        .unwrap_err();
        assert!(id_mismatch
            .to_string()
            .starts_with("store-identity-mismatch: "));
    }

    #[test]
    fn castore_node_roundtrip_and_trailing_byte_rejection() {
        let node = MantleCastoreNode {
            payload_blake3: Blake3Hex32::of_bytes(b"hello-castore"),
            size: 13,
            executable: true,
            kind: MantlePayloadKind::ArtifactBytes,
        };
        let encoded = node.encode_canonical_bytes();
        assert_eq!(
            MantleCastoreNode::decode_canonical_bytes(&encoded),
            Ok(node.clone())
        );

        let mut trailing = encoded.clone();
        trailing.push(0x00);
        let err = MantleCastoreNode::decode_canonical_bytes(&trailing).unwrap_err();
        assert!(err.to_string().starts_with("casita-envelope-invalid: "));

        let (root_name, digest) = mantle_castore_root_name(&encoded);
        assert_eq!(parse_mantle_castore_root_name(&root_name), Ok(digest));
    }

    #[test]
    fn trust_policy_parser_and_strict_base64() {
        let raw = format!("# comment\nbuilder-1:{}\n", sample_ed25519_b64());
        let policy = parse_mantle_trust_policy_bytes(raw.as_bytes()).expect("valid policy");
        assert_eq!(policy.keys().len(), 1);
        assert_eq!(policy.keys()[0].name(), "builder-1");
        assert_eq!(policy.keys()[0].ed25519_pubkey(), &[0x11u8; 32]);

        let err = parse_mantle_trust_policy_bytes(b"# empty\n").unwrap_err();
        assert!(err.to_string().starts_with("casita-trust-policy-invalid: "));
    }

    #[test]
    fn chunked_option_b_base_prefix_deduplicates_deterministically() {
        let mut base = Vec::new();
        for i in 0..400u32 {
            base.extend_from_slice(
                format!("{{\"decl\":\"Lean.Std.base_{i:04}\",\"body\":\"constant_base_line\"}}\n")
                    .as_bytes(),
            );
        }
        let mut export_a = base.clone();
        export_a.extend_from_slice(b"{\"decl\":\"KernelA.main\",\"body\":\"kernel_a_delta\"}\n");
        let mut export_b = base.clone();
        export_b.extend_from_slice(b"{\"decl\":\"KernelB.main\",\"body\":\"kernel_b_delta\"}\n");

        let (man_a, chunks_a) = chunk_option_b_export(&export_a, 4096).expect("chunk a");
        let (man_b, _chunks_b) = chunk_option_b_export(&export_b, 4096).expect("chunk b");
        assert!(man_a.chunks.len() >= 4);
        assert_eq!(man_a.chunks[0].castore_root, man_b.chunks[0].castore_root);
        assert_eq!(man_a.chunks[1].castore_root, man_b.chunks[1].castore_root);

        let raw_a = reassemble_option_b_export(
            &man_a,
            &chunks_a.iter().map(|(_, b)| b.clone()).collect::<Vec<_>>(),
        )
        .expect("reassemble a");
        assert_eq!(raw_a, export_a);
    }

    #[test]
    fn active_slot_metadata_and_crunch_bridge_export_nostd_roundtrip_and_tamper() {
        let abi = AbiId::from_digest(Blake3Hex32::of_bytes(b"nostd-abi"));
        let contract = ContractId::from_digest(Blake3Hex32::of_bytes(b"nostd-contract"));
        let spec = SpecId::from_digest(Blake3Hex32::of_bytes(b"nostd-spec"));
        let art_bytes = b"\x90\xc3";
        let art_digest = Blake3Hex32::of_bytes(art_bytes);
        let node = MantleCastoreNode {
            payload_blake3: art_digest.clone(),
            size: art_bytes.len() as u64,
            executable: true,
            kind: MantlePayloadKind::ArtifactBytes,
        };
        let (art_root, _) = node.castore_root_name();
        let receipt_digest = Blake3Hex32::of_bytes(b"nostd-receipt");

        let meta = MantleActiveSlotMetadata {
            schema: MANTLE_ACTIVE_SLOT_META_SCHEMA.to_string(),
            abi_id: abi.to_hex(),
            contract_id: contract.to_hex(),
            spec_id: spec.to_hex(),
            artifact_blake3: art_digest.to_hex(),
            bundle_blake3: Blake3Hex32::of_bytes(b"nostd-bundle").to_hex(),
            artifact_castore_root: art_root.clone(),
            step_bound_unit: ResourceUnit::InclusiveNativeInstructions.as_str().to_string(),
            step_bound_accounting_rule: AccountingRule::InclusiveNativeInsnCount
                .as_str()
                .to_string(),
            step_bound_domain: MantleInputDomain {
                name: "const".to_string(),
                params: BTreeMap::new(),
            },
            step_bound_expr_json: BoundExpr::Const(42).to_canonical_json(),
            proven_step_bound_at_min: 42,
            proven_stack_bytes: 64,
            execution_model: ExecutionModel::X86_64StoreWorld.label().to_string(),
            slot_receipt_blake3: receipt_digest.to_hex(),
        };
        let meta_bytes = meta.to_canonical_json_bytes().expect("serialize meta");
        assert_eq!(
            MantleActiveSlotMetadata::from_json_bytes(&meta_bytes).expect("parse meta"),
            meta
        );

        let mut bad_meta = meta.clone();
        bad_meta.proven_step_bound_at_min = 41;
        assert!(bad_meta
            .validate()
            .unwrap_err()
            .to_string()
            .starts_with("casita-envelope-invalid: "));

        let id = MantleStoreIdentityRecord::new_v2(
            MantleStoreBackend::Casita,
            "/crunch/store",
            "trust-v1",
        )
        .expect("id");
        let interest = MantleRetentionInterest {
            schema_version: MANTLE_INTEREST_SCHEMA_VERSION,
            owner: "noble-runtime".to_string(),
            logical_path: format!("/crunch/store/noble-slot-{}", abi.to_hex()),
            reason: "active".to_string(),
            pinned_roots: vec![art_root.clone()],
            abi_id: abi.to_hex(),
            slot_receipt_blake3: receipt_digest.to_hex(),
        };
        let export = MantleCrunchBridgeExport::build(
            id,
            "/crunch/store".to_string(),
            MantleStoreBackend::Casita,
            vec![meta],
            vec![art_root],
            Vec::new(),
            vec![interest],
        )
        .expect("build bridge export");
        let export_bytes = export.to_canonical_json_bytes().expect("serialize export");
        assert_eq!(
            MantleCrunchBridgeExport::from_json_bytes(&export_bytes).expect("parse export"),
            export
        );

        let mut bad_export = export;
        bad_export.export_blake3 = "00".repeat(32);
        assert!(bad_export
            .validate()
            .unwrap_err()
            .to_string()
            .starts_with("casita-envelope-invalid: "));
    }
}
