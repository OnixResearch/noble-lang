#![forbid(unsafe_code)]
//! Pure Hexagonal / FCIS Core for Noble's Offline-First Zero-Trust Code/Proof Store.
//!
//! Zero `iroh`, zero `tokio`, zero network I/O, zero subprocess calls, zero ambient clock/RNG.
//! All proof/admission witnesses (`AdmissionReceipt`, `VerifiedImplSlot`, `InstalledSlotReceipt`)
//! have private constructors and NEVER derive `Deserialize`.
//!
//! Structural guarantees:
//! - Every `AdmissionReceipt` MUST be constructed from a Step 3 `AdmissionCapability`
//!   (`noble_verify_core::evidence::AdmissionCapability`).
//! - Preserves all 6 hostile-store consumer-owned callee bindings (`entry_precondition`,
//!   `target_offset`, `callee_bytes_blake3`, `contract_id`, `exec_fn`, `peak_stack_fn` > 0)
//!   plus transitive dependency compatibility checks.
//! - Replaces `PerformanceRank::strictly_better_than` with the 3-step selection pipeline:
//!   1. Eligibility (contract, domain, stack capacity, resource budget, ISA, leakage policy)
//!   2. Preference (`compare_bounds` on comparable `ProvenBound`s, or explicit zero-proof
//!      `HeuristicBenchmark` for incomparable/crossing ties)
//!   3. Binding (linked layout validation + fresh artifact-bound `InstalledSlotReceipt`).

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use noble_verify_core::evidence::{
    AdmissionCapability, AdmissionSlotBinding, AdmittedTargetModel, EstablishedProperties,
    ExecutionModel, LeakagePolicyKind, ReleaseProfile, ResearchEvidence,
};
use noble_verify_core::pilot_binding::{HintFragment, ValidatedImageBinding};
use noble_verify_core::resource_bound::{
    compare_bounds, BoundExpr, BoundOrder, InputDomain, ProvenBound, ResourceUnit,
};
use serde::{Deserialize, Serialize};

/// Hard wire cap on a single serialized `ImplBundle` (4 MiB).
pub const MAX_BUNDLE_BYTES: usize = 4 * 1024 * 1024;
/// Hard cap on decoded machine-code / artifact bytes (2 MiB).
pub const MAX_ARTIFACT_BYTES: usize = 2 * 1024 * 1024;
/// Hard cap on witness payload text inside a bundle (2 MiB).
pub const MAX_WITNESS_BYTES: usize = 2 * 1024 * 1024;
/// Hard cap on serialized `ContractEntry` wire bytes (64 KiB).
pub const MAX_CONTRACT_ENTRY_BYTES: usize = 64 * 1024;
/// Hard cap on doc entries processed per subscribed `AbiId` during a sync cycle.
pub const MAX_DOCS_PER_ABI: usize = 256;
/// Hard cap on distinct untrusted authors accepted per sync cycle.
pub const MAX_AUTHORS_PER_SYNC: usize = 64;
/// Maximum JSON nesting depth accepted by the strict duplicate-key validator.
pub const MAX_JSON_DEPTH: usize = 32;
/// Maximum transitive dependencies carried on a single `CalleeBindingRecord`.
pub const MAX_TRANSITIVE_DEPS: usize = 128;

const BUNDLE_DOMAIN_SEP: &[u8] = b"noble-impl-bundle/v1\0";
const CONTRACT_ENTRY_DOMAIN_SEP: &[u8] = b"noble-contract-entry/v1\0";
const LAYOUT_BINDING_DOMAIN_SEP: &[u8] = b"noble-linked-layout-binding/v1\0";
const SLOT_RECEIPT_DOMAIN_SEP: &[u8] = b"noble-installed-slot-receipt/v2\0";

/// Denial code: fake or zero peak-stack function rejected fail-closed.
pub const E_STORE_ZERO_PEAK_STACK_FN: &str = "E_STORE_ZERO_PEAK_STACK_FN";
/// Denial code: execution function (`exec_fn`) disagrees with the certified execution model.
pub const E_STORE_EXEC_FN_MISMATCH: &str = "E_STORE_EXEC_FN_MISMATCH";
/// Denial code: transitive callee dependency is incompatible with caller policy or model.
pub const E_STORE_INCOMPATIBLE_TRANSITIVE_DEP: &str = "E_STORE_INCOMPATIBLE_TRANSITIVE_DEP";
/// Denial code: untrusted bundle claimed a stack or step bound smaller than the proven bound.
pub const E_STORE_CLAIM_BELOW_PROVEN: &str = "E_STORE_CLAIM_BELOW_PROVEN";
/// Denial code: candidate exceeds caller's stack capacity (lower step bound NEVER overrides stack).
pub const E_STORE_STACK_CAPACITY_EXCEEDED: &str = "E_STORE_STACK_CAPACITY_EXCEEDED";
/// Denial code: candidate exceeds caller's execution resource budget.
pub const E_STORE_RESOURCE_BUDGET_EXCEEDED: &str = "E_STORE_RESOURCE_BUDGET_EXCEEDED";
/// Denial code: candidate ISA (or transitive dep ISA) is unsupported by caller policy.
pub const E_STORE_ISA_UNSUPPORTED: &str = "E_STORE_ISA_UNSUPPORTED";
/// Denial code: candidate fails caller's security / leakage policy.
pub const E_STORE_LEAKAGE_POLICY_UNMET: &str = "E_STORE_LEAKAGE_POLICY_UNMET";
/// Denial code: candidate input domain does not cover caller's required input domain.
pub const E_STORE_DOMAIN_INCOMPATIBLE: &str = "E_STORE_DOMAIN_INCOMPATIBLE";
/// Denial code: candidate contract or ABI does not match caller's requirement.
pub const E_STORE_CONTRACT_OR_ABI_MISMATCH: &str = "E_STORE_CONTRACT_OR_ABI_MISMATCH";
/// Denial code: model-only artifact (`NobleRegionMachine`) cannot be admitted or installed.
pub const E_STORE_MODEL_ONLY_FORBIDDEN: &str = "E_STORE_MODEL_ONLY_FORBIDDEN";
/// Denial code: linked layout validation failed for installed/swapped artifact image.
pub const E_STORE_LINKED_LAYOUT_INVALID: &str = "E_STORE_LINKED_LAYOUT_INVALID";

// ---------------------------------------------------------------------------
// Pure zero-dependency lowercase hex helpers (zero `hex` crate dependency)
// ---------------------------------------------------------------------------

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

/// Encode arbitrary bytes as canonical lowercase hexadecimal.
pub fn encode_hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(HEX_LOWER[(b >> 4) as usize] as char);
        out.push(HEX_LOWER[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode arbitrary-length lowercase or uppercase hex into bytes (strict even-length check).
pub fn decode_hex_bytes(s: &str) -> Result<Vec<u8>, CoreError> {
    if !s.len().is_multiple_of(2) {
        return Err(CoreError::InvalidArtifactHex(format!(
            "odd hex length {}",
            s.len()
        )));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = decode_nibble(bytes[i])
            .ok_or_else(|| CoreError::InvalidArtifactHex(format!("invalid hex byte at {i}")))?;
        let lo = decode_nibble(bytes[i.saturating_add(1)]).ok_or_else(|| {
            CoreError::InvalidArtifactHex(format!("invalid hex byte at {}", i.saturating_add(1)))
        })?;
        out.push((hi << 4) | lo);
        i = i.saturating_add(2);
    }
    Ok(out)
}

fn decode_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Private-constructor validated domain newtypes (make invalid states unrepresentable)
// ---------------------------------------------------------------------------

/// Validated 32-byte BLAKE3 digest represented canonically as 64 lowercase hex chars.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Blake3Hex32([u8; 32]);

impl Blake3Hex32 {
    /// Compute the BLAKE3 digest of `bytes`.
    pub fn of_bytes(bytes: &[u8]) -> Self {
        Self(*blake3::hash(bytes).as_bytes())
    }

    /// Construct directly from a 32-byte array.
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Parse a strictly canonical 64-character lowercase hexadecimal BLAKE3 digest.
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        if s.len() != 64 {
            return Err(CoreError::InvalidDigest(format!(
                "expected 64 lowercase hex chars, got length {}",
                s.len()
            )));
        }
        let bytes = s.as_bytes();
        let mut out = [0u8; 32];
        for (idx, slot) in out.iter_mut().enumerate() {
            let hi_b = bytes[idx.saturating_mul(2)];
            let lo_b = bytes[idx.saturating_mul(2).saturating_add(1)];
            let hi = match hi_b {
                b'0'..=b'9' => hi_b - b'0',
                b'a'..=b'f' => hi_b - b'a' + 10,
                _ => {
                    return Err(CoreError::InvalidDigest(
                        "digest must be strictly lowercase hexadecimal".to_string(),
                    ));
                }
            };
            let lo = match lo_b {
                b'0'..=b'9' => lo_b - b'0',
                b'a'..=b'f' => lo_b - b'a' + 10,
                _ => {
                    return Err(CoreError::InvalidDigest(
                        "digest must be strictly lowercase hexadecimal".to_string(),
                    ));
                }
            };
            *slot = (hi << 4) | lo;
        }
        Ok(Self(out))
    }

    /// Return the raw 32 bytes.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Encode as canonical 64-character lowercase hex string.
    pub fn to_hex(&self) -> String {
        encode_hex_lower(&self.0)
    }
}

impl fmt::Debug for Blake3Hex32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Blake3Hex32({})", self.to_hex())
    }
}

impl fmt::Display for Blake3Hex32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Layer 1 identity: `spec_id` = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id}).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpecId(Blake3Hex32);

impl SpecId {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Layer 2 identity: `contract_id` = BLAKE3("noble-contract/v1", ...).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContractId(Blake3Hex32);

impl ContractId {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Layer 3 identity: `abi_id` = BLAKE3("noble-abi/v1", ...).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AbiId(Blake3Hex32);

impl AbiId {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Raw artifact text hash — strictly for **candidate discovery**, NEVER semantic equality!
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TextHash(Blake3Hex32);

impl TextHash {
    pub fn of_bytes(bytes: &[u8]) -> Self {
        Self(Blake3Hex32::of_bytes(bytes))
    }

    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Semantic StoreWorld import identifier (`SwImportId`) distinct from raw text hash.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwImportIdHex(Blake3Hex32);

impl SwImportIdHex {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Proof-context identity distinguishing identical bytes proved under different proof contexts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofContextId(Blake3Hex32);

impl ProofContextId {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Content-addressed BLAKE3 hash of an `ImplBundle` or `ContractEntry` wire blob.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BundleHash(Blake3Hex32);

impl BundleHash {
    pub fn parse_hex(s: &str) -> Result<Self, CoreError> {
        Ok(Self(Blake3Hex32::parse_hex(s)?))
    }

    pub fn of_bytes(bytes: &[u8]) -> Self {
        Self(Blake3Hex32::of_bytes(bytes))
    }

    pub const fn from_digest(d: Blake3Hex32) -> Self {
        Self(d)
    }

    pub const fn as_digest(&self) -> &Blake3Hex32 {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }
}

/// Identifier for an untrusted peer/author in the index (bounded non-empty string).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AuthorId(String);

impl AuthorId {
    pub const MAX_LEN: usize = 128;

    pub fn parse(s: &str) -> Result<Self, CoreError> {
        if s.is_empty() || s.len() > Self::MAX_LEN {
            return Err(CoreError::InvalidAuthor(format!(
                "author id length {} out of bounds (1..={})",
                s.len(),
                Self::MAX_LEN
            )));
        }
        if !s
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b':'))
        {
            return Err(CoreError::InvalidAuthor(
                "author id contains forbidden characters".to_string(),
            ));
        }
        Ok(Self(s.to_string()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

// ---------------------------------------------------------------------------
// Closed enums
// ---------------------------------------------------------------------------

/// Target ISA required by a verified implementation bundle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IsaTarget {
    X86_64Baseline,
    X86_64Avx2,
    X86_64Avx512,
    Aarch64,
    Wasm32,
}

impl IsaTarget {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64_baseline",
            Self::X86_64Avx2 => "x86_64_avx2",
            Self::X86_64Avx512 => "x86_64_avx512",
            Self::Aarch64 => "aarch64",
            Self::Wasm32 => "wasm32",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, CoreError> {
        match raw {
            "x86_64_baseline" => Ok(Self::X86_64Baseline),
            "x86_64_avx2" => Ok(Self::X86_64Avx2),
            "x86_64_avx512" => Ok(Self::X86_64Avx512),
            "aarch64" => Ok(Self::Aarch64),
            "wasm32" => Ok(Self::Wasm32),
            other => Err(CoreError::MalformedJson(format!(
                "unsupported IsaTarget `{other}`"
            ))),
        }
    }

    /// Returns a set containing every ISA variant (for tests/open host policies).
    pub fn all_x86_64() -> BTreeSet<Self> {
        let mut set = BTreeSet::new();
        set.insert(Self::X86_64Baseline);
        set.insert(Self::X86_64Avx2);
        set.insert(Self::X86_64Avx512);
        set
    }
}

/// Exact 4-layer BLAKE3 key schema for local and distributed indexes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DocKey {
    /// `spec/<spec_id>` -> DualSpecDossier blob hash
    Spec { spec_id: SpecId },
    /// `contract/<spec_id>/<contract_id>` -> ContractEntry blob hash
    Contract {
        spec_id: SpecId,
        contract_id: ContractId,
    },
    /// `impl/<abi_id>/<artifact_blake3>` -> ImplBundle blob hash
    Impl {
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
    },
}

impl DocKey {
    /// Format into the canonical `/` key string.
    pub fn to_key_string(&self) -> String {
        match self {
            Self::Spec { spec_id } => format!("spec/{}", spec_id.to_hex()),
            Self::Contract {
                spec_id,
                contract_id,
            } => format!("contract/{}/{}", spec_id.to_hex(), contract_id.to_hex()),
            Self::Impl {
                abi_id,
                artifact_blake3,
            } => format!("impl/{}/{}", abi_id.to_hex(), artifact_blake3.to_hex()),
        }
    }

    /// Prefix for demand-filtered subscription queries on a single `AbiId`.
    pub fn impl_prefix(abi_id: &AbiId) -> String {
        format!("impl/{}/", abi_id.to_hex())
    }

    /// Prefix for contract queries on a single `SpecId`.
    pub fn contract_prefix(spec_id: &SpecId) -> String {
        format!("contract/{}/", spec_id.to_hex())
    }

    /// Strictly parse a key string into a typed `DocKey` (whole-input exhaustion).
    pub fn parse(raw: &str) -> Result<Self, CoreError> {
        let parts: Vec<&str> = raw.split('/').collect();
        match parts.as_slice() {
            ["spec", s] => Ok(Self::Spec {
                spec_id: SpecId::parse_hex(s)?,
            }),
            ["contract", s, c] => Ok(Self::Contract {
                spec_id: SpecId::parse_hex(s)?,
                contract_id: ContractId::parse_hex(c)?,
            }),
            ["impl", a, art] => Ok(Self::Impl {
                abi_id: AbiId::parse_hex(a)?,
                artifact_blake3: Blake3Hex32::parse_hex(art)?,
            }),
            _ => Err(CoreError::InvalidDocKey(format!(
                "unrecognized doc key format: `{raw}`"
            ))),
        }
    }
}

/// Core validation, admission, selection, and wire-parsing errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreError {
    InvalidDigest(String),
    InvalidAuthor(String),
    InvalidDocKey(String),
    BundleTooLarge { actual: usize, max: usize },
    ArtifactTooLarge { actual: usize, max: usize },
    WitnessTooLarge { actual: usize, max: usize },
    DuplicateJsonKey(String),
    MalformedJson(String),
    InvalidArtifactHex(String),
    ArtifactHashMismatch { expected: String, actual: String },
    BundleHashMismatch { expected: String, actual: String },
    AdmissionViolation { code: &'static str, message: String },
    EligibilityRejected(EligibilityRejection),
    LayoutValidationFailed { code: &'static str, message: String },
    Transport(String),
    Verifier(String),
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidDigest(m) => write!(f, "invalid digest: {m}"),
            Self::InvalidAuthor(m) => write!(f, "invalid author: {m}"),
            Self::InvalidDocKey(m) => write!(f, "invalid doc key: {m}"),
            Self::BundleTooLarge { actual, max } => {
                write!(f, "bundle size {actual} exceeds MAX_BUNDLE_BYTES ({max})")
            }
            Self::ArtifactTooLarge { actual, max } => {
                write!(f, "artifact size {actual} exceeds MAX_ARTIFACT_BYTES ({max})")
            }
            Self::WitnessTooLarge { actual, max } => {
                write!(f, "witness size {actual} exceeds MAX_WITNESS_BYTES ({max})")
            }
            Self::DuplicateJsonKey(k) => write!(f, "duplicate JSON key rejected: `{k}`"),
            Self::MalformedJson(m) => write!(f, "malformed JSON: {m}"),
            Self::InvalidArtifactHex(m) => write!(f, "invalid artifact_bytes hex: {m}"),
            Self::ArtifactHashMismatch { expected, actual } => write!(
                f,
                "artifact_blake3 mismatch: header={expected}, actual={actual}"
            ),
            Self::BundleHashMismatch { expected, actual } => write!(
                f,
                "bundle_blake3 mismatch: header={expected}, actual={actual}"
            ),
            Self::AdmissionViolation { code, message } => write!(f, "{code}: {message}"),
            Self::EligibilityRejected(rej) => write!(f, "{rej}"),
            Self::LayoutValidationFailed { code, message } => write!(f, "{code}: {message}"),
            Self::Transport(m) => write!(f, "transport error: {m}"),
            Self::Verifier(m) => write!(f, "verifier error: {m}"),
        }
    }
}

impl core::error::Error for CoreError {}

// ---------------------------------------------------------------------------
// Strict duplicate-key JSON pre-validator (Invariant #13: Whole-Input Parser Exhaustion)
// ---------------------------------------------------------------------------

/// Rejects any JSON document containing duplicate object keys at any nesting level,
/// trailing garbage, or nesting deeper than `MAX_JSON_DEPTH`.
pub fn reject_duplicate_json_keys(input: &[u8]) -> Result<(), CoreError> {
    let text = core::str::from_utf8(input)
        .map_err(|e| CoreError::MalformedJson(format!("invalid UTF-8: {e}")))?;
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    skip_ws(bytes, &mut pos);
    scan_json_value(bytes, &mut pos, 0)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(CoreError::MalformedJson(format!(
            "trailing bytes at offset {pos}"
        )));
    }
    Ok(())
}

fn skip_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && matches!(b[*pos], b' ' | b'\t' | b'\r' | b'\n') {
        *pos = pos.saturating_add(1);
    }
}

fn scan_json_value(b: &[u8], pos: &mut usize, depth: usize) -> Result<(), CoreError> {
    if depth > MAX_JSON_DEPTH {
        return Err(CoreError::MalformedJson(
            "JSON nesting depth exceeds MAX_JSON_DEPTH".to_string(),
        ));
    }
    skip_ws(b, pos);
    if *pos >= b.len() {
        return Err(CoreError::MalformedJson("unexpected EOF".to_string()));
    }
    match b[*pos] {
        b'{' => {
            *pos = pos.saturating_add(1);
            skip_ws(b, pos);
            let mut keys = BTreeSet::new();
            if *pos < b.len() && b[*pos] == b'}' {
                *pos = pos.saturating_add(1);
                return Ok(());
            }
            loop {
                skip_ws(b, pos);
                let key = scan_json_string(b, pos)?;
                if !keys.insert(key.clone()) {
                    return Err(CoreError::DuplicateJsonKey(key));
                }
                skip_ws(b, pos);
                if *pos >= b.len() || b[*pos] != b':' {
                    return Err(CoreError::MalformedJson(
                        "expected `:` after object key".to_string(),
                    ));
                }
                *pos = pos.saturating_add(1);
                scan_json_value(b, pos, depth.saturating_add(1))?;
                skip_ws(b, pos);
                if *pos >= b.len() {
                    return Err(CoreError::MalformedJson(
                        "unterminated JSON object".to_string(),
                    ));
                }
                match b[*pos] {
                    b',' => *pos = pos.saturating_add(1),
                    b'}' => {
                        *pos = pos.saturating_add(1);
                        return Ok(());
                    }
                    _ => {
                        return Err(CoreError::MalformedJson(
                            "expected `,` or `}` in JSON object".to_string(),
                        ))
                    }
                }
            }
        }
        b'[' => {
            *pos = pos.saturating_add(1);
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b']' {
                *pos = pos.saturating_add(1);
                return Ok(());
            }
            loop {
                scan_json_value(b, pos, depth.saturating_add(1))?;
                skip_ws(b, pos);
                if *pos >= b.len() {
                    return Err(CoreError::MalformedJson(
                        "unterminated JSON array".to_string(),
                    ));
                }
                match b[*pos] {
                    b',' => *pos = pos.saturating_add(1),
                    b']' => {
                        *pos = pos.saturating_add(1);
                        return Ok(());
                    }
                    _ => {
                        return Err(CoreError::MalformedJson(
                            "expected `,` or `]` in JSON array".to_string(),
                        ))
                    }
                }
            }
        }
        b'"' => {
            let _ = scan_json_string(b, pos)?;
            Ok(())
        }
        b't' => expect_lit(b, pos, b"true"),
        b'f' => expect_lit(b, pos, b"false"),
        b'n' => expect_lit(b, pos, b"null"),
        b'-' | b'0'..=b'9' => scan_json_number(b, pos),
        _ => Err(CoreError::MalformedJson(format!(
            "unexpected byte 0x{:02x} at offset {}",
            b[*pos], *pos
        ))),
    }
}

fn expect_lit(b: &[u8], pos: &mut usize, lit: &[u8]) -> Result<(), CoreError> {
    let end = pos.saturating_add(lit.len());
    if b.len().saturating_sub(*pos) < lit.len() || &b[*pos..end] != lit {
        return Err(CoreError::MalformedJson("invalid JSON literal".to_string()));
    }
    *pos = end;
    Ok(())
}

fn scan_json_string(b: &[u8], pos: &mut usize) -> Result<String, CoreError> {
    if *pos >= b.len() || b[*pos] != b'"' {
        return Err(CoreError::MalformedJson(
            "expected JSON string".to_string(),
        ));
    }
    let start = *pos;
    *pos = pos.saturating_add(1);
    while *pos < b.len() {
        let ch = b[*pos];
        if ch == b'\\' {
            *pos = pos.saturating_add(1);
            if *pos >= b.len() {
                return Err(CoreError::MalformedJson(
                    "unterminated escape".to_string(),
                ));
            }
            if b[*pos] == b'u' {
                *pos = pos.saturating_add(1);
                if b.len().saturating_sub(*pos) < 4 {
                    return Err(CoreError::MalformedJson("short \\u escape".to_string()));
                }
                *pos = pos.saturating_add(4);
            } else {
                *pos = pos.saturating_add(1);
            }
        } else if ch == b'"' {
            *pos = pos.saturating_add(1);
            let raw = &b[start..*pos];
            let parsed: String = serde_json::from_slice(raw)
                .map_err(|e| CoreError::MalformedJson(format!("invalid JSON string: {e}")))?;
            return Ok(parsed);
        } else if ch < 0x20 {
            return Err(CoreError::MalformedJson(
                "unescaped control character in JSON string".to_string(),
            ));
        } else {
            *pos = pos.saturating_add(1);
        }
    }
    Err(CoreError::MalformedJson(
        "unterminated JSON string".to_string(),
    ))
}

fn scan_json_number(b: &[u8], pos: &mut usize) -> Result<(), CoreError> {
    let start = *pos;
    if b[*pos] == b'-' {
        *pos = pos.saturating_add(1);
    }
    while *pos < b.len()
        && matches!(
            b[*pos],
            b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-'
        )
    {
        *pos = pos.saturating_add(1);
    }
    if *pos == start {
        return Err(CoreError::MalformedJson("empty JSON number".to_string()));
    }
    let _: serde_json::Number = serde_json::from_slice(&b[start..*pos])
        .map_err(|e| CoreError::MalformedJson(format!("invalid JSON number: {e}")))?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Live `contract/` Directory Entry & Text-Hash Discovery + Exact Semantic Match
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ContractEntryWire {
    schema: String,
    entry_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    sw_import_id: String,
    proof_context_id: String,
    isa_required: IsaTarget,
    max_stack_bytes: u64,
    required_leakage_policy: Option<String>,
}

const CONTRACT_ENTRY_SCHEMA: &str = "noble-contract-entry/v1";

/// Parameters for constructing a live `contract/` store entry.
#[derive(Debug, Clone)]
pub struct ContractEntryParams {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub sw_import_id: SwImportIdHex,
    pub proof_context_id: ProofContextId,
    pub isa_required: IsaTarget,
    pub max_stack_bytes: u64,
    pub required_leakage_policy: Option<LeakagePolicyKind>,
}

struct ContractDigestInput<'a> {
    spec_id: &'a SpecId,
    contract_id: &'a ContractId,
    abi_id: &'a AbiId,
    sw_import_id: &'a SwImportIdHex,
    proof_context_id: &'a ProofContextId,
    isa_required: IsaTarget,
    max_stack_bytes: u64,
    required_leakage_policy: Option<LeakagePolicyKind>,
}

/// Content-addressed live `contract/` entry carrying exact semantic identity separate from
/// raw executable text hashes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractEntry {
    entry_blake3: Blake3Hex32,
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    sw_import_id: SwImportIdHex,
    proof_context_id: ProofContextId,
    isa_required: IsaTarget,
    max_stack_bytes: u64,
    required_leakage_policy: Option<LeakagePolicyKind>,
}

impl ContractEntry {
    pub fn build(params: ContractEntryParams) -> Result<Self, CoreError> {
        let ContractEntryParams {
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        } = params;
        if max_stack_bytes == 0 || max_stack_bytes == u64::MAX {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "ContractEntry max_stack_bytes must be finite and non-zero, got {max_stack_bytes}"
                ),
            });
        }
        let entry_blake3 = Self::compute_digest(&ContractDigestInput {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            sw_import_id: &sw_import_id,
            proof_context_id: &proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        });
        Ok(Self {
            entry_blake3,
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        })
    }

    fn compute_digest(input: &ContractDigestInput<'_>) -> Blake3Hex32 {
        let ContractDigestInput {
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        } = *input;
        let mut h = blake3::Hasher::new();
        h.update(CONTRACT_ENTRY_DOMAIN_SEP);
        h.update(spec_id.as_digest().as_bytes());
        h.update(contract_id.as_digest().as_bytes());
        h.update(abi_id.as_digest().as_bytes());
        h.update(sw_import_id.as_digest().as_bytes());
        h.update(proof_context_id.as_digest().as_bytes());
        let isa_s = isa_required.as_str();
        h.update(&(isa_s.len() as u64).to_le_bytes());
        h.update(isa_s.as_bytes());
        h.update(&max_stack_bytes.to_le_bytes());
        match required_leakage_policy {
            None => {
                h.update(&[0u8]);
            }
            Some(lp) => {
                h.update(&[1u8]);
                let s = lp.as_str();
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
        }
        Blake3Hex32::from_bytes(*h.finalize().as_bytes())
    }

    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, CoreError> {
        let Self {
            entry_blake3,
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        } = self;
        let wire = ContractEntryWire {
            schema: CONTRACT_ENTRY_SCHEMA.to_string(),
            entry_blake3: entry_blake3.to_hex(),
            spec_id: spec_id.to_hex(),
            contract_id: contract_id.to_hex(),
            abi_id: abi_id.to_hex(),
            sw_import_id: sw_import_id.to_hex(),
            proof_context_id: proof_context_id.to_hex(),
            isa_required: *isa_required,
            max_stack_bytes: *max_stack_bytes,
            required_leakage_policy: required_leakage_policy.map(|lp| lp.as_str().to_string()),
        };
        let bytes = serde_json::to_vec_pretty(&wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize ContractEntry: {e}")))?;
        if bytes.len() > MAX_CONTRACT_ENTRY_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: bytes.len(),
                max: MAX_CONTRACT_ENTRY_BYTES,
            });
        }
        Ok(bytes)
    }

    pub fn from_wire_bytes(raw: &[u8]) -> Result<Self, CoreError> {
        if raw.len() > MAX_CONTRACT_ENTRY_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: raw.len(),
                max: MAX_CONTRACT_ENTRY_BYTES,
            });
        }
        reject_duplicate_json_keys(raw)?;
        let wire: ContractEntryWire = serde_json::from_slice(raw)
            .map_err(|e| CoreError::MalformedJson(format!("ContractEntry parse: {e}")))?;
        let ContractEntryWire {
            schema,
            entry_blake3,
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required,
            max_stack_bytes,
            required_leakage_policy,
        } = wire;
        if schema != CONTRACT_ENTRY_SCHEMA {
            return Err(CoreError::MalformedJson(format!(
                "unexpected ContractEntry schema `{schema}`"
            )));
        }
        let parsed_leakage = match required_leakage_policy.as_deref() {
            None => None,
            Some("ct_control_and_address") => Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
            Some("ct_full_microarch_fence") => {
                Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence)
            }
            Some(other) => {
                return Err(CoreError::MalformedJson(format!(
                    "unknown leakage policy `{other}`"
                )));
            }
        };
        let entry = Self::build(ContractEntryParams {
            spec_id: SpecId::parse_hex(&spec_id)?,
            contract_id: ContractId::parse_hex(&contract_id)?,
            abi_id: AbiId::parse_hex(&abi_id)?,
            sw_import_id: SwImportIdHex::parse_hex(&sw_import_id)?,
            proof_context_id: ProofContextId::parse_hex(&proof_context_id)?,
            isa_required,
            max_stack_bytes,
            required_leakage_policy: parsed_leakage,
        })?;
        let declared_b3 = Blake3Hex32::parse_hex(&entry_blake3)?;
        if entry.entry_blake3 != declared_b3 {
            return Err(CoreError::BundleHashMismatch {
                expected: declared_b3.to_hex(),
                actual: entry.entry_blake3.to_hex(),
            });
        }
        Ok(entry)
    }

    pub fn doc_key(&self) -> DocKey {
        DocKey::Contract {
            spec_id: self.spec_id.clone(),
            contract_id: self.contract_id.clone(),
        }
    }

    pub const fn entry_blake3(&self) -> &Blake3Hex32 {
        &self.entry_blake3
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub const fn sw_import_id(&self) -> &SwImportIdHex {
        &self.sw_import_id
    }

    pub const fn proof_context_id(&self) -> &ProofContextId {
        &self.proof_context_id
    }

    pub const fn isa_required(&self) -> IsaTarget {
        self.isa_required
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn required_leakage_policy(&self) -> Option<LeakagePolicyKind> {
        self.required_leakage_policy
    }
}

/// Candidate record returned by raw text-hash **discovery** (strictly untrusted until
/// matched semantically AND verified by the checker!).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImplCandidateRef {
    pub text_hash: TextHash,
    pub sw_import_id: SwImportIdHex,
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub proof_context_id: ProofContextId,
    pub bundle_hash: BundleHash,
}

/// Exact semantic filter applied AFTER text-hash candidate discovery so identical bytes
/// carrying multiple contracts or proof contexts coexist cleanly without colliding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemanticMatchQuery {
    pub sw_import_id: SwImportIdHex,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub proof_context_id: ProofContextId,
}

impl SemanticMatchQuery {
    pub fn matches(&self, candidate: &ImplCandidateRef) -> bool {
        let Self {
            sw_import_id,
            contract_id,
            abi_id,
            proof_context_id,
        } = self;
        let ImplCandidateRef {
            text_hash: _,
            sw_import_id: c_sw,
            spec_id: _,
            contract_id: c_contract,
            abi_id: c_abi,
            proof_context_id: c_ctx,
            bundle_hash: _,
        } = candidate;
        sw_import_id == c_sw
            && contract_id == c_contract
            && abi_id == c_abi
            && proof_context_id == c_ctx
    }
}

// ---------------------------------------------------------------------------
// Untrusted wire format: ImplBundle
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ImplBundleWire {
    bundle_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    isa_required: IsaTarget,
    claimed_step_bound: u64,
    claimed_stack_bytes: u64,
    artifact_bytes_hex: String,
    witness_payload: String,
}

struct BundleDigestInput<'a> {
    spec_id: &'a SpecId,
    contract_id: &'a ContractId,
    abi_id: &'a AbiId,
    artifact_blake3: &'a Blake3Hex32,
    isa_required: IsaTarget,
    claimed_step_bound: u64,
    claimed_stack_bytes: u64,
    artifact_bytes: &'a [u8],
    witness_payload: &'a str,
}

/// Self-consistent (BLAKE3-checked) but **UNVERIFIED** candidate `ImplBundle`.
///
/// Holding an `ImplBundle` proves ONLY that the downloaded bytes match their
/// claimed BLAKE3 hashes and size caps — it NEVER proves Lean/PCC soundness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBundle {
    bundle_blake3: BundleHash,
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    artifact_blake3: Blake3Hex32,
    isa_required: IsaTarget,
    claimed_step_bound: u64,
    claimed_stack_bytes: u64,
    artifact_bytes: Vec<u8>,
    witness_payload: String,
}

/// Explicit construction parameters for building an `ImplBundle`.
#[derive(Debug, Clone)]
pub struct ImplBundleParams {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub isa_required: IsaTarget,
    pub claimed_step_bound: u64,
    pub claimed_stack_bytes: u64,
    pub artifact_bytes: Vec<u8>,
    pub witness_payload: String,
}

impl ImplBundle {
    /// Construct a new self-consistent `ImplBundle`, computing `artifact_blake3`
    /// and `bundle_blake3` canonically.
    pub fn build(params: ImplBundleParams) -> Result<Self, CoreError> {
        let ImplBundleParams {
            spec_id,
            contract_id,
            abi_id,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        } = params;
        if artifact_bytes.len() > MAX_ARTIFACT_BYTES {
            return Err(CoreError::ArtifactTooLarge {
                actual: artifact_bytes.len(),
                max: MAX_ARTIFACT_BYTES,
            });
        }
        if witness_payload.len() > MAX_WITNESS_BYTES {
            return Err(CoreError::WitnessTooLarge {
                actual: witness_payload.len(),
                max: MAX_WITNESS_BYTES,
            });
        }
        let artifact_blake3 = Blake3Hex32::of_bytes(&artifact_bytes);
        let bundle_blake3 = Self::compute_bundle_digest(BundleDigestInput {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            artifact_blake3: &artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes: &artifact_bytes,
            witness_payload: &witness_payload,
        });
        let bundle = Self {
            bundle_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        };
        let wire_len = bundle.to_wire_bytes()?.len();
        if wire_len > MAX_BUNDLE_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: wire_len,
                max: MAX_BUNDLE_BYTES,
            });
        }
        Ok(bundle)
    }

    /// Canonical BLAKE3 digest over every content field of `ImplBundle`.
    fn compute_bundle_digest(input: BundleDigestInput<'_>) -> BundleHash {
        let BundleDigestInput {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        } = input;
        let mut hasher = blake3::Hasher::new();
        hasher.update(BUNDLE_DOMAIN_SEP);
        hasher.update(spec_id.as_digest().as_bytes());
        hasher.update(contract_id.as_digest().as_bytes());
        hasher.update(abi_id.as_digest().as_bytes());
        hasher.update(artifact_blake3.as_bytes());
        let isa_bytes = isa_required.as_str().as_bytes();
        hasher.update(&(isa_bytes.len() as u64).to_le_bytes());
        hasher.update(isa_bytes);
        hasher.update(&claimed_step_bound.to_le_bytes());
        hasher.update(&claimed_stack_bytes.to_le_bytes());
        hasher.update(&(artifact_bytes.len() as u64).to_le_bytes());
        hasher.update(artifact_bytes);
        hasher.update(&(witness_payload.len() as u64).to_le_bytes());
        hasher.update(witness_payload.as_bytes());
        BundleHash::from_digest(Blake3Hex32::from_bytes(*hasher.finalize().as_bytes()))
    }

    /// Serialize to canonical JSON wire bytes (explicit field destructuring, zero `..`).
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, CoreError> {
        let Self {
            bundle_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        } = self;
        let wire = ImplBundleWire {
            bundle_blake3: bundle_blake3.to_hex(),
            spec_id: spec_id.to_hex(),
            contract_id: contract_id.to_hex(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: artifact_blake3.to_hex(),
            isa_required: *isa_required,
            claimed_step_bound: *claimed_step_bound,
            claimed_stack_bytes: *claimed_stack_bytes,
            artifact_bytes_hex: encode_hex_lower(artifact_bytes),
            witness_payload: witness_payload.clone(),
        };
        let bytes = serde_json::to_vec(&wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize failed: {e}")))?;
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        Ok(bytes)
    }

    /// Strictly parse and self-verify an `ImplBundle` from untrusted wire bytes.
    pub fn from_wire_bytes(raw: &[u8]) -> Result<Self, CoreError> {
        if raw.len() > MAX_BUNDLE_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: raw.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        reject_duplicate_json_keys(raw)?;
        let wire: ImplBundleWire = serde_json::from_slice(raw)
            .map_err(|e| CoreError::MalformedJson(format!("ImplBundle parse failed: {e}")))?;

        let ImplBundleWire {
            bundle_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes_hex,
            witness_payload,
        } = wire;

        if witness_payload.len() > MAX_WITNESS_BYTES {
            return Err(CoreError::WitnessTooLarge {
                actual: witness_payload.len(),
                max: MAX_WITNESS_BYTES,
            });
        }
        if artifact_bytes_hex.len() > MAX_ARTIFACT_BYTES.saturating_mul(2) {
            return Err(CoreError::ArtifactTooLarge {
                actual: artifact_bytes_hex.len() / 2,
                max: MAX_ARTIFACT_BYTES,
            });
        }
        let artifact_bytes = decode_hex_bytes(&artifact_bytes_hex)?;
        if artifact_bytes.len() > MAX_ARTIFACT_BYTES {
            return Err(CoreError::ArtifactTooLarge {
                actual: artifact_bytes.len(),
                max: MAX_ARTIFACT_BYTES,
            });
        }

        let parsed_bundle_hash = BundleHash::parse_hex(&bundle_blake3)?;
        let parsed_spec_id = SpecId::parse_hex(&spec_id)?;
        let parsed_contract_id = ContractId::parse_hex(&contract_id)?;
        let parsed_abi_id = AbiId::parse_hex(&abi_id)?;
        let parsed_artifact_hash = Blake3Hex32::parse_hex(&artifact_blake3)?;

        let actual_artifact_hash = Blake3Hex32::of_bytes(&artifact_bytes);
        if actual_artifact_hash != parsed_artifact_hash {
            return Err(CoreError::ArtifactHashMismatch {
                expected: parsed_artifact_hash.to_hex(),
                actual: actual_artifact_hash.to_hex(),
            });
        }

        let actual_bundle_hash = Self::compute_bundle_digest(BundleDigestInput {
            spec_id: &parsed_spec_id,
            contract_id: &parsed_contract_id,
            abi_id: &parsed_abi_id,
            artifact_blake3: &parsed_artifact_hash,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes: &artifact_bytes,
            witness_payload: &witness_payload,
        });
        if actual_bundle_hash != parsed_bundle_hash {
            return Err(CoreError::BundleHashMismatch {
                expected: parsed_bundle_hash.to_hex(),
                actual: actual_bundle_hash.to_hex(),
            });
        }

        Ok(Self {
            bundle_blake3: parsed_bundle_hash,
            spec_id: parsed_spec_id,
            contract_id: parsed_contract_id,
            abi_id: parsed_abi_id,
            artifact_blake3: parsed_artifact_hash,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        })
    }

    pub fn doc_key(&self) -> DocKey {
        DocKey::Impl {
            abi_id: self.abi_id.clone(),
            artifact_blake3: self.artifact_blake3.clone(),
        }
    }

    pub fn text_hash(&self) -> TextHash {
        TextHash::from_digest(self.artifact_blake3.clone())
    }

    pub const fn bundle_blake3(&self) -> &BundleHash {
        &self.bundle_blake3
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        &self.artifact_blake3
    }

    pub const fn isa_required(&self) -> IsaTarget {
        self.isa_required
    }

    pub const fn claimed_step_bound(&self) -> u64 {
        self.claimed_step_bound
    }

    pub const fn claimed_stack_bytes(&self) -> u64 {
        self.claimed_stack_bytes
    }

    pub fn artifact_bytes(&self) -> &[u8] {
        &self.artifact_bytes
    }

    pub fn witness_payload(&self) -> &str {
        &self.witness_payload
    }
}

// ---------------------------------------------------------------------------
// 6 Hostile-Store Consumer-Owned Callee Bindings + Transitive Dependencies
// ---------------------------------------------------------------------------

/// Concrete non-zero peak-stack function witness (ZERO `Deserialize`).
/// Rejects fake zero peak-stack functions (`peak_stack_bytes == 0` or `u64::MAX` or empty name).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeakStackBinding {
    fn_name: String,
    peak_stack_bytes: u64,
}

impl PeakStackBinding {
    pub fn new(fn_name: impl Into<String>, peak_stack_bytes: u64) -> Result<Self, CoreError> {
        let fn_name = fn_name.into();
        let trimmed = fn_name.trim();
        if trimmed.is_empty() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: "peak_stack_fn name must be non-empty".to_string(),
            });
        }
        let lower = trimmed.to_ascii_lowercase();
        if matches!(
            lower.as_str(),
            "0" | "zero" | "const_zero" | "const0" | "const 0" | "fake_zero" | "fun _ => 0"
        ) {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "fake zero peak_stack_fn stub `{fn_name}` is forbidden"
                ),
            });
        }
        if peak_stack_bytes == 0 || peak_stack_bytes == u64::MAX {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "fake or sentinel peak_stack_fn `{fn_name}` with peak_stack_bytes={peak_stack_bytes} is forbidden"
                ),
            });
        }
        Ok(Self {
            fn_name,
            peak_stack_bytes,
        })
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn peak_stack_bytes(&self) -> u64 {
        self.peak_stack_bytes
    }
}

/// Transitive dependency record bound into a `CalleeBindingRecord` (ZERO `Deserialize`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitiveDepBinding {
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub isa_required: IsaTarget,
    pub execution_model: ExecutionModel,
    pub exec_fn: String,
    pub peak_stack_bytes: u64,
    pub contract_compatible: bool,
}

impl TransitiveDepBinding {
    pub fn validate(&self) -> Result<(), CoreError> {
        let Self {
            contract_id: _,
            abi_id: _,
            isa_required: _,
            execution_model,
            exec_fn,
            peak_stack_bytes,
            contract_compatible,
        } = self;
        if !*contract_compatible {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                message: "transitive callee dependency contract is incompatible with caller"
                    .to_string(),
            });
        }
        if execution_model.is_model_only() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                message: "transitive callee dependency uses model-only NobleRegionMachine"
                    .to_string(),
            });
        }
        if *peak_stack_bytes == 0 || *peak_stack_bytes == u64::MAX {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "transitive callee dependency has invalid peak_stack_bytes={peak_stack_bytes}"
                ),
            });
        }
        if !is_valid_exec_fn_for_model(execution_model, exec_fn) {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                message: format!(
                    "transitive callee dependency exec_fn `{exec_fn}` disagrees with model `{}`",
                    execution_model.label()
                ),
            });
        }
        Ok(())
    }
}

/// Returns `true` iff `exec_fn` is a valid canonical execution function name for `model`.
pub fn is_valid_exec_fn_for_model(model: &ExecutionModel, exec_fn: &str) -> bool {
    match model.effective_admitted_model() {
        None => false,
        Some(AdmittedTargetModel::X86_64StoreWorld) => {
            matches!(
                exec_fn,
                "ExecStoreWorldLinked"
                    | "X86_64StoreWorldSem.ExecStoreWorldLinked"
                    | "execSWLinkedCalleeInclusiveFn"
            )
        }
        Some(AdmittedTargetModel::X86_64RegAllocLinked) => {
            matches!(
                exec_fn,
                "ExecRALinked"
                    | "X86_64RegAllocLinkedSem.ExecRALinked"
                    | "ExecRALinkedStrictFlags"
                    | "X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags"
            )
        }
        Some(AdmittedTargetModel::X86_64NativeAdmitted) => {
            matches!(
                exec_fn,
                "ExecX86Native"
                    | "NobleNativeRefine.validate_run_bound"
                    | "ExecRALinkedStrictFlags"
            )
        }
    }
}

/// Canonical default execution function name for an admitted target model.
pub const fn canonical_exec_fn_for_model(model: AdmittedTargetModel) -> &'static str {
    match model {
        AdmittedTargetModel::X86_64StoreWorld => "ExecStoreWorldLinked",
        AdmittedTargetModel::X86_64RegAllocLinked => "ExecRALinked",
        AdmittedTargetModel::X86_64NativeAdmitted => "ExecX86Native",
    }
}

/// Parameters for constructing a validated 6-binding `CalleeBindingRecord`.
#[derive(Debug, Clone)]
pub struct CalleeBindingParams {
    pub entry_precondition: String,
    pub target_offset: u64,
    pub callee_bytes_blake3: Blake3Hex32,
    pub contract_id: ContractId,
    pub exec_fn: String,
    pub peak_stack_fn: PeakStackBinding,
    pub transitive_deps: Vec<TransitiveDepBinding>,
}

/// Preserves ALL 6 hostile-store consumer-owned callee bindings (`entry_precondition`,
/// `target_offset`, `callee_bytes_blake3`, `contract_id`, `exec_fn`, `peak_stack_fn`) plus
/// transitive dependency compatibility checks. Private fields, ZERO `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalleeBindingRecord {
    entry_precondition: String,
    target_offset: u64,
    callee_bytes_blake3: Blake3Hex32,
    contract_id: ContractId,
    exec_fn: String,
    peak_stack_fn: PeakStackBinding,
    transitive_deps: Vec<TransitiveDepBinding>,
}

impl CalleeBindingRecord {
    pub fn new(params: CalleeBindingParams) -> Result<Self, CoreError> {
        let CalleeBindingParams {
            entry_precondition,
            target_offset,
            callee_bytes_blake3,
            contract_id,
            exec_fn,
            peak_stack_fn,
            transitive_deps,
        } = params;
        if entry_precondition.trim().is_empty() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_LINKED_LAYOUT_INVALID,
                message: "CalleeBindingRecord requires non-empty entry_precondition".to_string(),
            });
        }
        if exec_fn.trim().is_empty() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_EXEC_FN_MISMATCH,
                message: "CalleeBindingRecord requires non-empty exec_fn".to_string(),
            });
        }
        if transitive_deps.len() > MAX_TRANSITIVE_DEPS {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                message: format!(
                    "transitive_deps length {} exceeds MAX_TRANSITIVE_DEPS ({MAX_TRANSITIVE_DEPS})",
                    transitive_deps.len()
                ),
            });
        }
        for dep in &transitive_deps {
            dep.validate()?;
        }
        Ok(Self {
            entry_precondition,
            target_offset,
            callee_bytes_blake3,
            contract_id,
            exec_fn,
            peak_stack_fn,
            transitive_deps,
        })
    }

    pub fn entry_precondition(&self) -> &str {
        &self.entry_precondition
    }

    pub const fn target_offset(&self) -> u64 {
        self.target_offset
    }

    pub const fn callee_bytes_blake3(&self) -> &Blake3Hex32 {
        &self.callee_bytes_blake3
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub fn exec_fn(&self) -> &str {
        &self.exec_fn
    }

    pub const fn peak_stack_fn(&self) -> &PeakStackBinding {
        &self.peak_stack_fn
    }

    pub fn transitive_deps(&self) -> &[TransitiveDepBinding] {
        &self.transitive_deps
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            entry_precondition,
            target_offset,
            callee_bytes_blake3,
            contract_id,
            exec_fn,
            peak_stack_fn,
            transitive_deps,
        } = self;
        h.update(&(entry_precondition.len() as u64).to_le_bytes());
        h.update(entry_precondition.as_bytes());
        h.update(&target_offset.to_le_bytes());
        h.update(callee_bytes_blake3.as_bytes());
        h.update(contract_id.as_digest().as_bytes());
        h.update(&(exec_fn.len() as u64).to_le_bytes());
        h.update(exec_fn.as_bytes());
        h.update(&(peak_stack_fn.fn_name().len() as u64).to_le_bytes());
        h.update(peak_stack_fn.fn_name().as_bytes());
        h.update(&peak_stack_fn.peak_stack_bytes().to_le_bytes());
        h.update(&(transitive_deps.len() as u64).to_le_bytes());
        for dep in transitive_deps {
            let TransitiveDepBinding {
                contract_id: dep_cid,
                abi_id: dep_abi,
                isa_required: dep_isa,
                execution_model: dep_model,
                exec_fn: dep_exec,
                peak_stack_bytes: dep_stack,
                contract_compatible: dep_ok,
            } = dep;
            h.update(dep_cid.as_digest().as_bytes());
            h.update(dep_abi.as_digest().as_bytes());
            h.update(dep_isa.as_str().as_bytes());
            h.update(&dep_model.digest_blake3());
            h.update(&(dep_exec.len() as u64).to_le_bytes());
            h.update(dep_exec.as_bytes());
            h.update(&dep_stack.to_le_bytes());
            h.update(&[u8::from(*dep_ok)]);
        }
    }
}

// ---------------------------------------------------------------------------
// Authenticated admission witnesses (AdmissionCapability-ONLY, ZERO Deserialize)
// ---------------------------------------------------------------------------

/// Checker-certified store metadata paired with a Step 3 `AdmissionCapability`.
/// Every field MUST originate from the consumer checker's certified record, NEVER blindly
/// copied from an untrusted `ImplBundle`.
#[derive(Debug, Clone)]
pub struct CertifiedCheckerMetadata {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub bundle_blake3: BundleHash,
    pub required_isa: IsaTarget,
    pub proven_stack_bound: ProvenBound,
    pub callee_binding: CalleeBindingRecord,
    pub checker_summary: String,
}

/// Evaluate the minimum-point scalar value of a `ProvenBound` at the lower corner of its domain.
pub fn eval_bound_at_domain_min(bound: &ProvenBound) -> Result<u64, CoreError> {
    let mut env = BTreeMap::new();
    for (param, range) in &bound.input_domain().params {
        env.insert(param.clone(), range.min);
    }
    bound
        .eval_u64(&env)
        .map_err(|e| CoreError::AdmissionViolation {
            code: E_STORE_CLAIM_BELOW_PROVEN,
            message: format!("failed evaluating ProvenBound at domain min: {e}"),
        })
}

/// Proof-carrying receipt minted SOLELY from a Step 3 `AdmissionCapability` after
/// consumer policy authorization succeeds. Private fields, NEVER derives `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionReceipt {
    slot_binding: Box<AdmissionSlotBinding>,
    profile: ReleaseProfile,
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    artifact_blake3: Blake3Hex32,
    bundle_blake3: BundleHash,
    execution_model: ExecutionModel,
    checker_digest: Blake3Hex32,
    required_isa: IsaTarget,
    established_properties: Box<EstablishedProperties>,
    proven_step_bound: Box<ProvenBound>,
    proven_stack_bound: Box<ProvenBound>,
    proven_step_bound_at_min: u64,
    proven_stack_bytes: u64,
    callee_binding: Box<CalleeBindingRecord>,
    checker_summary: String,
}

impl AdmissionReceipt {
    /// Construct an `AdmissionReceipt` SOLELY from a sealed Step 3 [`AdmissionCapability`]
    /// and checker-certified metadata (ZERO `..` wildcards).
    pub fn from_capability(
        cap: &AdmissionCapability,
        meta: CertifiedCheckerMetadata,
    ) -> Result<Self, CoreError> {
        let CertifiedCheckerMetadata {
            spec_id,
            contract_id,
            abi_id,
            bundle_blake3,
            required_isa,
            proven_stack_bound,
            callee_binding,
            checker_summary,
        } = meta;

        if checker_summary.trim().is_empty() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_LINKED_LAYOUT_INVALID,
                message: "AdmissionReceipt requires non-empty checker_summary".to_string(),
            });
        }

        if cap.execution_model().is_model_only() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_MODEL_ONLY_FORBIDDEN,
                message: "model-only NobleRegionMachine cannot mint an AdmissionReceipt"
                    .to_string(),
            });
        }

        let slot_binding =
            AdmissionSlotBinding::from_capability(cap).map_err(|e| CoreError::AdmissionViolation {
                code: e.code,
                message: e.message,
            })?;

        if let Some(cap_spec) = cap.identities().spec_id {
            if spec_id.as_digest().as_bytes() != &cap_spec {
                return Err(CoreError::AdmissionViolation {
                    code: E_STORE_CONTRACT_OR_ABI_MISMATCH,
                    message: "certified spec_id disagrees with AdmissionCapability identities.spec_id"
                        .to_string(),
                });
            }
        }

        if callee_binding.contract_id() != &contract_id {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_CONTRACT_OR_ABI_MISMATCH,
                message: "callee_binding.contract_id disagrees with certified contract_id"
                    .to_string(),
            });
        }

        if !is_valid_exec_fn_for_model(cap.execution_model(), callee_binding.exec_fn()) {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_EXEC_FN_MISMATCH,
                message: format!(
                    "exec_fn `{}` is invalid for certified execution model `{}`",
                    callee_binding.exec_fn(),
                    cap.execution_model().label()
                ),
            });
        }

        if proven_stack_bound.unit() != ResourceUnit::StackBytes {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "proven_stack_bound must use stack_bytes, got `{}`",
                    proven_stack_bound.unit().as_str()
                ),
            });
        }
        if proven_stack_bound.execution_model().is_model_only() {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_MODEL_ONLY_FORBIDDEN,
                message: "proven_stack_bound cannot come from model-only NobleRegionMachine"
                    .to_string(),
            });
        }

        let proven_stack_bytes = eval_bound_at_domain_min(&proven_stack_bound)?;
        if proven_stack_bytes == 0 || proven_stack_bytes == u64::MAX {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "proven_stack_bound evaluated to invalid peak stack {proven_stack_bytes}"
                ),
            });
        }
        if callee_binding.peak_stack_fn().peak_stack_bytes() != proven_stack_bytes {
            return Err(CoreError::AdmissionViolation {
                code: E_STORE_ZERO_PEAK_STACK_FN,
                message: format!(
                    "callee_binding peak_stack_bytes ({}) disagrees with proven_stack_bound ({proven_stack_bytes})",
                    callee_binding.peak_stack_fn().peak_stack_bytes()
                ),
            });
        }

        let proven_step_bound = cap.proven_bound().clone();
        let proven_step_bound_at_min = eval_bound_at_domain_min(&proven_step_bound)?;

        let artifact_blake3 = Blake3Hex32::from_bytes(cap.identities().artifact_blake3);
        let checker_digest = Blake3Hex32::from_bytes(cap.identities().checker_digest);

        Ok(Self {
            slot_binding: Box::new(slot_binding),
            profile: cap.profile(),
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_blake3,
            execution_model: cap.execution_model().clone(),
            checker_digest,
            required_isa,
            established_properties: Box::new(cap.properties().clone()),
            proven_step_bound: Box::new(proven_step_bound),
            proven_stack_bound: Box::new(proven_stack_bound),
            proven_step_bound_at_min,
            proven_stack_bytes,
            callee_binding: Box::new(callee_binding),
            checker_summary,
        })
    }

    pub fn slot_binding(&self) -> &AdmissionSlotBinding {
        &self.slot_binding
    }

    pub const fn profile(&self) -> ReleaseProfile {
        self.profile
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        &self.artifact_blake3
    }

    pub const fn bundle_blake3(&self) -> &BundleHash {
        &self.bundle_blake3
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn checker_digest(&self) -> &Blake3Hex32 {
        &self.checker_digest
    }

    pub const fn required_isa(&self) -> IsaTarget {
        self.required_isa
    }

    pub fn established_properties(&self) -> &EstablishedProperties {
        &self.established_properties
    }

    pub fn proven_step_bound(&self) -> &ProvenBound {
        &self.proven_step_bound
    }

    pub fn proven_stack_bound(&self) -> &ProvenBound {
        &self.proven_stack_bound
    }

    pub const fn proven_step_bound_at_min(&self) -> u64 {
        self.proven_step_bound_at_min
    }

    pub const fn proven_stack_bytes(&self) -> u64 {
        self.proven_stack_bytes
    }

    pub fn callee_binding(&self) -> &CalleeBindingRecord {
        &self.callee_binding
    }

    pub fn checker_summary(&self) -> &str {
        &self.checker_summary
    }

    pub fn capability_blake3(&self) -> [u8; 32] {
        self.slot_binding.capability_blake3()
    }
}

/// Closed verdict returned by `AdmissionVerifierPort`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmissionVerdict {
    /// Authorized through `ConsumerAdmissionPolicy::authorize` -> `AdmissionCapability` ->
    /// `AdmissionReceipt`. Eligible for 3-step slot selection.
    Verified(Box<AdmissionReceipt>),
    /// Valid research/bound-free/model-only evidence ONLY — explicitly REFUSED from slot
    /// admission (e.g. `E_ADMISSION_BOUND_REQUIRED`, `E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`).
    ResearchOnly {
        code: String,
        reason: String,
        evidence: Box<ResearchEvidence>,
    },
    /// Hard fail-closed rejection (tampered hash, label mismatch, unreplayed status, etc.).
    Rejected { code: String, reason: String },
}

// ---------------------------------------------------------------------------
// 3-Step Selection: Eligibility -> Preference -> Binding
// ---------------------------------------------------------------------------

/// Explicitly labelled heuristic benchmark used ONLY as an optional tie-breaker when two
/// eligible candidates have incomparable or crossing `ProvenBound`s. Grants ZERO proof!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeuristicBenchmark {
    label: String,
    median_ns: u64,
    grants_zero_proof: bool,
}

impl HeuristicBenchmark {
    pub fn new(label: impl Into<String>, median_ns: u64) -> Result<Self, CoreError> {
        let label = label.into();
        if label.trim().is_empty() {
            return Err(CoreError::MalformedJson(
                "HeuristicBenchmark requires non-empty label".to_string(),
            ));
        }
        Ok(Self {
            label,
            median_ns,
            grants_zero_proof: true,
        })
    }

    pub fn label(&self) -> &str {
        &self.label
    }

    pub const fn median_ns(&self) -> u64 {
        self.median_ns
    }

    /// Always `true`: heuristic benchmarks NEVER grant any formal proof or override eligibility.
    pub const fn grants_zero_proof(&self) -> bool {
        self.grants_zero_proof
    }
}

/// Explicit basis explaining why Step 2 selected a candidate over the incumbent slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectionBasis {
    InitialInstall,
    ProvenStepBoundStrictlyTighter,
    ProvenStackBoundStrictlyTighter,
    /// Explicitly labelled heuristic tie-break over equal or incomparable/crossing bounds.
    HeuristicTieBreak {
        candidate_label: String,
        candidate_median_ns: u64,
        current_median_ns: u64,
        grants_zero_proof: bool,
    },
}

/// Closed reason a candidate failed Step 1 (Eligibility).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EligibilityRejection {
    pub code: &'static str,
    pub message: String,
}

impl EligibilityRejection {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for EligibilityRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Step 1 & Step 2 caller policy governing candidate eligibility and preference ordering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotSelectionPolicy {
    pub required_contract_id: Option<ContractId>,
    pub required_abi_id: Option<AbiId>,
    pub required_domain: Option<InputDomain>,
    pub comparison_points: Vec<BTreeMap<String, u64>>,
    pub max_stack_bytes: u64,
    pub max_step_budget: Option<u64>,
    pub supported_isas: BTreeSet<IsaTarget>,
    pub required_leakage_policy: Option<LeakagePolicyKind>,
    pub required_exec_fn: Option<String>,
    pub allow_heuristic_tiebreak: bool,
}

impl SlotSelectionPolicy {
    /// Construct a default x86-64 selection policy with an explicit finite stack capacity.
    pub fn with_stack_limit(max_stack_bytes: u64) -> Self {
        Self {
            required_contract_id: None,
            required_abi_id: None,
            required_domain: None,
            comparison_points: vec![BTreeMap::new()],
            max_stack_bytes,
            max_step_budget: None,
            supported_isas: IsaTarget::all_x86_64(),
            required_leakage_policy: None,
            required_exec_fn: None,
            allow_heuristic_tiebreak: false,
        }
    }

    /// Step 1 (Eligibility): verify `slot` meets EVERY caller requirement fail-closed.
    /// A lower step bound NEVER outweighs an unmet stack requirement, ISA mismatch,
    /// contract/domain mismatch, or leakage-policy violation.
    pub fn check_eligible(&self, slot: &VerifiedImplSlot) -> Result<(), EligibilityRejection> {
        let Self {
            required_contract_id,
            required_abi_id,
            required_domain,
            comparison_points,
            max_stack_bytes,
            max_step_budget,
            supported_isas,
            required_leakage_policy,
            required_exec_fn,
            allow_heuristic_tiebreak: _,
        } = self;

        if slot.execution_model().is_model_only() {
            return Err(EligibilityRejection::new(
                E_STORE_MODEL_ONLY_FORBIDDEN,
                "model-only NobleRegionMachine slot is ineligible",
            ));
        }

        if let Some(req_cid) = required_contract_id {
            if slot.contract_id() != req_cid {
                return Err(EligibilityRejection::new(
                    E_STORE_CONTRACT_OR_ABI_MISMATCH,
                    format!(
                        "slot contract_id `{}` != required `{}`",
                        slot.contract_id().to_hex(),
                        req_cid.to_hex()
                    ),
                ));
            }
        }

        if let Some(req_abi) = required_abi_id {
            if slot.abi_id() != req_abi {
                return Err(EligibilityRejection::new(
                    E_STORE_CONTRACT_OR_ABI_MISMATCH,
                    format!(
                        "slot abi_id `{}` != required `{}`",
                        slot.abi_id().to_hex(),
                        req_abi.to_hex()
                    ),
                ));
            }
        }

        if slot.proven_stack_bytes() == 0 || slot.proven_stack_bytes() > *max_stack_bytes {
            return Err(EligibilityRejection::new(
                E_STORE_STACK_CAPACITY_EXCEEDED,
                format!(
                    "slot proven_stack_bytes ({}) exceeds caller max_stack_bytes ({max_stack_bytes})",
                    slot.proven_stack_bytes()
                ),
            ));
        }

        if !supported_isas.contains(&slot.isa_required()) {
            return Err(EligibilityRejection::new(
                E_STORE_ISA_UNSUPPORTED,
                format!(
                    "slot isa_required `{}` is not supported by caller policy",
                    slot.isa_required().as_str()
                ),
            ));
        }

        for dep in slot.callee_binding().transitive_deps() {
            if let Err(err) = dep.validate() {
                return Err(EligibilityRejection::new(
                    E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                    err.to_string(),
                ));
            }
            if !supported_isas.contains(&dep.isa_required) {
                return Err(EligibilityRejection::new(
                    E_STORE_INCOMPATIBLE_TRANSITIVE_DEP,
                    format!(
                        "transitive callee dependency ISA `{}` is unsupported by caller policy",
                        dep.isa_required.as_str()
                    ),
                ));
            }
        }

        if let Some(req_fn) = required_exec_fn {
            if slot.callee_binding().exec_fn() != req_fn {
                return Err(EligibilityRejection::new(
                    E_STORE_EXEC_FN_MISMATCH,
                    format!(
                        "slot exec_fn `{}` != required `{req_fn}`",
                        slot.callee_binding().exec_fn()
                    ),
                ));
            }
        }

        if let Some(req_domain) = required_domain {
            if slot.proven_step_bound().input_domain() != req_domain {
                return Err(EligibilityRejection::new(
                    E_STORE_DOMAIN_INCOMPATIBLE,
                    format!(
                        "slot input domain `{}` != required `{}`",
                        slot.proven_step_bound().input_domain().name,
                        req_domain.name
                    ),
                ));
            }
        }

        let eval_points = effective_comparison_points(slot.proven_step_bound(), comparison_points);
        for pt in &eval_points {
            let val = slot.proven_step_bound().eval_u64(pt).map_err(|e| {
                EligibilityRejection::new(
                    E_STORE_DOMAIN_INCOMPATIBLE,
                    format!("slot proven_step_bound fails on required domain point: {e}"),
                )
            })?;
            if let Some(budget) = max_step_budget {
                if val > *budget {
                    return Err(EligibilityRejection::new(
                        E_STORE_RESOURCE_BUDGET_EXCEEDED,
                        format!("slot proven step bound {val} exceeds budget {budget}"),
                    ));
                }
            }
        }

        if let Some(req_leak) = required_leakage_policy {
            match &slot.established_properties().leakage {
                Some(ev) if ev.policy == *req_leak => {}
                Some(ev) => {
                    return Err(EligibilityRejection::new(
                        E_STORE_LEAKAGE_POLICY_UNMET,
                        format!(
                            "slot leakage policy `{}` != required `{}`",
                            ev.policy.as_str(),
                            req_leak.as_str()
                        ),
                    ));
                }
                None => {
                    return Err(EligibilityRejection::new(
                        E_STORE_LEAKAGE_POLICY_UNMET,
                        format!(
                            "slot lacks required leakage policy `{}`",
                            req_leak.as_str()
                        ),
                    ));
                }
            }
        }

        Ok(())
    }
}

fn effective_comparison_points(
    bound: &ProvenBound,
    configured: &[BTreeMap<String, u64>],
) -> Vec<BTreeMap<String, u64>> {
    if !configured.is_empty()
        && configured
            .iter()
            .all(|pt| bound.input_domain().check_point(pt).is_ok())
    {
        return configured.to_vec();
    }
    let mut pt = BTreeMap::new();
    for (k, range) in &bound.input_domain().params {
        pt.insert(k.clone(), range.min);
    }
    vec![pt]
}

/// Outcome of Step 2 (Preference comparison between two eligible slots).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreferenceDecision {
    PreferCandidate(SelectionBasis),
    RetainCurrent,
}

/// Step 2 (Preference): compare two ELIGIBLE slots using `compare_bounds` over a common input
/// domain, or break incomparable/crossing ties ONLY via an explicitly labelled zero-proof
/// `HeuristicBenchmark`.
pub fn select_preferred_slot(
    policy: &SlotSelectionPolicy,
    current: &VerifiedImplSlot,
    candidate: &VerifiedImplSlot,
) -> Result<PreferenceDecision, EligibilityRejection> {
    // Re-check Step 1 eligibility unconditionally so preference can NEVER pick an ineligible slot.
    policy.check_eligible(candidate)?;

    if candidate.contract_id() != current.contract_id() {
        return Err(EligibilityRejection::new(
            E_STORE_CONTRACT_OR_ABI_MISMATCH,
            format!(
                "candidate contract_id `{}` disagrees with incumbent `{}`",
                candidate.contract_id().to_hex(),
                current.contract_id().to_hex()
            ),
        ));
    }

    let points =
        effective_comparison_points(candidate.proven_step_bound(), &policy.comparison_points);

    match compare_bounds(
        candidate.proven_step_bound(),
        current.proven_step_bound(),
        &points,
    ) {
        Ok(BoundOrder::LhsStrictlyTighter) => Ok(PreferenceDecision::PreferCandidate(
            SelectionBasis::ProvenStepBoundStrictlyTighter,
        )),
        Ok(BoundOrder::RhsStrictlyTighter) => Ok(PreferenceDecision::RetainCurrent),
        Ok(BoundOrder::EqualOnDomain) => {
            if candidate.proven_stack_bytes() < current.proven_stack_bytes() {
                return Ok(PreferenceDecision::PreferCandidate(
                    SelectionBasis::ProvenStackBoundStrictlyTighter,
                ));
            }
            if candidate.proven_stack_bytes() > current.proven_stack_bytes() {
                return Ok(PreferenceDecision::RetainCurrent);
            }
            Ok(try_heuristic_tiebreak(policy, current, candidate))
        }
        Ok(BoundOrder::IncomparableCrossing {
            lhs_smaller_at: _,
            rhs_smaller_at: _,
            lhs_at_first: _,
            rhs_at_first: _,
            lhs_at_second: _,
            rhs_at_second: _,
        })
        | Err(_) => Ok(try_heuristic_tiebreak(policy, current, candidate)),
    }
}

fn try_heuristic_tiebreak(
    policy: &SlotSelectionPolicy,
    current: &VerifiedImplSlot,
    candidate: &VerifiedImplSlot,
) -> PreferenceDecision {
    if !policy.allow_heuristic_tiebreak {
        return PreferenceDecision::RetainCurrent;
    }
    match (
        candidate.heuristic_benchmark(),
        current.heuristic_benchmark(),
    ) {
        (Some(cand_b), Some(cur_b)) if cand_b.median_ns() < cur_b.median_ns() => {
            PreferenceDecision::PreferCandidate(SelectionBasis::HeuristicTieBreak {
                candidate_label: cand_b.label().to_string(),
                candidate_median_ns: cand_b.median_ns(),
                current_median_ns: cur_b.median_ns(),
                grants_zero_proof: cand_b.grants_zero_proof(),
            })
        }
        _ => PreferenceDecision::RetainCurrent,
    }
}

/// Step 3 (Binding): linked image layout parameters validated whenever a slot is installed
/// or swapped (including different-sized swaps!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedLayoutSpec {
    pub image_capacity_bytes: u64,
    pub required_alignment: u64,
    pub reserved_peer_intervals: Vec<(u64, u64)>,
    pub optional_fragments: Option<(Vec<HintFragment>, u64)>,
}

impl LinkedLayoutSpec {
    pub fn default_for_offline_slot() -> Self {
        Self {
            image_capacity_bytes: MAX_ARTIFACT_BYTES as u64,
            required_alignment: 1,
            reserved_peer_intervals: Vec::new(),
            optional_fragments: None,
        }
    }
}

/// Fresh artifact-bound receipt minted in Step 3 whenever an image is installed or swapped.
/// Private constructor, ZERO `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledSlotReceipt {
    abi_id: AbiId,
    spec_id: SpecId,
    contract_id: ContractId,
    artifact_blake3: Blake3Hex32,
    artifact_len: usize,
    target_offset: u64,
    capability_blake3: Blake3Hex32,
    layout_binding_blake3: Blake3Hex32,
    slot_receipt_blake3: Blake3Hex32,
}

impl InstalledSlotReceipt {
    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        &self.artifact_blake3
    }

    pub const fn artifact_len(&self) -> usize {
        self.artifact_len
    }

    pub const fn target_offset(&self) -> u64 {
        self.target_offset
    }

    pub const fn capability_blake3(&self) -> &Blake3Hex32 {
        &self.capability_blake3
    }

    pub const fn layout_binding_blake3(&self) -> &Blake3Hex32 {
        &self.layout_binding_blake3
    }

    pub const fn slot_receipt_blake3(&self) -> &Blake3Hex32 {
        &self.slot_receipt_blake3
    }
}

/// Step 3 (Binding): validate final linked layout for `slot` (supporting different-sized
/// replacements!) and mint a fresh artifact-bound [`InstalledSlotReceipt`].
pub fn validate_and_bind_linked_layout(
    slot: &VerifiedImplSlot,
    layout: &LinkedLayoutSpec,
) -> Result<InstalledSlotReceipt, CoreError> {
    let LinkedLayoutSpec {
        image_capacity_bytes,
        required_alignment,
        reserved_peer_intervals,
        optional_fragments,
    } = layout;

    let bytes = slot.artifact_bytes();
    if bytes.is_empty() {
        return Err(CoreError::LayoutValidationFailed {
            code: E_STORE_LINKED_LAYOUT_INVALID,
            message: "installed artifact bytes must be non-empty".to_string(),
        });
    }
    let actual_b3 = Blake3Hex32::of_bytes(bytes);
    if &actual_b3 != slot.artifact_blake3() {
        return Err(CoreError::LayoutValidationFailed {
            code: E_STORE_LINKED_LAYOUT_INVALID,
            message: "slot artifact bytes disagree with certified artifact_blake3".to_string(),
        });
    }

    let offset = slot.callee_binding().target_offset();
    let len_u64 = bytes.len() as u64;
    if *required_alignment > 1 && !offset.is_multiple_of(*required_alignment) {
        return Err(CoreError::LayoutValidationFailed {
            code: E_STORE_LINKED_LAYOUT_INVALID,
            message: format!(
                "slot target_offset {offset} is not aligned to {required_alignment} bytes"
            ),
        });
    }
    let end = offset
        .checked_add(len_u64)
        .ok_or_else(|| CoreError::LayoutValidationFailed {
            code: E_STORE_LINKED_LAYOUT_INVALID,
            message: "slot [offset, offset + len) overflows u64".to_string(),
        })?;
    if end > *image_capacity_bytes {
        return Err(CoreError::LayoutValidationFailed {
            code: E_STORE_LINKED_LAYOUT_INVALID,
            message: format!(
                "slot [{offset}..{end}) exceeds image capacity {image_capacity_bytes}"
            ),
        });
    }
    for &(peer_start, peer_end) in reserved_peer_intervals {
        if peer_start > peer_end {
            return Err(CoreError::LayoutValidationFailed {
                code: E_STORE_LINKED_LAYOUT_INVALID,
                message: format!("malformed peer interval [{peer_start}..{peer_end})"),
            });
        }
        if offset < peer_end && peer_start < end {
            return Err(CoreError::LayoutValidationFailed {
                code: E_STORE_LINKED_LAYOUT_INVALID,
                message: format!(
                    "slot [{offset}..{end}) overlaps reserved peer interval [{peer_start}..{peer_end})"
                ),
            });
        }
    }

    let validated_frag_binding = match optional_fragments {
        Some((frags, epilogue_offset)) => {
            let binding = ValidatedImageBinding::check(bytes, len_u64, frags, *epilogue_offset)
                .map_err(|e| CoreError::LayoutValidationFailed {
                    code: E_STORE_LINKED_LAYOUT_INVALID,
                    message: format!("ValidatedImageBinding failed: {e}"),
                })?;
            Some(binding.binding_blake3())
        }
        None => None,
    };

    let mut lh = blake3::Hasher::new();
    lh.update(LAYOUT_BINDING_DOMAIN_SEP);
    lh.update(slot.abi_id().as_digest().as_bytes());
    lh.update(slot.contract_id().as_digest().as_bytes());
    lh.update(slot.artifact_blake3().as_bytes());
    lh.update(&len_u64.to_le_bytes());
    lh.update(&offset.to_le_bytes());
    lh.update(&slot.capability_blake3());
    slot.callee_binding().hash_into(&mut lh);
    match validated_frag_binding {
        Some(fb) => {
            lh.update(&[1u8]);
            lh.update(&fb);
        }
        None => {
            lh.update(&[0u8]);
        }
    }
    let layout_binding_blake3 = Blake3Hex32::from_bytes(*lh.finalize().as_bytes());

    let mut rh = blake3::Hasher::new();
    rh.update(SLOT_RECEIPT_DOMAIN_SEP);
    rh.update(slot.spec_id().as_digest().as_bytes());
    rh.update(slot.contract_id().as_digest().as_bytes());
    rh.update(slot.abi_id().as_digest().as_bytes());
    rh.update(slot.artifact_blake3().as_bytes());
    rh.update(&len_u64.to_le_bytes());
    rh.update(&offset.to_le_bytes());
    rh.update(&slot.capability_blake3());
    rh.update(layout_binding_blake3.as_bytes());
    rh.update(&slot.proven_step_bound().digest_blake3());
    rh.update(&slot.proven_stack_bound().digest_blake3());
    let slot_receipt_blake3 = Blake3Hex32::from_bytes(*rh.finalize().as_bytes());

    Ok(InstalledSlotReceipt {
        abi_id: slot.abi_id().clone(),
        spec_id: slot.spec_id().clone(),
        contract_id: slot.contract_id().clone(),
        artifact_blake3: slot.artifact_blake3().clone(),
        artifact_len: bytes.len(),
        target_offset: offset,
        capability_blake3: Blake3Hex32::from_bytes(slot.capability_blake3()),
        layout_binding_blake3,
        slot_receipt_blake3,
    })
}

// ---------------------------------------------------------------------------
// VerifiedImplSlot (constructed ONLY from AdmissionReceipt <- AdmissionCapability)
// ---------------------------------------------------------------------------

/// Executable implementation slot admitted into the local runtime table.
/// Private constructor + ZERO `Deserialize` ensures an unverified or bound-free blob can
/// NEVER inhabit a `VerifiedImplSlot`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedImplSlot {
    abi_id: AbiId,
    spec_id: SpecId,
    contract_id: ContractId,
    artifact_blake3: Blake3Hex32,
    bundle_blake3: BundleHash,
    isa_required: IsaTarget,
    execution_model: ExecutionModel,
    checker_digest: Blake3Hex32,
    capability_blake3: [u8; 32],
    established_properties: EstablishedProperties,
    proven_step_bound: ProvenBound,
    proven_stack_bound: ProvenBound,
    proven_step_bound_at_min: u64,
    proven_stack_bytes: u64,
    callee_binding: CalleeBindingRecord,
    heuristic_benchmark: Option<HeuristicBenchmark>,
    artifact_bytes: Vec<u8>,
    checker_summary: String,
}

impl VerifiedImplSlot {
    /// Construct a `VerifiedImplSlot` strictly from a matching `ImplBundle` +
    /// `AdmissionReceipt` (which itself can ONLY be minted from an `AdmissionCapability`).
    ///
    /// Rejects fail-closed on ANY label mismatch (`spec_id`, `contract_id`, `abi_id`,
    /// `artifact_blake3`, `bundle_blake3`, `isa_required`), any claimed bound strictly below
    /// the proven bound (`ClaimBelowProven`), any `exec_fn` mismatch, any zero `peak_stack_fn`,
    /// or any incompatible transitive dependency.
    pub fn admit(
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        heuristic_benchmark: Option<HeuristicBenchmark>,
    ) -> Result<Self, SyncRejectionReason> {
        let ImplBundle {
            bundle_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload: _,
        } = bundle;

        let AdmissionReceipt {
            slot_binding,
            profile: _,
            spec_id: r_spec_id,
            contract_id: r_contract_id,
            abi_id: r_abi_id,
            artifact_blake3: r_artifact_blake3,
            bundle_blake3: r_bundle_blake3,
            execution_model,
            checker_digest,
            required_isa,
            established_properties,
            proven_step_bound,
            proven_stack_bound,
            proven_step_bound_at_min,
            proven_stack_bytes,
            callee_binding,
            checker_summary,
        } = receipt;

        if execution_model.is_model_only() {
            return Err(SyncRejectionReason::ModelOnlyRejected);
        }
        if r_spec_id != spec_id {
            return Err(SyncRejectionReason::ReceiptBindingMismatch { field: "spec_id" });
        }
        if r_contract_id != contract_id {
            return Err(SyncRejectionReason::ReceiptBindingMismatch {
                field: "contract_id",
            });
        }
        if r_abi_id != abi_id {
            return Err(SyncRejectionReason::ReceiptBindingMismatch { field: "abi_id" });
        }
        if r_artifact_blake3 != artifact_blake3 {
            return Err(SyncRejectionReason::ReceiptBindingMismatch {
                field: "artifact_blake3",
            });
        }
        if r_bundle_blake3 != bundle_blake3 {
            return Err(SyncRejectionReason::ReceiptBindingMismatch {
                field: "bundle_blake3",
            });
        }
        if required_isa != isa_required {
            return Err(SyncRejectionReason::ReceiptBindingMismatch {
                field: "isa_required",
            });
        }
        if !is_valid_exec_fn_for_model(&execution_model, callee_binding.exec_fn()) {
            return Err(SyncRejectionReason::ExecFnMismatch {
                exec_fn: callee_binding.exec_fn().to_string(),
                model: execution_model.label().to_string(),
            });
        }
        if proven_stack_bytes == 0 || callee_binding.peak_stack_fn().peak_stack_bytes() == 0 {
            return Err(SyncRejectionReason::ZeroPeakStackFn);
        }
        for dep in callee_binding.transitive_deps() {
            if let Err(err) = dep.validate() {
                return Err(SyncRejectionReason::IncompatibleTransitiveDependency(
                    err.to_string(),
                ));
            }
        }
        if claimed_stack_bytes < proven_stack_bytes {
            return Err(SyncRejectionReason::ClaimBelowProven {
                field: "stack_bytes",
                claimed: claimed_stack_bytes,
                proven: proven_stack_bytes,
            });
        }
        if claimed_step_bound < proven_step_bound_at_min {
            return Err(SyncRejectionReason::ClaimBelowProven {
                field: "step_bound",
                claimed: claimed_step_bound,
                proven: proven_step_bound_at_min,
            });
        }
        if let BoundExpr::Const(exact_steps) = proven_step_bound.expr() {
            if claimed_step_bound < *exact_steps {
                return Err(SyncRejectionReason::ClaimBelowProven {
                    field: "step_bound",
                    claimed: claimed_step_bound,
                    proven: *exact_steps,
                });
            }
        }

        // All fields are sourced strictly from the checker-certified AdmissionReceipt.
        Ok(Self {
            abi_id: r_abi_id,
            spec_id: r_spec_id,
            contract_id: r_contract_id,
            artifact_blake3: r_artifact_blake3,
            bundle_blake3: r_bundle_blake3,
            isa_required: required_isa,
            execution_model,
            checker_digest,
            capability_blake3: slot_binding.capability_blake3(),
            established_properties: *established_properties,
            proven_step_bound: *proven_step_bound,
            proven_stack_bound: *proven_stack_bound,
            proven_step_bound_at_min,
            proven_stack_bytes,
            callee_binding: *callee_binding,
            heuristic_benchmark,
            artifact_bytes,
            checker_summary,
        })
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        &self.artifact_blake3
    }

    pub const fn bundle_blake3(&self) -> &BundleHash {
        &self.bundle_blake3
    }

    pub const fn isa_required(&self) -> IsaTarget {
        self.isa_required
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn checker_digest(&self) -> &Blake3Hex32 {
        &self.checker_digest
    }

    pub const fn capability_blake3(&self) -> [u8; 32] {
        self.capability_blake3
    }

    pub fn established_properties(&self) -> &EstablishedProperties {
        &self.established_properties
    }

    pub fn proven_step_bound(&self) -> &ProvenBound {
        &self.proven_step_bound
    }

    pub fn proven_stack_bound(&self) -> &ProvenBound {
        &self.proven_stack_bound
    }

    pub const fn proven_step_bound_at_min(&self) -> u64 {
        self.proven_step_bound_at_min
    }

    pub const fn proven_stack_bytes(&self) -> u64 {
        self.proven_stack_bytes
    }

    pub fn callee_binding(&self) -> &CalleeBindingRecord {
        &self.callee_binding
    }

    pub fn heuristic_benchmark(&self) -> Option<&HeuristicBenchmark> {
        self.heuristic_benchmark.as_ref()
    }

    pub fn artifact_bytes(&self) -> &[u8] {
        &self.artifact_bytes
    }

    pub fn checker_summary(&self) -> &str {
        &self.checker_summary
    }
}

// ---------------------------------------------------------------------------
// Hexagonal Ports (explicit boundaries between pure core & I/O adapters)
// ---------------------------------------------------------------------------

/// Entry stored in the untrusted local or distributed doc index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocIndexEntry {
    pub key: DocKey,
    pub author: AuthorId,
    pub blob_hash: BundleHash,
    pub claimed_len: u64,
}

/// Content-addressed blob storage & fetch port (backed by local disk, Iroh QUIC, or memory).
pub trait BlobStorePort {
    fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError>;
    fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError>;
}

/// Distributed/local key-value doc index port supporting both `impl/` and `contract/` entries.
pub trait DocIndexPort {
    fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError>;
    fn list_impls_for_abi(
        &self,
        abi_id: &AbiId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError>;
    fn list_contracts_for_spec(
        &self,
        spec_id: &SpecId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        let _ = (spec_id, max_entries);
        Ok(Vec::new())
    }
}

/// Peer discovery port (returns remote peer identifiers or addresses for sync).
pub trait DiscoveryPort {
    fn discovered_peers(&self) -> Vec<String>;
}

/// Zero-trust admission verifier port (backed by `noble-witness-check` / `noble-pcc`).
pub trait AdmissionVerifierPort {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict;
}

/// Local atomic executable slot table port enforcing 3-step selection and layout binding.
pub trait SlotTablePort {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot>;
    fn current_receipt(&self, abi_id: &AbiId) -> Option<InstalledSlotReceipt>;
    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError>;
    fn list_slots(&self) -> Vec<VerifiedImplSlot>;
}

/// Outcome of attempting to install or hot-swap a verified slot via 3-step selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwapOutcome {
    InstalledInitial {
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        artifact_len: usize,
        proven_step_bound_at_min: u64,
        proven_stack_bytes: u64,
        installed_receipt: Box<InstalledSlotReceipt>,
    },
    HotSwapped {
        abi_id: AbiId,
        previous_artifact: Blake3Hex32,
        previous_artifact_len: usize,
        new_artifact: Blake3Hex32,
        new_artifact_len: usize,
        basis: SelectionBasis,
        installed_receipt: Box<InstalledSlotReceipt>,
    },
    RetainedCurrent {
        abi_id: AbiId,
        current_artifact: Blake3Hex32,
        candidate_artifact: Blake3Hex32,
    },
}

/// Pure in-memory `SlotTablePort` implementation enforcing the exact 3-step selection order:
/// 1. Eligibility (`SlotSelectionPolicy::check_eligible`),
/// 2. Preference (`select_preferred_slot` via `compare_bounds` / explicit zero-proof heuristic),
/// 3. Binding (`validate_and_bind_linked_layout` issuing a fresh artifact-bound receipt).
#[derive(Debug, Clone)]
pub struct InMemorySlotTable {
    policy: SlotSelectionPolicy,
    layout: LinkedLayoutSpec,
    slots: BTreeMap<AbiId, VerifiedImplSlot>,
    receipts: BTreeMap<AbiId, InstalledSlotReceipt>,
}

impl Default for InMemorySlotTable {
    fn default() -> Self {
        Self::new()
    }
}

impl InMemorySlotTable {
    pub fn new() -> Self {
        Self::with_policy(
            SlotSelectionPolicy::with_stack_limit(1024 * 1024),
            LinkedLayoutSpec::default_for_offline_slot(),
        )
    }

    pub fn with_policy(policy: SlotSelectionPolicy, layout: LinkedLayoutSpec) -> Self {
        Self {
            policy,
            layout,
            slots: BTreeMap::new(),
            receipts: BTreeMap::new(),
        }
    }

    pub fn policy(&self) -> &SlotSelectionPolicy {
        &self.policy
    }

    pub fn layout(&self) -> &LinkedLayoutSpec {
        &self.layout
    }

    pub fn set_policy(&mut self, policy: SlotSelectionPolicy) {
        self.policy = policy;
    }

    pub fn set_layout(&mut self, layout: LinkedLayoutSpec) {
        self.layout = layout;
    }

    /// Evaluate Steps 1, 2, and 3 WITHOUT mutating internal state (used by `AtomicFsSlotTable`
    /// to validate and mint the fresh receipt before atomic disk persistence).
    pub fn plan_install_or_swap(
        &self,
        slot: &VerifiedImplSlot,
    ) -> Result<Option<(SelectionBasis, InstalledSlotReceipt)>, CoreError> {
        // Step 1: Eligibility (unmet stack/ISA/budget/leakage/domain/contract ALWAYS fails closed).
        self.policy
            .check_eligible(slot)
            .map_err(CoreError::EligibilityRejected)?;

        // Step 2: Preference.
        let basis = match self.slots.get(slot.abi_id()) {
            None => SelectionBasis::InitialInstall,
            Some(current) => match select_preferred_slot(&self.policy, current, slot)
                .map_err(CoreError::EligibilityRejected)?
            {
                PreferenceDecision::PreferCandidate(b) => b,
                PreferenceDecision::RetainCurrent => return Ok(None),
            },
        };

        // Step 3: Binding (validate final linked layout & mint fresh artifact-bound receipt).
        let receipt = validate_and_bind_linked_layout(slot, &self.layout)?;
        Ok(Some((basis, receipt)))
    }
}

impl SlotTablePort for InMemorySlotTable {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot> {
        self.slots.get(abi_id).cloned()
    }

    fn current_receipt(&self, abi_id: &AbiId) -> Option<InstalledSlotReceipt> {
        self.receipts.get(abi_id).cloned()
    }

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError> {
        let abi_id = slot.abi_id().clone();
        match self.plan_install_or_swap(&slot)? {
            None => {
                let current = self.slots.get(&abi_id).ok_or_else(|| {
                    CoreError::Transport("internal invariant: missing current slot".to_string())
                })?;
                Ok(SwapOutcome::RetainedCurrent {
                    abi_id,
                    current_artifact: current.artifact_blake3().clone(),
                    candidate_artifact: slot.artifact_blake3().clone(),
                })
            }
            Some((basis, installed_receipt)) => {
                let new_artifact = slot.artifact_blake3().clone();
                let new_artifact_len = slot.artifact_bytes().len();
                let step_min = slot.proven_step_bound_at_min();
                let stack = slot.proven_stack_bytes();
                let prev = self.slots.insert(abi_id.clone(), slot);
                self.receipts
                    .insert(abi_id.clone(), installed_receipt.clone());
                match prev {
                    None => Ok(SwapOutcome::InstalledInitial {
                        abi_id,
                        artifact_blake3: new_artifact,
                        artifact_len: new_artifact_len,
                        proven_step_bound_at_min: step_min,
                        proven_stack_bytes: stack,
                        installed_receipt: Box::new(installed_receipt),
                    }),
                    Some(previous) => Ok(SwapOutcome::HotSwapped {
                        abi_id,
                        previous_artifact: previous.artifact_blake3().clone(),
                        previous_artifact_len: previous.artifact_bytes().len(),
                        new_artifact,
                        new_artifact_len,
                        basis,
                        installed_receipt: Box::new(installed_receipt),
                    }),
                }
            }
        }
    }

    fn list_slots(&self) -> Vec<VerifiedImplSlot> {
        self.slots.values().cloned().collect()
    }
}

// ---------------------------------------------------------------------------
// Deterministic Zero-Trust Sync Engine
// ---------------------------------------------------------------------------

/// Closed enumeration of fail-closed rejection reasons during sync / admission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyncRejectionReason {
    AuthorLimitExceeded { max_authors: usize },
    DocLimitExceeded { max_docs: usize },
    KeyKindMismatch,
    KeyAbiMismatch,
    ClaimedSizeExceedsCap { claimed: u64, max: usize },
    BlobFetchFailed(String),
    BlobIntegrityMismatch { expected: String, actual: String },
    BundleValidationFailed(String),
    BundleAbiMismatch,
    BundleArtifactKeyMismatch,
    ResearchEvidenceOnly { code: String, reason: String },
    VerifierRejected { code: String, reason: String },
    ReceiptBindingMismatch { field: &'static str },
    ClaimBelowProven {
        field: &'static str,
        claimed: u64,
        proven: u64,
    },
    ExecFnMismatch { exec_fn: String, model: String },
    ZeroPeakStackFn,
    ModelOnlyRejected,
    IncompatibleTransitiveDependency(String),
    IneligibleCandidate(EligibilityRejection),
    SlotPersistenceFailed(String),
}

/// Per-candidate outcome recorded in `SyncReport`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CandidateOutcome {
    Admitted(SwapOutcome),
    Rejected {
        key: String,
        author: String,
        reason: SyncRejectionReason,
    },
}

/// Summary report for one deterministic sync pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyncReport {
    pub subscribed_abis: usize,
    pub candidates_seen: usize,
    pub installed_or_swapped: usize,
    pub retained_current: usize,
    pub rejected: usize,
    pub outcomes: Vec<CandidateOutcome>,
}

/// Deterministic demand-filtered sync engine.
#[derive(Debug, Default)]
pub struct WorldStoreSyncEngine {
    subscribed_abis: BTreeSet<AbiId>,
}

impl WorldStoreSyncEngine {
    pub fn new() -> Self {
        Self {
            subscribed_abis: BTreeSet::new(),
        }
    }

    pub fn subscribe(&mut self, abi_id: AbiId) {
        self.subscribed_abis.insert(abi_id);
    }

    pub fn unsubscribe(&mut self, abi_id: &AbiId) -> bool {
        self.subscribed_abis.remove(abi_id)
    }

    pub fn subscribed_abis(&self) -> &BTreeSet<AbiId> {
        &self.subscribed_abis
    }

    /// Execute one demand-filtered, zero-trust sync pass over all subscribed `AbiId`s.
    pub fn sync_once<B, D, V, S>(
        &self,
        blobs: &B,
        index: &D,
        verifier: &V,
        slots: &mut S,
    ) -> Result<SyncReport, CoreError>
    where
        B: BlobStorePort,
        D: DocIndexPort,
        V: AdmissionVerifierPort,
        S: SlotTablePort,
    {
        let max_outcomes = self
            .subscribed_abis
            .len()
            .saturating_mul(MAX_DOCS_PER_ABI.saturating_add(1));
        let mut outcomes = Vec::new();
        let mut seen_authors = BTreeSet::new();
        let mut candidates_seen = 0usize;
        let mut installed_or_swapped = 0usize;
        let mut retained_current = 0usize;
        let mut rejected = 0usize;

        for abi_id in &self.subscribed_abis {
            let entries = index.list_impls_for_abi(abi_id, MAX_DOCS_PER_ABI.saturating_add(1))?;
            for (idx, entry) in entries.into_iter().enumerate() {
                candidates_seen = candidates_seen.saturating_add(1);
                let key_str = entry.key.to_key_string();
                let author_str = entry.author.as_str().to_string();

                if idx >= MAX_DOCS_PER_ABI {
                    rejected = rejected.saturating_add(1);
                    if outcomes.len() < max_outcomes {
                        outcomes.push(CandidateOutcome::Rejected {
                            key: key_str,
                            author: author_str,
                            reason: SyncRejectionReason::DocLimitExceeded {
                                max_docs: MAX_DOCS_PER_ABI,
                            },
                        });
                    }
                    continue;
                }

                if !seen_authors.contains(&entry.author) {
                    if seen_authors.len() >= MAX_AUTHORS_PER_SYNC {
                        rejected = rejected.saturating_add(1);
                        if outcomes.len() < max_outcomes {
                            outcomes.push(CandidateOutcome::Rejected {
                                key: key_str,
                                author: author_str,
                                reason: SyncRejectionReason::AuthorLimitExceeded {
                                    max_authors: MAX_AUTHORS_PER_SYNC,
                                },
                            });
                        }
                        continue;
                    }
                    seen_authors.insert(entry.author.clone());
                }

                match self.process_candidate(abi_id, &entry, blobs, verifier, slots) {
                    Ok(swap_outcome) => {
                        match &swap_outcome {
                            SwapOutcome::InstalledInitial {
                                abi_id: _,
                                artifact_blake3: _,
                                artifact_len: _,
                                proven_step_bound_at_min: _,
                                proven_stack_bytes: _,
                                installed_receipt: _,
                            }
                            | SwapOutcome::HotSwapped {
                                abi_id: _,
                                previous_artifact: _,
                                previous_artifact_len: _,
                                new_artifact: _,
                                new_artifact_len: _,
                                basis: _,
                                installed_receipt: _,
                            } => {
                                installed_or_swapped = installed_or_swapped.saturating_add(1);
                            }
                            SwapOutcome::RetainedCurrent {
                                abi_id: _,
                                current_artifact: _,
                                candidate_artifact: _,
                            } => {
                                retained_current = retained_current.saturating_add(1);
                            }
                        }
                        if outcomes.len() < max_outcomes {
                            outcomes.push(CandidateOutcome::Admitted(swap_outcome));
                        }
                    }
                    Err(reason) => {
                        rejected = rejected.saturating_add(1);
                        if outcomes.len() < max_outcomes {
                            outcomes.push(CandidateOutcome::Rejected {
                                key: key_str,
                                author: author_str,
                                reason,
                            });
                        }
                    }
                }
            }
        }

        Ok(SyncReport {
            subscribed_abis: self.subscribed_abis.len(),
            candidates_seen,
            installed_or_swapped,
            retained_current,
            rejected,
            outcomes,
        })
    }

    /// Verify a single self-consistent `ImplBundle` through `AdmissionVerifierPort`
    /// and atomically install or hot-swap it into `slots` if its `AbiId` is subscribed.
    pub fn verify_and_admit_bundle<V, S>(
        &self,
        bundle: ImplBundle,
        verifier: &V,
        slots: &mut S,
    ) -> Result<SwapOutcome, SyncRejectionReason>
    where
        V: AdmissionVerifierPort + ?Sized,
        S: SlotTablePort,
    {
        if !self.subscribed_abis.contains(bundle.abi_id()) {
            return Err(SyncRejectionReason::BundleAbiMismatch);
        }
        let receipt = match verifier.verify_bundle(&bundle) {
            AdmissionVerdict::Verified(r) => *r,
            AdmissionVerdict::ResearchOnly {
                code,
                reason,
                evidence: _,
            } => {
                return Err(SyncRejectionReason::ResearchEvidenceOnly { code, reason });
            }
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(SyncRejectionReason::VerifierRejected { code, reason });
            }
        };
        self.admit_verified_receipt(bundle, receipt, slots)
    }

    /// Atomically install or hot-swap a bundle using an already-minted `AdmissionReceipt`
    /// (which can ONLY come from a Step 3 `AdmissionCapability`).
    pub fn admit_verified_receipt<S>(
        &self,
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        slots: &mut S,
    ) -> Result<SwapOutcome, SyncRejectionReason>
    where
        S: SlotTablePort,
    {
        self.admit_verified_receipt_with_heuristic(bundle, receipt, None, slots)
    }

    /// Atomically install or hot-swap a bundle with an optional explicit zero-proof
    /// `HeuristicBenchmark` tie-breaker for incomparable/crossing bounds.
    pub fn admit_verified_receipt_with_heuristic<S>(
        &self,
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        heuristic: Option<HeuristicBenchmark>,
        slots: &mut S,
    ) -> Result<SwapOutcome, SyncRejectionReason>
    where
        S: SlotTablePort,
    {
        if !self.subscribed_abis.contains(bundle.abi_id()) {
            return Err(SyncRejectionReason::BundleAbiMismatch);
        }
        let verified_slot = VerifiedImplSlot::admit(bundle, receipt, heuristic)?;
        slots.install_or_swap(verified_slot).map_err(|e| match e {
            CoreError::EligibilityRejected(rej) => SyncRejectionReason::IneligibleCandidate(rej),
            other => SyncRejectionReason::SlotPersistenceFailed(other.to_string()),
        })
    }

    fn process_candidate<B, V, S>(
        &self,
        expected_abi: &AbiId,
        entry: &DocIndexEntry,
        blobs: &B,
        verifier: &V,
        slots: &mut S,
    ) -> Result<SwapOutcome, SyncRejectionReason>
    where
        B: BlobStorePort,
        V: AdmissionVerifierPort,
        S: SlotTablePort,
    {
        let (key_abi, key_artifact) = match &entry.key {
            DocKey::Impl {
                abi_id,
                artifact_blake3,
            } => (abi_id, artifact_blake3),
            DocKey::Spec { spec_id: _ }
            | DocKey::Contract {
                spec_id: _,
                contract_id: _,
            } => {
                return Err(SyncRejectionReason::KeyKindMismatch);
            }
        };

        if key_abi != expected_abi {
            return Err(SyncRejectionReason::KeyAbiMismatch);
        }

        if entry.claimed_len > MAX_BUNDLE_BYTES as u64 {
            return Err(SyncRejectionReason::ClaimedSizeExceedsCap {
                claimed: entry.claimed_len,
                max: MAX_BUNDLE_BYTES,
            });
        }

        let raw_bytes = blobs
            .get_blob(&entry.blob_hash, MAX_BUNDLE_BYTES)
            .map_err(|e| SyncRejectionReason::BlobFetchFailed(e.to_string()))?;

        let actual_blob_hash = BundleHash::of_bytes(&raw_bytes);
        if actual_blob_hash != entry.blob_hash {
            return Err(SyncRejectionReason::BlobIntegrityMismatch {
                expected: entry.blob_hash.to_hex(),
                actual: actual_blob_hash.to_hex(),
            });
        }

        let bundle = ImplBundle::from_wire_bytes(&raw_bytes)
            .map_err(|e| SyncRejectionReason::BundleValidationFailed(e.to_string()))?;

        if bundle.abi_id() != expected_abi {
            return Err(SyncRejectionReason::BundleAbiMismatch);
        }
        if bundle.artifact_blake3() != key_artifact {
            return Err(SyncRejectionReason::BundleArtifactKeyMismatch);
        }

        let receipt = match verifier.verify_bundle(&bundle) {
            AdmissionVerdict::Verified(r) => *r,
            AdmissionVerdict::ResearchOnly {
                code,
                reason,
                evidence: _,
            } => {
                return Err(SyncRejectionReason::ResearchEvidenceOnly { code, reason });
            }
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(SyncRejectionReason::VerifierRejected { code, reason });
            }
        };

        let verified_slot = VerifiedImplSlot::admit(bundle, receipt, None)?;
        slots.install_or_swap(verified_slot).map_err(|e| match e {
            CoreError::EligibilityRejected(rej) => SyncRejectionReason::IneligibleCandidate(rej),
            other => SyncRejectionReason::SlotPersistenceFailed(other.to_string()),
        })
    }
}
