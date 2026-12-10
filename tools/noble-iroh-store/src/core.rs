#![forbid(unsafe_code)]
//! Pure Hexagonal / FCIS Core for Noble's Zero-Trust Distributed World Store.
//!
//! Zero network I/O, zero subprocess calls, zero ambient clock/RNG.
//! All proof/admission witnesses (`VerifiedImplSlot`, `AdmissionReceipt`) have
//! private constructors and NEVER derive `Deserialize`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

/// Hard wire cap on a single serialized `ImplBundle` (4 MiB).
pub const MAX_BUNDLE_BYTES: usize = 4 * 1024 * 1024;
/// Hard cap on decoded machine-code / artifact bytes (2 MiB).
pub const MAX_ARTIFACT_BYTES: usize = 2 * 1024 * 1024;
/// Hard cap on witness payload text inside a bundle (2 MiB).
pub const MAX_WITNESS_BYTES: usize = 2 * 1024 * 1024;
/// Hard cap on doc entries processed per subscribed `AbiId` during a sync cycle.
pub const MAX_DOCS_PER_ABI: usize = 256;
/// Hard cap on distinct untrusted authors accepted per sync cycle.
pub const MAX_AUTHORS_PER_SYNC: usize = 64;
/// Maximum JSON nesting depth accepted by the strict duplicate-key validator.
pub const MAX_JSON_DEPTH: usize = 32;

const BUNDLE_DOMAIN_SEP: &[u8] = b"noble-impl-bundle/v1\0";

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
        if !s
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(CoreError::InvalidDigest(
                "digest must be strictly lowercase hexadecimal".to_string(),
            ));
        }
        let mut out = [0u8; 32];
        hex::decode_to_slice(s, &mut out)
            .map_err(|e| CoreError::InvalidDigest(format!("hex decode failed: {e}")))?;
        Ok(Self(out))
    }

    /// Return the raw 32 bytes.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Encode as canonical 64-character lowercase hex string.
    pub fn to_hex(&self) -> String {
        hex::encode(self.0)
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

/// Content-addressed BLAKE3 hash of an `ImplBundle` wire blob.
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
}

/// Exact 4-layer BLAKE3 key schema for `iroh-docs` / distributed index.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DocKey {
    /// `spec/<spec_id>` -> DualSpecDossier blob hash
    Spec { spec_id: SpecId },
    /// `contract/<spec_id>/<contract_id>` -> ContractManifest blob hash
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

/// Core validation and wire-parsing errors.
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
            Self::Transport(m) => write!(f, "transport error: {m}"),
            Self::Verifier(m) => write!(f, "verifier error: {m}"),
        }
    }
}

impl std::error::Error for CoreError {}

// ---------------------------------------------------------------------------
// Strict duplicate-key JSON pre-validator (Invariant #13: Whole-Input Parser Exhaustion)
// ---------------------------------------------------------------------------

/// Rejects any JSON document containing duplicate object keys at any nesting level,
/// trailing garbage, or nesting deeper than `MAX_JSON_DEPTH`.
pub fn reject_duplicate_json_keys(input: &[u8]) -> Result<(), CoreError> {
    let text = std::str::from_utf8(input)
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
                    return Err(CoreError::MalformedJson("expected `:` after object key".to_string()));
                }
                *pos = pos.saturating_add(1);
                scan_json_value(b, pos, depth.saturating_add(1))?;
                skip_ws(b, pos);
                if *pos >= b.len() {
                    return Err(CoreError::MalformedJson("unterminated JSON object".to_string()));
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
                    return Err(CoreError::MalformedJson("unterminated JSON array".to_string()));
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
        return Err(CoreError::MalformedJson("expected JSON string".to_string()));
    }
    let start = *pos;
    *pos = pos.saturating_add(1);
    while *pos < b.len() {
        let ch = b[*pos];
        if ch == b'\\' {
            *pos = pos.saturating_add(1);
            if *pos >= b.len() {
                return Err(CoreError::MalformedJson("unterminated escape".to_string()));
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
    Err(CoreError::MalformedJson("unterminated JSON string".to_string()))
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
            artifact_bytes_hex: hex::encode(artifact_bytes),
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
        if artifact_bytes_hex.len() > MAX_ARTIFACT_BYTES * 2 {
            return Err(CoreError::ArtifactTooLarge {
                actual: artifact_bytes_hex.len() / 2,
                max: MAX_ARTIFACT_BYTES,
            });
        }
        let artifact_bytes = hex::decode(&artifact_bytes_hex)
            .map_err(|e| CoreError::InvalidArtifactHex(e.to_string()))?;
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
// Authenticated admission witnesses (ZERO Deserialize, private constructors)
// ---------------------------------------------------------------------------

/// Ranking metric for selecting the strictly best verified implementation
/// of a fixed `AbiId`. Lower `(proven_step_bound, proven_stack_bytes, local_bench_ns)` is better.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PerformanceRank {
    proven_step_bound: u64,
    proven_stack_bytes: u64,
    local_bench_ns: Option<u64>,
}

impl PerformanceRank {
    pub const fn new(
        proven_step_bound: u64,
        proven_stack_bytes: u64,
        local_bench_ns: Option<u64>,
    ) -> Self {
        Self {
            proven_step_bound,
            proven_stack_bytes,
            local_bench_ns,
        }
    }

    pub const fn proven_step_bound(self) -> u64 {
        self.proven_step_bound
    }

    pub const fn proven_stack_bytes(self) -> u64 {
        self.proven_stack_bytes
    }

    pub const fn local_bench_ns(self) -> Option<u64> {
        self.local_bench_ns
    }

    /// Returns `true` iff `self` is strictly better than `other`.
    pub const fn strictly_better_than(self, other: Self) -> bool {
        if self.proven_step_bound != other.proven_step_bound {
            return self.proven_step_bound < other.proven_step_bound;
        }
        if self.proven_stack_bytes != other.proven_stack_bytes {
            return self.proven_stack_bytes < other.proven_stack_bytes;
        }
        match (self.local_bench_ns, other.local_bench_ns) {
            (Some(a), Some(b)) => a < b,
            _ => false,
        }
    }
}

/// Proof-carrying receipt minted ONLY by an `AdmissionVerifierPort` after
/// independent kernel replay succeeds. NEVER derives `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionReceipt {
    abi_id: AbiId,
    artifact_blake3: Blake3Hex32,
    bundle_blake3: BundleHash,
    proven_step_bound: u64,
    proven_stack_bytes: u64,
    checker_summary: String,
}

impl AdmissionReceipt {
    /// Construct an `AdmissionReceipt` bound to the exact verified bundle.
    /// Callers MUST only invoke this after an external TCB checker (`noble-witness-check`
    /// / `noble-pcc`) returns live-replayed `verified` admission.
    pub fn from_live_verified_verdict(
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        bundle_blake3: BundleHash,
        proven_step_bound: u64,
        proven_stack_bytes: u64,
        checker_summary: String,
    ) -> Self {
        Self {
            abi_id,
            artifact_blake3,
            bundle_blake3,
            proven_step_bound,
            proven_stack_bytes,
            checker_summary,
        }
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

    pub const fn proven_step_bound(&self) -> u64 {
        self.proven_step_bound
    }

    pub const fn proven_stack_bytes(&self) -> u64 {
        self.proven_stack_bytes
    }

    pub fn checker_summary(&self) -> &str {
        &self.checker_summary
    }
}

/// Closed verdict returned by `AdmissionVerifierPort`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmissionVerdict {
    Verified(AdmissionReceipt),
    Rejected { code: String, reason: String },
}

/// Executable implementation slot admitted into the local runtime table.
/// Private constructor + ZERO `Deserialize` ensures an unverified blob can never
/// inhabit a `VerifiedImplSlot`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedImplSlot {
    abi_id: AbiId,
    spec_id: SpecId,
    contract_id: ContractId,
    artifact_blake3: Blake3Hex32,
    bundle_blake3: BundleHash,
    isa_required: IsaTarget,
    rank: PerformanceRank,
    artifact_bytes: Vec<u8>,
    checker_summary: String,
}

impl VerifiedImplSlot {
    /// Internal constructor gated by matching `ImplBundle` + `AdmissionReceipt`.
    fn admit(
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        local_bench_ns: Option<u64>,
    ) -> Result<Self, SyncRejectionReason> {
        let ImplBundle {
            bundle_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            claimed_step_bound: _,
            claimed_stack_bytes: _,
            artifact_bytes,
            witness_payload: _,
        } = bundle;

        let AdmissionReceipt {
            abi_id: r_abi_id,
            artifact_blake3: r_artifact_blake3,
            bundle_blake3: r_bundle_blake3,
            proven_step_bound,
            proven_stack_bytes,
            checker_summary,
        } = receipt;

        if r_abi_id != abi_id {
            return Err(SyncRejectionReason::ReceiptBindingMismatch {
                field: "abi_id",
            });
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

        Ok(Self {
            abi_id,
            spec_id,
            contract_id,
            artifact_blake3,
            bundle_blake3,
            isa_required,
            rank: PerformanceRank::new(proven_step_bound, proven_stack_bytes, local_bench_ns),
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

    pub const fn rank(&self) -> PerformanceRank {
        self.rank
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

/// Entry stored in the untrusted distributed doc index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocIndexEntry {
    pub key: DocKey,
    pub author: AuthorId,
    pub blob_hash: BundleHash,
    pub claimed_len: u64,
}

/// Content-addressed blob storage & fetch port (backed by Iroh QUIC or memory).
pub trait BlobStorePort {
    fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError>;
    fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError>;
}

/// Distributed key-value doc index port (demand-filtered by `AbiId`).
pub trait DocIndexPort {
    fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError>;
    fn list_impls_for_abi(
        &self,
        abi_id: &AbiId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError>;
}

/// Peer discovery port (returns remote peer identifiers or addresses for sync).
pub trait DiscoveryPort {
    fn discovered_peers(&self) -> Vec<String>;
}

/// Zero-trust admission verifier port (backed by `noble-witness-check` / `noble-pcc`).
pub trait AdmissionVerifierPort {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict;
}

/// Local atomic executable slot table port.
pub trait SlotTablePort {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot>;
    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError>;
    fn list_slots(&self) -> Vec<VerifiedImplSlot>;
}

/// Outcome of attempting to install or hot-swap a verified slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwapOutcome {
    InstalledInitial {
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        rank: PerformanceRank,
    },
    HotSwapped {
        abi_id: AbiId,
        previous_artifact: Blake3Hex32,
        new_artifact: Blake3Hex32,
        previous_rank: PerformanceRank,
        new_rank: PerformanceRank,
    },
    RetainedCurrent {
        abi_id: AbiId,
        current_artifact: Blake3Hex32,
        candidate_artifact: Blake3Hex32,
    },
}

/// Pure in-memory `SlotTablePort` implementation with strict improvement-only hot-swap.
#[derive(Debug, Default, Clone)]
pub struct InMemorySlotTable {
    slots: BTreeMap<AbiId, VerifiedImplSlot>,
}

impl InMemorySlotTable {
    pub fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
        }
    }
}

impl SlotTablePort for InMemorySlotTable {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot> {
        self.slots.get(abi_id).cloned()
    }

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError> {
        let abi_id = slot.abi_id().clone();
        match self.slots.get(&abi_id) {
            None => {
                let artifact_blake3 = slot.artifact_blake3().clone();
                let rank = slot.rank();
                self.slots.insert(abi_id.clone(), slot);
                Ok(SwapOutcome::InstalledInitial {
                    abi_id,
                    artifact_blake3,
                    rank,
                })
            }
            Some(current) => {
                if slot.rank().strictly_better_than(current.rank()) {
                    let previous_artifact = current.artifact_blake3().clone();
                    let previous_rank = current.rank();
                    let new_artifact = slot.artifact_blake3().clone();
                    let new_rank = slot.rank();
                    self.slots.insert(abi_id.clone(), slot);
                    Ok(SwapOutcome::HotSwapped {
                        abi_id,
                        previous_artifact,
                        new_artifact,
                        previous_rank,
                        new_rank,
                    })
                } else {
                    Ok(SwapOutcome::RetainedCurrent {
                        abi_id,
                        current_artifact: current.artifact_blake3().clone(),
                        candidate_artifact: slot.artifact_blake3().clone(),
                    })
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

/// Closed enumeration of fail-closed rejection reasons during sync.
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
    VerifierRejected { code: String, reason: String },
    ReceiptBindingMismatch { field: &'static str },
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
            // Request up to MAX_DOCS_PER_ABI + 1 so we detect and record overflow explicitly.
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
                            SwapOutcome::InstalledInitial { .. }
                            | SwapOutcome::HotSwapped { .. } => {
                                installed_or_swapped = installed_or_swapped.saturating_add(1);
                            }
                            SwapOutcome::RetainedCurrent { .. } => {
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
    ///
    /// Enforces identical private-constructor `VerifiedImplSlot::admit` binding as `sync_once`.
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
            AdmissionVerdict::Verified(r) => r,
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(SyncRejectionReason::VerifierRejected { code, reason });
            }
        };
        self.admit_verified_receipt(bundle, receipt, slots)
    }

    /// Atomically install or hot-swap a bundle using an already-minted live-replayed
    /// `AdmissionReceipt` if its `AbiId` is subscribed.
    pub fn admit_verified_receipt<S>(
        &self,
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        slots: &mut S,
    ) -> Result<SwapOutcome, SyncRejectionReason>
    where
        S: SlotTablePort,
    {
        if !self.subscribed_abis.contains(bundle.abi_id()) {
            return Err(SyncRejectionReason::BundleAbiMismatch);
        }
        let verified_slot = VerifiedImplSlot::admit(bundle, receipt, None)?;
        slots
            .install_or_swap(verified_slot)
            .map_err(|e| SyncRejectionReason::SlotPersistenceFailed(e.to_string()))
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
            DocKey::Spec { .. } | DocKey::Contract { .. } => {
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
            AdmissionVerdict::Verified(r) => r,
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(SyncRejectionReason::VerifierRejected { code, reason });
            }
        };

        let verified_slot = VerifiedImplSlot::admit(bundle, receipt, None)?;
        slots
            .install_or_swap(verified_slot)
            .map_err(|e| SyncRejectionReason::SlotPersistenceFailed(e.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    struct MemBlobStore {
        blobs: RefCell<BTreeMap<BundleHash, Vec<u8>>>,
    }

    impl MemBlobStore {
        fn new() -> Self {
            Self {
                blobs: RefCell::new(BTreeMap::new()),
            }
        }

        fn insert_raw_under(&self, key: BundleHash, bytes: Vec<u8>) {
            self.blobs.borrow_mut().insert(key, bytes);
        }
    }

    impl BlobStorePort for MemBlobStore {
        fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
            let h = BundleHash::of_bytes(bytes);
            self.blobs.borrow_mut().insert(h.clone(), bytes.to_vec());
            Ok(h)
        }

        fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError> {
            let guard = self.blobs.borrow();
            let bytes = guard
                .get(hash)
                .ok_or_else(|| CoreError::Transport("blob not found".to_string()))?;
            if bytes.len() > max_bytes {
                return Err(CoreError::BundleTooLarge {
                    actual: bytes.len(),
                    max: max_bytes,
                });
            }
            Ok(bytes.clone())
        }
    }

    struct MemDocIndex {
        entries: RefCell<Vec<DocIndexEntry>>,
    }

    impl MemDocIndex {
        fn new() -> Self {
            Self {
                entries: RefCell::new(Vec::new()),
            }
        }
    }

    impl DocIndexPort for MemDocIndex {
        fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError> {
            self.entries.borrow_mut().push(entry);
            Ok(())
        }

        fn list_impls_for_abi(
            &self,
            abi_id: &AbiId,
            max_entries: usize,
        ) -> Result<Vec<DocIndexEntry>, CoreError> {
            let guard = self.entries.borrow();
            let filtered = guard
                .iter()
                .filter(|e| match &e.key {
                    DocKey::Impl { abi_id: a, .. } => a == abi_id,
                    DocKey::Spec { .. } | DocKey::Contract { .. } => false,
                })
                .take(max_entries)
                .cloned()
                .collect();
            Ok(filtered)
        }
    }

    struct MockStrictVerifier;

    impl AdmissionVerifierPort for MockStrictVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            if bundle.witness_payload() == "VALID_LIVE_REPLAY_WITNESS" {
                AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
                    bundle.abi_id().clone(),
                    bundle.artifact_blake3().clone(),
                    bundle.bundle_blake3().clone(),
                    bundle.claimed_step_bound(),
                    bundle.claimed_stack_bytes(),
                    "mock-triple-kernel-ok".to_string(),
                ))
            } else {
                AdmissionVerdict::Rejected {
                    code: "E_WITNESS_REJECTED".to_string(),
                    reason: "witness not live-replayed".to_string(),
                }
            }
        }
    }

    fn make_ids(seed: u8) -> (SpecId, ContractId, AbiId) {
        (
            SpecId::from_digest(Blake3Hex32::of_bytes(&[seed, 1])),
            ContractId::from_digest(Blake3Hex32::of_bytes(&[seed, 2])),
            AbiId::from_digest(Blake3Hex32::of_bytes(&[seed, 3])),
        )
    }

    #[test]
    fn doc_key_schema_roundtrip_and_rejects_bad_keys() {
        let (spec_id, contract_id, abi_id) = make_ids(7);
        let art = Blake3Hex32::of_bytes(b"machine-code");

        let k1 = DocKey::Spec {
            spec_id: spec_id.clone(),
        };
        assert_eq!(DocKey::parse(&k1.to_key_string()).unwrap(), k1);

        let k2 = DocKey::Contract {
            spec_id,
            contract_id,
        };
        assert_eq!(DocKey::parse(&k2.to_key_string()).unwrap(), k2);

        let k3 = DocKey::Impl {
            abi_id,
            artifact_blake3: art,
        };
        assert_eq!(DocKey::parse(&k3.to_key_string()).unwrap(), k3);

        assert!(DocKey::parse("impl/not-hex/123").is_err());
        assert!(DocKey::parse("unknown/abc").is_err());
    }

    #[test]
    fn duplicate_json_key_rejected_fail_closed() {
        let dup = br#"{"a":1,"b":{"x":2,"x":3}}"#;
        assert!(matches!(
            reject_duplicate_json_keys(dup),
            Err(CoreError::DuplicateJsonKey(k)) if k == "x"
        ));
    }

    #[test]
    fn demand_filtered_sync_hotswaps_strictly_better_and_rejects_downgrade() {
        let (spec_a, contract_a, abi_a) = make_ids(1);
        let (spec_b, contract_b, abi_b) = make_ids(2);
        let blobs = MemBlobStore::new();
        let index = MemDocIndex::new();
        let verifier = MockStrictVerifier;
        let mut slots = InMemorySlotTable::new();

        // Publish unsubscribed ABI B (must be ignored by demand filter).
        let b_other = ImplBundle::build(ImplBundleParams {
            spec_id: spec_b,
            contract_id: contract_b,
            abi_id: abi_b.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 10,
            claimed_stack_bytes: 16,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "VALID_LIVE_REPLAY_WITNESS".to_string(),
        })
        .unwrap();
        let b_other_bytes = b_other.to_wire_bytes().unwrap();
        let b_other_hash = blobs.put_blob(&b_other_bytes).unwrap();
        index
            .publish_entry(DocIndexEntry {
                key: b_other.doc_key(),
                author: AuthorId::parse("peer-other").unwrap(),
                blob_hash: b_other_hash,
                claimed_len: b_other_bytes.len() as u64,
            })
            .unwrap();

        // Publish v1 (slow: 200 steps, 128 stack) for ABI A.
        let v1 = ImplBundle::build(ImplBundleParams {
            spec_id: spec_a.clone(),
            contract_id: contract_a.clone(),
            abi_id: abi_a.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 200,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "VALID_LIVE_REPLAY_WITNESS".to_string(),
        })
        .unwrap();
        let v1_bytes = v1.to_wire_bytes().unwrap();
        let v1_hash = blobs.put_blob(&v1_bytes).unwrap();
        index
            .publish_entry(DocIndexEntry {
                key: v1.doc_key(),
                author: AuthorId::parse("peer-a").unwrap(),
                blob_hash: v1_hash,
                claimed_len: v1_bytes.len() as u64,
            })
            .unwrap();

        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_a.clone());

        let rep1 = engine.sync_once(&blobs, &index, &verifier, &mut slots).unwrap();
        assert_eq!(rep1.candidates_seen, 1);
        assert_eq!(rep1.installed_or_swapped, 1);
        assert_eq!(rep1.rejected, 0);
        assert!(slots.current_slot(&abi_b).is_none());
        assert_eq!(
            slots.current_slot(&abi_a).unwrap().artifact_blake3(),
            v1.artifact_blake3()
        );

        // Publish v2 (faster: 80 steps, 64 stack) + v3 (worse: 300 steps).
        let v2 = ImplBundle::build(ImplBundleParams {
            spec_id: spec_a.clone(),
            contract_id: contract_a.clone(),
            abi_id: abi_a.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 80,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3],
            witness_payload: "VALID_LIVE_REPLAY_WITNESS".to_string(),
        })
        .unwrap();
        let v2_bytes = v2.to_wire_bytes().unwrap();
        let v2_hash = blobs.put_blob(&v2_bytes).unwrap();
        index
            .publish_entry(DocIndexEntry {
                key: v2.doc_key(),
                author: AuthorId::parse("peer-a").unwrap(),
                blob_hash: v2_hash,
                claimed_len: v2_bytes.len() as u64,
            })
            .unwrap();

        let v3_worse = ImplBundle::build(ImplBundleParams {
            spec_id: spec_a,
            contract_id: contract_a,
            abi_id: abi_a.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 300,
            claimed_stack_bytes: 256,
            artifact_bytes: vec![0x90, 0x90, 0xc3],
            witness_payload: "VALID_LIVE_REPLAY_WITNESS".to_string(),
        })
        .unwrap();
        let v3_bytes = v3_worse.to_wire_bytes().unwrap();
        let v3_hash = blobs.put_blob(&v3_bytes).unwrap();
        index
            .publish_entry(DocIndexEntry {
                key: v3_worse.doc_key(),
                author: AuthorId::parse("peer-c").unwrap(),
                blob_hash: v3_hash,
                claimed_len: v3_bytes.len() as u64,
            })
            .unwrap();

        let rep2 = engine.sync_once(&blobs, &index, &verifier, &mut slots).unwrap();
        assert_eq!(rep2.installed_or_swapped, 1);
        assert_eq!(rep2.rejected, 0);
        let active = slots.current_slot(&abi_a).unwrap();
        assert_eq!(active.artifact_blake3(), v2.artifact_blake3());
        assert_eq!(active.rank().proven_step_bound(), 80);
    }

    #[test]
    fn adversarial_tampered_oversized_unverified_and_author_flood_rejected() {
        let (spec_a, contract_a, abi_a) = make_ids(9);
        let blobs = MemBlobStore::new();
        let index = MemDocIndex::new();
        let verifier = MockStrictVerifier;
        let mut slots = InMemorySlotTable::new();

        // 1. Tampered blob bytes under claimed hash.
        let good = ImplBundle::build(ImplBundleParams {
            spec_id: spec_a.clone(),
            contract_id: contract_a.clone(),
            abi_id: abi_a.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 10,
            claimed_stack_bytes: 16,
            artifact_bytes: vec![0xc3],
            witness_payload: "VALID_LIVE_REPLAY_WITNESS".to_string(),
        })
        .unwrap();
        let mut tampered_bytes = good.to_wire_bytes().unwrap();
        let claimed_hash = BundleHash::of_bytes(&tampered_bytes);
        tampered_bytes[0] ^= 0x01;
        blobs.insert_raw_under(claimed_hash.clone(), tampered_bytes);
        index
            .publish_entry(DocIndexEntry {
                key: good.doc_key(),
                author: AuthorId::parse("evil-tamper").unwrap(),
                blob_hash: claimed_hash,
                claimed_len: 200,
            })
            .unwrap();

        // 2. Oversized DoS claim.
        index
            .publish_entry(DocIndexEntry {
                key: good.doc_key(),
                author: AuthorId::parse("evil-dos").unwrap(),
                blob_hash: BundleHash::of_bytes(b"huge"),
                claimed_len: (MAX_BUNDLE_BYTES as u64) + 1,
            })
            .unwrap();

        // 3. Unreplayed / rejected witness.
        let unreplayed = ImplBundle::build(ImplBundleParams {
            spec_id: spec_a.clone(),
            contract_id: contract_a.clone(),
            abi_id: abi_a.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 5,
            claimed_stack_bytes: 8,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "format_validated_unreplayed".to_string(),
        })
        .unwrap();
        let u_bytes = unreplayed.to_wire_bytes().unwrap();
        let u_hash = blobs.put_blob(&u_bytes).unwrap();
        index
            .publish_entry(DocIndexEntry {
                key: unreplayed.doc_key(),
                author: AuthorId::parse("evil-unreplayed").unwrap(),
                blob_hash: u_hash.clone(),
                claimed_len: u_bytes.len() as u64,
            })
            .unwrap();

        // 4. Author flooding beyond MAX_AUTHORS_PER_SYNC.
        for i in 0..(MAX_AUTHORS_PER_SYNC + 5) {
            index
                .publish_entry(DocIndexEntry {
                    key: unreplayed.doc_key(),
                    author: AuthorId::parse(&format!("flood-author-{i}")).unwrap(),
                    blob_hash: u_hash.clone(),
                    claimed_len: u_bytes.len() as u64,
                })
                .unwrap();
        }

        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_a.clone());
        let rep = engine.sync_once(&blobs, &index, &verifier, &mut slots).unwrap();
        assert_eq!(rep.installed_or_swapped, 0);
        assert_eq!(rep.rejected, rep.candidates_seen);
        assert!(slots.current_slot(&abi_a).is_none());
        assert!(rep.outcomes.iter().any(|o| matches!(
            o,
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::BlobIntegrityMismatch { .. },
                ..
            }
        )));
        assert!(rep.outcomes.iter().any(|o| matches!(
            o,
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::ClaimedSizeExceedsCap { .. },
                ..
            }
        )));
        assert!(rep.outcomes.iter().any(|o| matches!(
            o,
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::VerifierRejected { .. },
                ..
            }
        )));
        assert!(rep.outcomes.iter().any(|o| matches!(
            o,
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::AuthorLimitExceeded { .. },
                ..
            }
        )));
    }
}
