#![forbid(unsafe_code)]
//! Length-delimited JSON RPC wire framing and closed request/response enums for `noble-execd`
//! (`#![no_std] + alloc`).

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

/// Maximum incoming RPC request frame size (64 KiB).
pub const MAX_REQUEST_FRAME_BYTES: u32 = 64 * 1024;

/// Maximum outgoing RPC response frame size (4 MiB).
pub const MAX_RESPONSE_FRAME_BYTES: u32 = 4 * 1024 * 1024;

/// Schema identifier for sealed JSON execution receipts emitted by `noble-exec --json`.
pub const EXEC_JSON_RECEIPT_SCHEMA: &str = "noble-exec-receipt/v1";

/// Domain separator for [`ExecJsonReceipt::receipt_blake3`].
pub const EXEC_JSON_RECEIPT_DIGEST_DOMAIN: &[u8] = b"noble-exec-receipt-digest/v1\0";

/// Closed RPC request enum (`deny_unknown_fields`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
pub enum Request {
    ExecAdmit { npkg_path: String },
    LibraryAdmit { npkg_path: String },
    CacheStatus,
    Health,
}

/// Wire DTO for a verified symbol entry returned in admission responses.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SymbolWireEntry {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub stack_bound: u32,
    pub isa: String,
    pub vaddr: u64,
    pub slice_blake3: String,
}

/// Wire DTO for an admitted `.npkg` response (`ExecAdmit` and `LibraryAdmit`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdmitWirePayload {
    pub schema: String,
    #[serde(rename = "authenticated")]
    pub is_authenticated: bool,
    /// Local execution policy, not the PCC verifier's proof verdict.
    #[serde(rename = "execution_authorized")]
    pub is_execution_authorized: bool,
    #[serde(rename = "live_replayed")]
    pub is_live_replayed: bool,
    #[serde(rename = "independent_kernel_verified")]
    pub is_independent_kernel_verified: bool,
    #[serde(rename = "cache_hit")]
    pub is_cache_hit: bool,
    #[serde(rename = "fsverity_enabled")]
    pub is_fsverity_enabled: bool,
    pub npkg_blake3: String,
    pub header_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub exec_text_blake3: String,
    pub payload_cache_path: String,
    pub executable_entry_vaddr: Option<u64>,
    pub symtab_json: String,
    pub symbols: Vec<SymbolWireEntry>,
}

fn is_strict_lowercase_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Sealed, private-field execution session witness minted SOLELY by
/// [`AdmitWirePayload::ensure_admitted`] after verifying authentication, execution
/// authorization, replay consistency, and strict 64-char lowercase hex on all four
/// canonical digests (`npkg_blake3`, `artifact_blake3`, `exec_text_blake3`, `spec_id`).
///
/// Intentionally implements ZERO `Deserialize`, ZERO `Default`, ZERO `Clone`/`Copy`,
/// and ZERO `pub fn new()`.
///
/// ```compile_fail,E0451
/// # use noble_execd::rpc::protocol::VerifiedExecSession;
/// let forged = VerifiedExecSession {
///     is_authenticated: true,
///     is_execution_authorized: true,
///     is_live_replayed: true,
///     is_independent_kernel_verified: true,
///     is_cache_hit: false,
///     npkg_blake3: String::new(),
///     artifact_blake3: String::new(),
///     exec_text_blake3: String::new(),
///     spec_id: String::new(),
///     payload_cache_path: String::new(),
/// };
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedExecSession {
    is_authenticated: bool,
    is_execution_authorized: bool,
    is_live_replayed: bool,
    is_independent_kernel_verified: bool,
    is_cache_hit: bool,
    npkg_blake3: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    spec_id: String,
    payload_cache_path: String,
}

impl VerifiedExecSession {
    pub const fn is_authenticated(&self) -> bool {
        self.is_authenticated
    }

    pub const fn is_execution_authorized(&self) -> bool {
        self.is_execution_authorized
    }

    pub const fn is_live_replayed(&self) -> bool {
        self.is_live_replayed
    }

    pub const fn is_independent_kernel_verified(&self) -> bool {
        self.is_independent_kernel_verified
    }

    pub const fn is_cache_hit(&self) -> bool {
        self.is_cache_hit
    }

    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn exec_text_blake3(&self) -> &str {
        &self.exec_text_blake3
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn payload_cache_path(&self) -> &str {
        &self.payload_cache_path
    }
}

impl AdmitWirePayload {
    /// Fail-closed check ensuring the daemon actually authenticated and authorized execution,
    /// validating strict 64-char lowercase hex on all four canonical digests, and minting a
    /// sealed [`VerifiedExecSession`] witness.
    pub fn ensure_admitted(&self) -> Result<VerifiedExecSession, crate::error::Failure> {
        let Self {
            schema: _,
            is_authenticated,
            is_execution_authorized,
            is_live_replayed,
            is_independent_kernel_verified,
            is_cache_hit,
            is_fsverity_enabled: _,
            npkg_blake3,
            header_blake3: _,
            spec_id,
            contract_id: _,
            abi_id: _,
            artifact_blake3,
            exec_text_off: _,
            exec_text_len: _,
            exec_text_blake3,
            payload_cache_path,
            executable_entry_vaddr: _,
            symtab_json: _,
            symbols: _,
        } = self;
        if !*is_authenticated || !*is_execution_authorized {
            return Err(crate::error::Failure::new(
                crate::error::E_UNADMITTED_REJECTED,
                "unadmitted or unauthorized .npkg response rejected fail-closed",
            ));
        }
        if *is_independent_kernel_verified && !*is_live_replayed {
            return Err(crate::error::Failure::new(
                crate::error::E_PROTOCOL,
                "inconsistent wire payload: independent_kernel_verified requires live_replayed",
            ));
        }
        if !is_strict_lowercase_hex64(npkg_blake3)
            || !is_strict_lowercase_hex64(artifact_blake3)
            || !is_strict_lowercase_hex64(exec_text_blake3)
            || !is_strict_lowercase_hex64(spec_id)
            || payload_cache_path.is_empty()
        {
            return Err(crate::error::Failure::new(
                crate::error::E_PROTOCOL,
                "admitted wire payload missing canonical 64-char lowercase hex digests or cache path",
            ));
        }
        Ok(VerifiedExecSession {
            is_authenticated: *is_authenticated,
            is_execution_authorized: *is_execution_authorized,
            is_live_replayed: *is_live_replayed,
            is_independent_kernel_verified: *is_independent_kernel_verified,
            is_cache_hit: *is_cache_hit,
            npkg_blake3: npkg_blake3.clone(),
            artifact_blake3: artifact_blake3.clone(),
            exec_text_blake3: exec_text_blake3.clone(),
            spec_id: spec_id.clone(),
            payload_cache_path: payload_cache_path.clone(),
        })
    }
}

/// Sealed, private-field JSON execution receipt emitted by `noble-exec --json`.
///
/// Intentionally implements ZERO `Deserialize`, ZERO `Default`, and ZERO `pub fn new()`.
/// Can ONLY be minted by [`ExecJsonReceipt::from_verified_session`] from a sealed
/// [`VerifiedExecSession`] witness. `admitted` is `true` strictly when live PCC replay
/// verified the package (`session.is_live_replayed()`); signed-only `StaticUnreplayed`
/// policy honestly reports `admitted: false` alongside `execution_authorized: true`.
///
/// ```compile_fail,E0451
/// # use noble_execd::rpc::protocol::ExecJsonReceipt;
/// let forged = ExecJsonReceipt {
///     schema: String::from("noble-exec-receipt/v1"),
///     admitted: true,
///     execution_authorized: true,
///     spec_verified: true,
///     independent_kernel_verified: true,
///     code_blake3: String::new(),
///     artifact_blake3: String::new(),
///     npkg_blake3: String::new(),
///     spec_id: String::new(),
///     return_value: 0,
///     elapsed_us: 0,
///     cache_hit: false,
///     receipt_blake3: String::new(),
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ExecJsonReceipt {
    schema: String,
    admitted: bool,
    execution_authorized: bool,
    spec_verified: bool,
    independent_kernel_verified: bool,
    code_blake3: String,
    artifact_blake3: String,
    npkg_blake3: String,
    spec_id: String,
    return_value: i64,
    elapsed_us: u64,
    cache_hit: bool,
    receipt_blake3: String,
}

impl ExecJsonReceipt {
    /// Mint a sealed execution receipt strictly from a [`VerifiedExecSession`] witness.
    pub fn from_verified_session(
        session: &VerifiedExecSession,
        require_spec_verified: bool,
        return_value: i64,
        elapsed_us: u64,
    ) -> Result<Self, crate::error::Failure> {
        let VerifiedExecSession {
            is_authenticated,
            is_execution_authorized,
            is_live_replayed,
            is_independent_kernel_verified,
            is_cache_hit,
            npkg_blake3,
            artifact_blake3,
            exec_text_blake3,
            spec_id,
            payload_cache_path: _,
        } = session;
        if !*is_authenticated || !*is_execution_authorized {
            return Err(crate::error::Failure::new(
                crate::error::E_UNADMITTED_REJECTED,
                "unadmitted or unauthorized session rejected fail-closed",
            ));
        }
        let spec_verified = *is_live_replayed;
        if require_spec_verified && !spec_verified {
            return Err(crate::error::Failure::new(
                crate::error::E_SPEC_UNVERIFIED,
                "execution requires live spec-verified replay (--require-spec-verified)",
            ));
        }
        let mut receipt = Self {
            schema: String::from(EXEC_JSON_RECEIPT_SCHEMA),
            admitted: *is_live_replayed,
            execution_authorized: *is_execution_authorized,
            spec_verified,
            independent_kernel_verified: *is_independent_kernel_verified,
            code_blake3: exec_text_blake3.clone(),
            artifact_blake3: artifact_blake3.clone(),
            npkg_blake3: npkg_blake3.clone(),
            spec_id: spec_id.clone(),
            return_value,
            elapsed_us,
            cache_hit: *is_cache_hit,
            receipt_blake3: String::new(),
        };
        receipt.receipt_blake3 = receipt.compute_digest();
        Ok(receipt)
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn execution_authorized(&self) -> bool {
        self.execution_authorized
    }

    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }

    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    pub const fn return_value(&self) -> i64 {
        self.return_value
    }

    pub const fn elapsed_us(&self) -> u64 {
        self.elapsed_us
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    pub fn compute_digest(&self) -> String {
        let Self {
            schema,
            admitted,
            execution_authorized,
            spec_verified,
            independent_kernel_verified,
            code_blake3,
            artifact_blake3,
            npkg_blake3,
            spec_id,
            return_value,
            elapsed_us,
            cache_hit,
            receipt_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(EXEC_JSON_RECEIPT_DIGEST_DOMAIN);
        for s in [
            schema.as_str(),
            code_blake3.as_str(),
            artifact_blake3.as_str(),
            npkg_blake3.as_str(),
            spec_id.as_str(),
        ] {
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        h.update(&[
            u8::from(*admitted),
            u8::from(*execution_authorized),
            u8::from(*spec_verified),
            u8::from(*independent_kernel_verified),
            u8::from(*cache_hit),
        ]);
        h.update(&return_value.to_le_bytes());
        h.update(&elapsed_us.to_le_bytes());
        String::from(h.finalize().to_hex().as_str())
    }

    pub fn verify_digest(&self) -> bool {
        self.receipt_blake3 == self.compute_digest()
    }
}

/// Wire DTO for `CacheStatus` queries.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CacheStatusPayload {
    pub schema: String,
    pub cache_dir: String,
    pub cached_entries: u64,
    pub verifications_total: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub denials_total: u64,
    pub exec_admissions_total: u64,
    pub library_admissions_total: u64,
    pub fsverity_mode: String,
    pub cache_verify_mode: String,
}

/// Wire DTO for `Health` queries.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HealthPayload {
    pub schema: String,
    pub status: String,
    pub pubkey_blake3: String,
    #[serde(rename = "require_replayed")]
    pub is_require_replayed: bool,
    pub fsverity_mode: String,
    pub cache_verify_mode: String,
}

/// Wire DTO for fail-closed denial responses.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeniedPayload {
    pub schema: String,
    pub error_code: String,
    pub message: String,
}

/// Closed RPC response enum (`deny_unknown_fields`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Response {
    Admitted(AdmitWirePayload),
    CacheStatus(CacheStatusPayload),
    Health(HealthPayload),
    Denied(DeniedPayload),
}

/// Construct a canonical fail-closed [`Response::Denied`] payload from a [`crate::error::Failure`].
pub fn denied_response(err: &crate::error::Failure) -> Response {
    Response::Denied(DeniedPayload {
        schema: crate::DAEMON_SCHEMA.to_string(),
        error_code: err.code().to_string(),
        message: err.message().to_string(),
    })
}

/// Pure `#![no_std]` encoder producing a 4-byte big-endian length-prefixed JSON frame.
pub fn encode_frame<T: serde::Serialize>(
    value: &T,
    max_bytes: u32,
) -> Result<Vec<u8>, crate::error::Failure> {
    let encoded = serde_json::to_vec(value).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("JSON serialization failed: {e}"),
        )
    })?;
    let len_u32 = u32::try_from(encoded.len()).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PROTOCOL, "frame length exceeds u32")
    })?;
    if len_u32 == 0 || len_u32 > max_bytes {
        return Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("frame length {len_u32} out of bounds [1..={max_bytes}]"),
        ));
    }
    let total_len = encoded.len().checked_add(4).ok_or_else(|| {
        crate::error::Failure::new(crate::error::E_PROTOCOL, "framed buffer length overflow")
    })?;
    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(&len_u32.to_be_bytes());
    out.extend_from_slice(&encoded);
    Ok(out)
}

/// Pure `#![no_std]` decoder for a single 4-byte big-endian length-prefixed JSON frame.
///
/// Enforces whole-input exhaustion (`frame_bytes.len() == 4 + frame_len`) and strict upper bound.
pub fn decode_frame<T: serde::de::DeserializeOwned>(
    frame_bytes: &[u8],
    max_bytes: u32,
) -> Result<T, crate::error::Failure> {
    let len_slice = frame_bytes.get(0..4).ok_or_else(|| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            "truncated frame header: expected 4-byte length prefix",
        )
    })?;
    let len_buf: [u8; 4] = [len_slice[0], len_slice[1], len_slice[2], len_slice[3]];
    let frame_len_u32 = u32::from_be_bytes(len_buf);
    if frame_len_u32 == 0 || frame_len_u32 > max_bytes {
        return Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("incoming frame length {frame_len_u32} out of bounds [1..={max_bytes}]"),
        ));
    }
    let frame_len = usize::try_from(frame_len_u32).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PROTOCOL, "frame length exceeds usize")
    })?;
    let expected_total = frame_len.checked_add(4).ok_or_else(|| {
        crate::error::Failure::new(crate::error::E_PROTOCOL, "frame length overflow")
    })?;
    if frame_bytes.len() != expected_total {
        return Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!(
                "frame byte count {} != expected {} (truncated or trailing bytes)",
                frame_bytes.len(),
                expected_total
            ),
        ));
    }
    let payload = &frame_bytes[4..expected_total];
    serde_json::from_slice(payload).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("invalid JSON RPC frame: {e}"),
        )
    })
}

/// Write a 4-byte big-endian length-prefixed JSON frame to `writer`.
#[cfg(feature = "posix-host")]
pub fn write_frame<W: std::io::Write, T: serde::Serialize>(
    writer: &mut W,
    value: &T,
    max_bytes: u32,
) -> Result<(), crate::error::Failure> {
    let framed = encode_frame(value, max_bytes)?;
    writer.write_all(&framed).map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed writing RPC frame: {e}"))
    })?;
    writer.flush().map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_IO,
            format!("failed flushing RPC frame: {e}"),
        )
    })?;
    Ok(())
}

/// Read a 4-byte big-endian length-prefixed JSON frame from `reader` with strict upper bound.
#[cfg(feature = "posix-host")]
pub fn read_frame<R: std::io::Read, T: serde::de::DeserializeOwned>(
    reader: &mut R,
    max_bytes: u32,
) -> Result<T, crate::error::Failure> {
    let mut len_buf = [0u8; 4];
    reader.read_exact(&mut len_buf).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("failed reading frame length: {e}"),
        )
    })?;
    let frame_len_u32 = u32::from_be_bytes(len_buf);
    if frame_len_u32 == 0 || frame_len_u32 > max_bytes {
        return Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("incoming frame length {frame_len_u32} out of bounds [1..={max_bytes}]"),
        ));
    }
    let frame_len = usize::try_from(frame_len_u32).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PROTOCOL, "frame length exceeds usize")
    })?;
    let mut payload = alloc::vec![0u8; frame_len];
    reader.read_exact(&mut payload).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("failed reading frame body: {e}"),
        )
    })?;
    serde_json::from_slice(&payload).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("invalid JSON RPC frame: {e}"),
        )
    })
}
