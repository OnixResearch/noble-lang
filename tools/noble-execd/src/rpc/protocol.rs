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
        crate::error::Failure::new(crate::error::E_IO, format!("failed flushing RPC frame: {e}"))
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

