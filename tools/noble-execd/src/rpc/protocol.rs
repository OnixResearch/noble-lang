#![forbid(unsafe_code)]
//! Length-delimited JSON RPC wire framing and closed request/response enums for `noble-execd`.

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
    #[serde(rename = "verified")]
    pub is_verified: bool,
    #[serde(rename = "admitted")]
    pub is_admitted: bool,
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

/// Write a 4-byte big-endian length-prefixed JSON frame to `writer`.
pub fn write_frame<W: std::io::Write, T: serde::Serialize>(
    writer: &mut W,
    value: &T,
    max_bytes: u32,
) -> Result<(), crate::error::Failure> {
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
    writer.write_all(&len_u32.to_be_bytes()).map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed writing frame length: {e}"))
    })?;
    writer.write_all(&encoded).map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed writing frame payload: {e}"))
    })?;
    writer.flush().map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed flushing RPC frame: {e}"))
    })?;
    Ok(())
}

/// Read a 4-byte big-endian length-prefixed JSON frame from `reader` with strict upper bound.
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
    let mut payload = vec![0u8; frame_len];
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
