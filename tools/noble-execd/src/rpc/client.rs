#![forbid(unsafe_code)]
//! Thin Unix-domain-socket RPC client for `noble-exec` and `LibraryAdmit` consumers.

const CLIENT_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

/// Send a single length-delimited JSON RPC request to `noble-execd` and return the parsed response.
pub fn send_request(
    socket_path: &std::path::Path,
    request: &crate::rpc::protocol::Request,
) -> Result<crate::rpc::protocol::Response, crate::error::Failure> {
    let mut stream = std::os::unix::net::UnixStream::connect(socket_path).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_UNAVAILABLE,
            format!(
                "cannot reach noble-execd socket `{}`: {e}",
                socket_path.display()
            ),
        )
    })?;
    stream.set_read_timeout(Some(CLIENT_TIMEOUT)).map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed setting read timeout: {e}"))
    })?;
    stream.set_write_timeout(Some(CLIENT_TIMEOUT)).map_err(|e| {
        crate::error::Failure::new(crate::error::E_IO, format!("failed setting write timeout: {e}"))
    })?;
    crate::rpc::protocol::write_frame(
        &mut stream,
        request,
        crate::rpc::protocol::MAX_REQUEST_FRAME_BYTES,
    )?;
    crate::rpc::protocol::read_frame(
        &mut stream,
        crate::rpc::protocol::MAX_RESPONSE_FRAME_BYTES,
    )
}

/// Request `ExecAdmit` for `npkg_path` and fail closed on any denial or protocol mismatch.
pub fn request_exec_admit(
    socket_path: &std::path::Path,
    npkg_path: &std::path::Path,
) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
    let path_str = npkg_path.to_str().ok_or_else(|| {
        crate::error::Failure::new(crate::error::E_USAGE, "npkg path must be valid UTF-8")
    })?;
    let resp = send_request(
        socket_path,
        &crate::rpc::protocol::Request::ExecAdmit {
            npkg_path: path_str.to_string(),
        },
    )?;
    extract_admitted(resp)
}

/// Request `LibraryAdmit` for `npkg_path` (returns zero-copy `mmap` bounds + `symtab_json`).
pub fn request_library_admit(
    socket_path: &std::path::Path,
    npkg_path: &std::path::Path,
) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
    let path_str = npkg_path.to_str().ok_or_else(|| {
        crate::error::Failure::new(crate::error::E_USAGE, "npkg path must be valid UTF-8")
    })?;
    let resp = send_request(
        socket_path,
        &crate::rpc::protocol::Request::LibraryAdmit {
            npkg_path: path_str.to_string(),
        },
    )?;
    extract_admitted(resp)
}

/// Query daemon cache counters and active policy modes.
pub fn request_cache_status(
    socket_path: &std::path::Path,
) -> Result<crate::rpc::protocol::CacheStatusPayload, crate::error::Failure> {
    match send_request(socket_path, &crate::rpc::protocol::Request::CacheStatus)? {
        crate::rpc::protocol::Response::CacheStatus(payload) => Ok(payload),
        crate::rpc::protocol::Response::Denied(d) => {
            Err(crate::error::Failure::new(d.error_code, d.message))
        }
        other => Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("unexpected response to CacheStatus: {other:?}"),
        )),
    }
}

/// Query daemon health status and pinned LMS root pubkey digest.
pub fn request_health(
    socket_path: &std::path::Path,
) -> Result<crate::rpc::protocol::HealthPayload, crate::error::Failure> {
    match send_request(socket_path, &crate::rpc::protocol::Request::Health)? {
        crate::rpc::protocol::Response::Health(payload) => Ok(payload),
        crate::rpc::protocol::Response::Denied(d) => {
            Err(crate::error::Failure::new(d.error_code, d.message))
        }
        other => Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("unexpected response to Health: {other:?}"),
        )),
    }
}

fn extract_admitted(
    resp: crate::rpc::protocol::Response,
) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
    match resp {
        crate::rpc::protocol::Response::Admitted(payload) => {
            if payload.schema != crate::DAEMON_SCHEMA || !payload.is_authenticated
                || !payload.is_execution_authorized || payload.payload_cache_path.is_empty()
            {
                return Err(crate::error::Failure::new(
                    crate::error::E_PROTOCOL,
                    "daemon returned incomplete admission verdict",
                ));
            }
            Ok(payload)
        }
        crate::rpc::protocol::Response::Denied(d) => {
            Err(crate::error::Failure::new(d.error_code, d.message))
        }
        other => Err(crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("unexpected response to admission request: {other:?}"),
        )),
    }
}
