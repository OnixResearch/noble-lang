#![forbid(unsafe_code)]
//! Fail-closed JSON-RPC 2.0 MCP proxy transports (`stdio`, Unix domain socket, loopback HTTP/1.1).

use std::io::{BufReader, Read as _, Write as _};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde::{Deserialize, Serialize};

use crate::engine::{FirewallEngine, ValidatedMcpRequest};
use crate::error::{
    FirewallError, E_EXECD_DENIED, E_EXECD_PROTOCOL, E_IO, E_NON_LOOPBACK_BIND,
    E_PAYLOAD_TOO_LARGE, E_POLICY_UNVERIFIED, E_SYMLINK_REJECTED, E_TRANSPORT,
};
use crate::strict_json::parse_strict_json_object_bounded;

const EXECD_MAX_REQ_BYTES: u32 = 64 * 1024;
const EXECD_MAX_RESP_BYTES: u32 = 4 * 1024 * 1024;
const EXECD_TIMEOUT_SECS: u64 = 30;

const MAX_HTTP_HEADER_BYTES: usize = 16 * 1024;
const MAX_HTTP_HEADERS: usize = 64;
const MAX_HTTP_HEADER_LINE_BYTES: usize = 4096;
const MAX_OVERSIZED_DRAIN_BYTES: usize = 1024 * 1024;
const STREAM_IO_TIMEOUT_SECS: u64 = 30;

/// Persistent child-process MCP stdio upstream adapter.
pub struct ChildStdioUpstream {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    max_line_bytes: usize,
}

impl ChildStdioUpstream {
    pub fn spawn(
        program: &str,
        args: &[String],
        max_line_bytes: usize,
    ) -> Result<Self, FirewallError> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| {
                FirewallError::new(
                    E_TRANSPORT,
                    format!("failed spawning upstream MCP server `{program}`: {e}"),
                )
            })?;
        let stdin = child.stdin.take().ok_or_else(|| {
            FirewallError::new(E_TRANSPORT, "upstream MCP child missing stdin pipe")
        })?;
        let stdout = child.stdout.take().ok_or_else(|| {
            FirewallError::new(E_TRANSPORT, "upstream MCP child missing stdout pipe")
        })?;
        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            max_line_bytes,
        })
    }

    pub fn forward(&mut self, req: &ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError> {
        let line = serde_json::to_vec(&req.raw_object).map_err(|e| {
            FirewallError::new(E_TRANSPORT, format!("failed encoding upstream request: {e}"))
        })?;
        self.stdin.write_all(&line).map_err(|e| {
            FirewallError::new(E_IO, format!("failed writing to upstream stdin: {e}"))
        })?;
        self.stdin.write_all(b"\n").map_err(|e| {
            FirewallError::new(E_IO, format!("failed writing newline to upstream stdin: {e}"))
        })?;
        self.stdin.flush().map_err(|e| {
            FirewallError::new(E_IO, format!("failed flushing upstream stdin: {e}"))
        })?;
        read_bounded_line(&mut self.stdout, self.max_line_bytes)
    }
}

impl Drop for ChildStdioUpstream {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Read a single newline-delimited frame bounded strictly by `max_bytes` (never allocates unbounded).
/// When an oversized line is detected, drains the remainder of that line up to `\n` (bounded by
/// `MAX_OVERSIZED_DRAIN_BYTES`) so trailing bytes can never desync or smuggle a second frame.
pub fn read_bounded_line<R: std::io::BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Vec<u8>, FirewallError> {
    let cap = max_bytes.saturating_add(2);
    let mut out = Vec::with_capacity(cap.min(4096));
    let mut total: usize = 0;
    let mut oversized = false;
    let mut drained: usize = 0;
    loop {
        let buf = reader
            .fill_buf()
            .map_err(|e| FirewallError::new(E_IO, format!("line read error: {e}")))?;
        if buf.is_empty() {
            break;
        }
        if let Some(nl_pos) = buf.iter().position(|&b| b == b'\n') {
            if oversized {
                reader.consume(nl_pos.saturating_add(1));
                return Err(FirewallError::new(
                    E_PAYLOAD_TOO_LARGE,
                    format!("line frame exceeds max {max_bytes} B"),
                ));
            }
            let chunk = &buf[..nl_pos];
            let next_total = total.saturating_add(chunk.len());
            if next_total > max_bytes {
                reader.consume(nl_pos.saturating_add(1));
                return Err(FirewallError::new(
                    E_PAYLOAD_TOO_LARGE,
                    format!("line frame exceeds max {max_bytes} B"),
                ));
            }
            out.extend_from_slice(chunk);
            reader.consume(nl_pos.saturating_add(1));
            break;
        }
        let len = buf.len();
        if oversized {
            reader.consume(len);
            drained = drained.saturating_add(len);
            if drained > MAX_OVERSIZED_DRAIN_BYTES {
                return Err(FirewallError::new(
                    E_TRANSPORT,
                    "oversized line exceeded bounded drain cap without newline",
                ));
            }
            continue;
        }
        let next_total = total.saturating_add(len);
        if next_total > max_bytes {
            oversized = true;
            drained = len;
            out.clear();
            reader.consume(len);
            continue;
        }
        out.extend_from_slice(buf);
        total = next_total;
        reader.consume(len);
    }
    if oversized {
        return Err(FirewallError::new(
            E_PAYLOAD_TOO_LARGE,
            format!("line frame exceeds max {max_bytes} B"),
        ));
    }
    if out.last() == Some(&b'\r') {
        out.pop();
    }
    Ok(out)
}

/// Serve line-delimited JSON-RPC 2.0 MCP traffic over any `BufRead`/`Write` pair (`stdio` mode).
pub fn serve_stdio_loop<R, W, F>(
    engine: &mut FirewallEngine,
    mut input: R,
    mut output: W,
    mut upstream: F,
) -> Result<usize, FirewallError>
where
    R: std::io::BufRead,
    W: std::io::Write,
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    let max_line = engine.bundle().policy().max_payload_bytes().saturating_add(64);
    let mut processed: usize = 0;
    loop {
        let raw_line = match read_bounded_line(&mut input, max_line) {
            Ok(line) if line.is_empty() => break,
            Ok(line) => line,
            Err(err) if err.code() == E_PAYLOAD_TOO_LARGE => {
                // Feed an oversized sentinel slice to the engine so the denial is audited!
                let oversized = vec![b' '; engine.bundle().policy().max_payload_bytes().saturating_add(1)];
                let turn = engine.proxy_single_request(&oversized, |req| upstream(req))?;
                output
                    .write_all(&turn.response_json_bytes)
                    .map_err(|e| FirewallError::new(E_IO, format!("stdout write failed: {e}")))?;
                output
                    .write_all(b"\n")
                    .map_err(|e| FirewallError::new(E_IO, format!("stdout newline failed: {e}")))?;
                output
                    .flush()
                    .map_err(|e| FirewallError::new(E_IO, format!("stdout flush failed: {e}")))?;
                processed = processed.saturating_add(1);
                continue;
            }
            Err(err) => return Err(err),
        };
        let turn = engine.proxy_single_request(&raw_line, |req| upstream(req))?;
        output
            .write_all(&turn.response_json_bytes)
            .map_err(|e| FirewallError::new(E_IO, format!("stdout write failed: {e}")))?;
        output
            .write_all(b"\n")
            .map_err(|e| FirewallError::new(E_IO, format!("stdout newline failed: {e}")))?;
        output
            .flush()
            .map_err(|e| FirewallError::new(E_IO, format!("stdout flush failed: {e}")))?;
        processed = processed.saturating_add(1);
    }
    Ok(processed)
}

/// Bind a Unix domain socket with restrictive `0o600` permissions and serve up to `max_requests`
/// newline-delimited JSON-RPC 2.0 requests (`None` = serve indefinitely).
pub fn serve_unix_socket<F>(
    engine: &mut FirewallEngine,
    socket_path: &Path,
    max_requests: Option<usize>,
    mut upstream: F,
) -> Result<usize, FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    match std::fs::symlink_metadata(socket_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(FirewallError::new(
                    E_SYMLINK_REJECTED,
                    format!(
                        "refusing to unlink symlink at Unix socket path `{}`",
                        socket_path.display()
                    ),
                ));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::FileTypeExt as _;
                if !meta.file_type().is_socket() {
                    return Err(FirewallError::new(
                        E_TRANSPORT,
                        format!(
                            "refusing to unlink non-socket path `{}`",
                            socket_path.display()
                        ),
                    ));
                }
            }
            std::fs::remove_file(socket_path).map_err(|e| {
                FirewallError::new(
                    E_TRANSPORT,
                    format!("cannot remove stale socket `{}`: {e}", socket_path.display()),
                )
            })?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(FirewallError::new(
                E_TRANSPORT,
                format!("cannot stat socket path `{}`: {e}", socket_path.display()),
            ));
        }
    }
    let listener = UnixListener::bind(socket_path).map_err(|e| {
        FirewallError::new(
            E_TRANSPORT,
            format!("cannot bind Unix socket `{}`: {e}", socket_path.display()),
        )
    })?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::set_permissions(socket_path, std::fs::Permissions::from_mode(0o600)).map_err(
            |e| {
                FirewallError::new(
                    E_TRANSPORT,
                    format!(
                        "cannot chmod 0600 on Unix socket `{}`: {e}",
                        socket_path.display()
                    ),
                )
            },
        )?;
    }

    let mut handled: usize = 0;
    for conn in listener.incoming() {
        let stream = match conn {
            Ok(s) => s,
            Err(_) => continue,
        };
        if let Err(err) = handle_unix_connection(engine, stream, &mut upstream) {
            if !matches!(err.code(), E_IO | E_PAYLOAD_TOO_LARGE | E_TRANSPORT) {
                return Err(err);
            }
            // Per-connection I/O or framing error from hostile/disconnected peer:
            // fail closed on this connection without crashing the accept loop.
        }
        handled = handled.saturating_add(1);
        if let Some(limit) = max_requests {
            if handled >= limit {
                break;
            }
        }
    }
    Ok(handled)
}

fn handle_unix_connection<F>(
    engine: &mut FirewallEngine,
    mut stream: UnixStream,
    upstream: &mut F,
) -> Result<(), FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    let timeout = std::time::Duration::from_secs(STREAM_IO_TIMEOUT_SECS);
    stream
        .set_read_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("Unix set_read_timeout failed: {e}")))?;
    stream
        .set_write_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("Unix set_write_timeout failed: {e}")))?;
    let cloned = stream
        .try_clone()
        .map_err(|e| FirewallError::new(E_IO, format!("UnixStream clone failed: {e}")))?;
    let mut reader = BufReader::new(cloned);
    let max_line = engine.bundle().policy().max_payload_bytes().saturating_add(64);
    let raw = read_bounded_line(&mut reader, max_line)?;
    if raw.is_empty() {
        return Ok(());
    }
    let turn = engine.proxy_single_request(&raw, |req| upstream(req))?;
    stream
        .write_all(&turn.response_json_bytes)
        .map_err(|e| FirewallError::new(E_IO, format!("Unix write failed: {e}")))?;
    stream
        .write_all(b"\n")
        .map_err(|e| FirewallError::new(E_IO, format!("Unix newline write failed: {e}")))?;
    stream
        .flush()
        .map_err(|e| FirewallError::new(E_IO, format!("Unix flush failed: {e}")))?;
    Ok(())
}

/// Bind a loopback-ONLY (`127.0.0.1` / `::1`) HTTP/1.1 MCP proxy (`POST /mcp`, `GET /health`).
/// Refuses non-loopback bind addresses fail-closed!
pub fn bind_loopback_http(addr: SocketAddr) -> Result<TcpListener, FirewallError> {
    if !addr.ip().is_loopback() {
        return Err(FirewallError::new(
            E_NON_LOOPBACK_BIND,
            format!("refusing non-loopback bind address `{addr}`; use 127.0.0.1 or [::1]"),
        ));
    }
    TcpListener::bind(addr).map_err(|e| {
        FirewallError::new(
            E_TRANSPORT,
            format!("cannot bind loopback HTTP listener `{addr}`: {e}"),
        )
    })
}

/// Serve up to `max_requests` HTTP/1.1 turns on a bound loopback [`TcpListener`].
pub fn serve_loopback_http<F>(
    engine: &mut FirewallEngine,
    listener: &TcpListener,
    max_requests: Option<usize>,
    upstream: F,
) -> Result<usize, FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    serve_loopback_http_with_auth(engine, listener, max_requests, None, upstream)
}

/// Serve up to `max_requests` HTTP/1.1 turns on a bound loopback [`TcpListener`] with optional
/// constant-time `Authorization: Bearer <token>` enforcement on `POST /mcp`.
pub fn serve_loopback_http_with_auth<F>(
    engine: &mut FirewallEngine,
    listener: &TcpListener,
    max_requests: Option<usize>,
    bearer_token: Option<&str>,
    mut upstream: F,
) -> Result<usize, FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    let mut handled: usize = 0;
    for conn in listener.incoming() {
        let stream = conn
            .map_err(|e| FirewallError::new(E_TRANSPORT, format!("HTTP accept failed: {e}")))?;
        match handle_http_connection(engine, stream, bearer_token, &mut upstream) {
            Ok(()) => {}
            Err(err) if err.code() == E_IO => {
                // Hostile or prematurely disconnected HTTP peer; fail-closed on this connection
                // without crashing the server loop.
            }
            Err(err) => return Err(err),
        }
        handled = handled.saturating_add(1);
        if let Some(limit) = max_requests {
            if handled >= limit {
                break;
            }
        }
    }
    Ok(handled)
}

fn is_valid_loopback_host(host: &str) -> bool {
    noble_pcc_core::firewall_http_core::is_valid_loopback_host_bytes(host.as_bytes())
}

fn is_allowed_loopback_origin(origin: &str) -> bool {
    noble_pcc_core::firewall_http_core::is_allowed_loopback_origin_bytes(origin.as_bytes())
}

fn is_json_content_type(ct: &str) -> bool {
    let media_type = ct.split(';').next().unwrap_or("").trim();
    media_type.eq_ignore_ascii_case("application/json")
}

fn ct_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn handle_http_connection<F>(
    engine: &mut FirewallEngine,
    mut stream: TcpStream,
    bearer_token: Option<&str>,
    upstream: &mut F,
) -> Result<(), FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    let timeout = std::time::Duration::from_secs(STREAM_IO_TIMEOUT_SECS);
    stream
        .set_read_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("HTTP set_read_timeout failed: {e}")))?;
    stream
        .set_write_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("HTTP set_write_timeout failed: {e}")))?;

    let cloned = stream
        .try_clone()
        .map_err(|e| FirewallError::new(E_IO, format!("TcpStream clone failed: {e}")))?;
    let mut reader = BufReader::new(cloned);

    let request_line = match read_bounded_line(&mut reader, 2048) {
        Ok(line) if !line.is_empty() => line,
        Ok(_) => {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"empty request line"}"#,
            );
        }
        Err(err) if err.code() == E_PAYLOAD_TOO_LARGE => {
            return write_http_response(
                &mut stream,
                "414 URI Too Long",
                br#"{"error":"request line too long"}"#,
            );
        }
        Err(_) => {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"malformed request line"}"#,
            );
        }
    };
    let Ok(req_str) = std::str::from_utf8(&request_line) else {
        return write_http_response(
            &mut stream,
            "400 Bad Request",
            br#"{"error":"non-utf8 request line"}"#,
        );
    };
    let parsed_rl = match noble_pcc_core::firewall_http_core::parse_http11_request_line(
        req_str.as_bytes(),
    ) {
        Ok(rl) => rl,
        Err(noble_pcc_core::firewall_http_core::HttpCoreError::ControlCharForbidden) => {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"control char in request line"}"#,
            );
        }
        Err(_) => {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"strict HTTP/1.1 request line required"}"#,
            );
        }
    };
    let http_method = &req_str[..parsed_rl.method_end];
    let http_path = &req_str[parsed_rl.path_start..parsed_rl.path_end];

    let mut seen_headers = noble_pcc_core::firewall_http_core::new_security_header_seen();
    let mut content_length: Option<usize> = None;
    let mut host_header: Option<String> = None;
    let mut origin_header: Option<String> = None;
    let mut sec_fetch_site: Option<String> = None;
    let mut content_type: Option<String> = None;
    let mut auth_header: Option<String> = None;
    let mut header_bytes: usize = request_line.len();
    let mut header_count: usize = 0;
    loop {
        let hdr_line = match read_bounded_line(&mut reader, MAX_HTTP_HEADER_LINE_BYTES) {
            Ok(line) => line,
            Err(err) if err.code() == E_PAYLOAD_TOO_LARGE => {
                return write_http_response(
                    &mut stream,
                    "431 Request Header Fields Too Large",
                    br#"{"error":"header line too large"}"#,
                );
            }
            Err(_) => {
                return write_http_response(
                    &mut stream,
                    "400 Bad Request",
                    br#"{"error":"malformed header stream"}"#,
                );
            }
        };
        if hdr_line.is_empty() {
            break;
        }
        header_count = header_count.saturating_add(1);
        header_bytes = header_bytes.saturating_add(hdr_line.len());
        if header_count > MAX_HTTP_HEADERS || header_bytes > MAX_HTTP_HEADER_BYTES {
            return write_http_response(
                &mut stream,
                "431 Request Header Fields Too Large",
                br#"{"error":"headers too large"}"#,
            );
        }
        let Ok(line_str) = std::str::from_utf8(&hdr_line) else {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"non-utf8 header"}"#,
            );
        };
        let parsed_hdr = match noble_pcc_core::firewall_http_core::parse_and_record_http_header(
            line_str.as_bytes(),
            &mut seen_headers,
        ) {
            Ok(h) => h,
            Err(err) => {
                let err_body: &[u8] = match err {
                    noble_pcc_core::firewall_http_core::HttpCoreError::ControlCharForbidden => {
                        br#"{"error":"control char in header"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::ObsFoldForbidden => {
                        br#"{"error":"obs-fold header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::MissingColon => {
                        br#"{"error":"header missing colon"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::InvalidHeaderName => {
                        br#"{"error":"invalid header field name"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::TransferEncodingForbidden => {
                        br#"{"error":"Transfer-Encoding forbidden (anti-smuggling)"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateContentLength => {
                        br#"{"error":"duplicate Content-Length header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateHost => {
                        br#"{"error":"duplicate Host header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateOrigin => {
                        br#"{"error":"duplicate Origin header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateSecFetchSite => {
                        br#"{"error":"duplicate Sec-Fetch-Site header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateContentType => {
                        br#"{"error":"duplicate Content-Type header forbidden"}"#
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::DuplicateAuthorization => {
                        br#"{"error":"duplicate Authorization header forbidden"}"#
                    }
                    _ => br#"{"error":"malformed HTTP header"}"#,
                };
                return write_http_response(&mut stream, "400 Bad Request", err_body);
            }
        };
        let val = &line_str[parsed_hdr.val_start..parsed_hdr.val_end];
        match parsed_hdr.kind {
            noble_pcc_core::firewall_http_core::HttpHeaderKind::ContentLength => {
                let parsed_cl_u64 = match noble_pcc_core::firewall_http_core::parse_strict_content_length_bytes(
                    val.as_bytes(),
                ) {
                    Ok(v) => v,
                    Err(noble_pcc_core::firewall_http_core::HttpCoreError::ContentLengthOverflow) => {
                        return write_http_response(
                            &mut stream,
                            "400 Bad Request",
                            br#"{"error":"Content-Length overflow"}"#,
                        );
                    }
                    Err(_) => {
                        return write_http_response(
                            &mut stream,
                            "400 Bad Request",
                            br#"{"error":"invalid Content-Length header"}"#,
                        );
                    }
                };
                let Ok(parsed_cl) = usize::try_from(parsed_cl_u64) else {
                    return write_http_response(
                        &mut stream,
                        "400 Bad Request",
                        br#"{"error":"Content-Length overflow"}"#,
                    );
                };
                content_length = Some(parsed_cl);
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::Host => {
                host_header = Some(val.to_string());
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::Origin => {
                origin_header = Some(val.to_string());
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::SecFetchSite => {
                sec_fetch_site = Some(val.to_string());
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::ContentType => {
                content_type = Some(val.to_string());
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::Authorization => {
                auth_header = Some(val.to_string());
            }
            noble_pcc_core::firewall_http_core::HttpHeaderKind::TransferEncoding
            | noble_pcc_core::firewall_http_core::HttpHeaderKind::Other => {}
        }
    }

    // DNS-rebinding & CSRF defenses on loopback HTTP/1.1:
    let Some(host_val) = host_header.as_deref() else {
        return write_http_response(
            &mut stream,
            "400 Bad Request",
            br#"{"error":"Host header required"}"#,
        );
    };
    if !is_valid_loopback_host(host_val) {
        return write_http_response(
            &mut stream,
            "403 Forbidden",
            br#"{"error":"non-loopback Host header refused (anti-DNS-rebinding)"}"#,
        );
    }
    if let Some(origin_val) = origin_header.as_deref() {
        if !is_allowed_loopback_origin(origin_val) {
            return write_http_response(
                &mut stream,
                "403 Forbidden",
                br#"{"error":"cross-origin Origin header refused"}"#,
            );
        }
    }
    if let Some(sfs) = sec_fetch_site.as_deref() {
        if sfs.eq_ignore_ascii_case("cross-site") {
            return write_http_response(
                &mut stream,
                "403 Forbidden",
                br#"{"error":"Sec-Fetch-Site: cross-site refused"}"#,
            );
        }
    }

    let content_length_val = content_length.unwrap_or(0);
    if http_method == "GET" && http_path == "/health" {
        if content_length_val > 0 {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"GET /health must not carry a request body"}"#,
            );
        }
        let health = serde_json::json!({
            "schema": "noble-agent-firewall-health/v1",
            "status": "ok",
            "auth_mode": engine.bundle().auth_mode(),
            "npkg_blake3": engine.bundle().npkg_blake3(),
            "policy_blake3": engine.bundle().policy_blake3(),
            "audit_head_blake3": engine.audit_head_blake3(),
            "audit_entries": engine.audit_entries().len(),
        });
        let body = serde_json::to_vec(&health)
            .map_err(|e| FirewallError::new(E_TRANSPORT, format!("health encode failed: {e}")))?;
        write_http_response(&mut stream, "200 OK", &body)?;
        return Ok(());
    }

    if http_method != "POST" || http_path != "/mcp" {
        write_http_response(&mut stream, "404 Not Found", br#"{"error":"use POST /mcp or GET /health"}"#)?;
        return Ok(());
    }

    if !content_type.as_deref().is_some_and(is_json_content_type) {
        return write_http_response(
            &mut stream,
            "415 Unsupported Media Type",
            br#"{"error":"POST /mcp requires Content-Type: application/json"}"#,
        );
    }

    if let Some(expected_token) = bearer_token {
        let provided = auth_header.as_deref().and_then(extract_bearer_token);
        if !provided.is_some_and(|tok| ct_bytes_eq(tok.as_bytes(), expected_token.as_bytes())) {
            return write_http_response(
                &mut stream,
                "401 Unauthorized",
                br#"{"error":"missing or invalid Bearer authorization token"}"#,
            );
        }
    }

    let max_payload = engine.bundle().policy().max_payload_bytes();
    if content_length_val > max_payload {
        let oversized = vec![b' '; max_payload.saturating_add(1)];
        let turn = engine.proxy_single_request(&oversized, |req| upstream(req))?;
        write_http_response(&mut stream, "413 Payload Too Large", &turn.response_json_bytes)?;
        return Ok(());
    }

    let mut body = vec![0u8; content_length_val];
    if content_length_val > 0 && reader.read_exact(&mut body).is_err() {
        return write_http_response(
            &mut stream,
            "400 Bad Request",
            br#"{"error":"truncated HTTP request body"}"#,
        );
    }
    let turn = engine.proxy_single_request(&body, |req| upstream(req))?;
    write_http_response(&mut stream, "200 OK", &turn.response_json_bytes)?;
    Ok(())
}

fn extract_bearer_token(header: &str) -> Option<&str> {
    let start = noble_pcc_core::firewall_http_core::extract_bearer_token_start(header.as_bytes())?;
    header.get(start..)
}

fn write_http_response(
    stream: &mut TcpStream,
    status: &str,
    body: &[u8],
) -> Result<(), FirewallError> {
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    stream
        .write_all(header.as_bytes())
        .map_err(|e| FirewallError::new(E_IO, format!("HTTP header write failed: {e}")))?;
    stream
        .write_all(body)
        .map_err(|e| FirewallError::new(E_IO, format!("HTTP body write failed: {e}")))?;
    stream
        .flush()
        .map_err(|e| FirewallError::new(E_IO, format!("HTTP flush failed: {e}")))?;
    Ok(())
}

/// Verified `.npkg` metadata fields returned by a `noble-execd` Unix-socket `LibraryAdmit` RPC.
pub(crate) struct ExecdAdmittedFields {
    pub(crate) npkg_blake3: String,
    pub(crate) header_blake3: String,
    pub(crate) spec_id: String,
    pub(crate) contract_id: String,
    pub(crate) abi_id: String,
    pub(crate) artifact_blake3: String,
    pub(crate) verified_symbols: Vec<String>,
}

#[derive(Serialize)]
#[serde(tag = "action", rename_all = "snake_case")]
enum ExecdRequest {
    LibraryAdmit { npkg_path: String },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdSymbolEntry {
    name: String,
    #[serde(rename = "offset")]
    _offset: u32,
    #[serde(rename = "size")]
    _size: u32,
    #[serde(rename = "stack_bound")]
    _stack_bound: u32,
    #[serde(rename = "isa")]
    _isa: String,
    #[serde(rename = "vaddr")]
    _vaddr: u64,
    #[serde(rename = "slice_blake3")]
    _slice_blake3: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdAdmitPayload {
    schema: String,
    #[serde(rename = "authenticated")]
    is_authenticated: bool,
    #[serde(rename = "execution_authorized")]
    is_execution_authorized: bool,
    #[serde(rename = "live_replayed")]
    _is_live_replayed: bool,
    #[serde(rename = "independent_kernel_verified")]
    _is_independent_kernel_verified: bool,
    #[serde(rename = "cache_hit")]
    _is_cache_hit: bool,
    #[serde(rename = "fsverity_enabled")]
    _is_fsverity_enabled: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    #[serde(rename = "exec_text_off")]
    _exec_text_off: u64,
    #[serde(rename = "exec_text_len")]
    _exec_text_len: u64,
    #[serde(rename = "exec_text_blake3")]
    _exec_text_blake3: String,
    payload_cache_path: String,
    #[serde(rename = "executable_entry_vaddr")]
    _executable_entry_vaddr: Option<u64>,
    #[serde(rename = "symtab_json")]
    _symtab_json: String,
    symbols: Vec<ExecdSymbolEntry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdDeniedPayload {
    #[serde(rename = "schema")]
    _schema: String,
    error_code: String,
    message: String,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ExecdResponse {
    Admitted(ExecdAdmitPayload),
    Denied(ExecdDeniedPayload),
}

pub(crate) fn request_execd_library_admit(
    socket_path: &Path,
    npkg_path: &Path,
    expected_npkg_blake3_hex: Option<&str>,
) -> Result<ExecdAdmittedFields, FirewallError> {
    let path_str = npkg_path.to_str().ok_or_else(|| {
        FirewallError::new(
            E_POLICY_UNVERIFIED,
            "npkg_path must be valid UTF-8 for noble-execd",
        )
    })?;
    let mut stream = UnixStream::connect(socket_path).map_err(|e| {
        FirewallError::new(
            E_EXECD_DENIED,
            format!(
                "cannot connect to noble-execd socket `{}`: {e}",
                socket_path.display()
            ),
        )
    })?;
    let timeout = std::time::Duration::from_secs(EXECD_TIMEOUT_SECS);
    stream
        .set_read_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("failed setting socket read timeout: {e}")))?;
    stream
        .set_write_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("failed setting socket write timeout: {e}")))?;

    let req = ExecdRequest::LibraryAdmit {
        npkg_path: path_str.to_string(),
    };
    let req_bytes = serde_json::to_vec(&req)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("RPC encode failed: {e}")))?;
    let req_len = u32::try_from(req_bytes.len())
        .map_err(|_| FirewallError::new(E_EXECD_PROTOCOL, "RPC request length exceeds u32"))?;
    if req_len == 0 || req_len > EXECD_MAX_REQ_BYTES {
        return Err(FirewallError::new(
            E_EXECD_PROTOCOL,
            format!("RPC request length {req_len} out of bounds"),
        ));
    }
    stream
        .write_all(&req_len.to_be_bytes())
        .map_err(|e| FirewallError::new(E_IO, format!("failed writing RPC length: {e}")))?;
    stream
        .write_all(&req_bytes)
        .map_err(|e| FirewallError::new(E_IO, format!("failed writing RPC body: {e}")))?;
    stream
        .flush()
        .map_err(|e| FirewallError::new(E_IO, format!("failed flushing RPC request: {e}")))?;

    let mut len_buf = [0u8; 4];
    stream.read_exact(&mut len_buf).map_err(|e| {
        FirewallError::new(E_EXECD_PROTOCOL, format!("failed reading RPC reply len: {e}"))
    })?;
    let resp_len_u32 = u32::from_be_bytes(len_buf);
    if resp_len_u32 == 0 || resp_len_u32 > EXECD_MAX_RESP_BYTES {
        return Err(FirewallError::new(
            E_EXECD_PROTOCOL,
            format!("RPC response length {resp_len_u32} out of bounds"),
        ));
    }
    let resp_len = usize::try_from(resp_len_u32)
        .map_err(|_| FirewallError::new(E_EXECD_PROTOCOL, "RPC response length exceeds usize"))?;
    let mut resp_buf = vec![0u8; resp_len];
    stream.read_exact(&mut resp_buf).map_err(|e| {
        FirewallError::new(E_EXECD_PROTOCOL, format!("failed reading RPC reply body: {e}"))
    })?;

    let strict_resp = parse_strict_json_object_bounded(&resp_buf, resp_len, 16).map_err(|e| {
        FirewallError::new(
            E_EXECD_PROTOCOL,
            format!("invalid noble-execd RPC JSON: {}", e.message()),
        )
    })?;
    let resp: ExecdResponse = serde_json::from_value(strict_resp).map_err(|e| {
        FirewallError::new(E_EXECD_PROTOCOL, format!("invalid noble-execd RPC JSON: {e}"))
    })?;

    match resp {
        ExecdResponse::Denied(d) => Err(FirewallError::new(
            E_EXECD_DENIED,
            format!("noble-execd denied .npkg ({}): {}", d.error_code, d.message),
        )),
        ExecdResponse::Admitted(payload) => {
            if !payload.is_execution_authorized
                || !payload.is_authenticated
                || payload.payload_cache_path.is_empty()
                || payload.schema != "noble-execd-rpc/v2"
            {
                return Err(FirewallError::new(
                    E_EXECD_DENIED,
                    "noble-execd returned incomplete or unverified LibraryAdmit verdict",
                ));
            }
            if let Some(expected_hex) = expected_npkg_blake3_hex {
                if payload.npkg_blake3 != expected_hex {
                    return Err(FirewallError::new(
                        E_EXECD_DENIED,
                        format!(
                            "noble-execd npkg_blake3 `{}` != pinned `{expected_hex}`",
                            payload.npkg_blake3
                        ),
                    ));
                }
            }
            let mut verified_symbols = Vec::with_capacity(payload.symbols.len());
            for s in payload.symbols {
                verified_symbols.push(s.name);
            }
            Ok(ExecdAdmittedFields {
                npkg_blake3: payload.npkg_blake3,
                header_blake3: payload.header_blake3,
                spec_id: payload.spec_id,
                contract_id: payload.contract_id,
                abi_id: payload.abi_id,
                artifact_blake3: payload.artifact_blake3,
                verified_symbols,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};

    #[test]
    fn extract_bearer_token_is_ascii_case_insensitive_per_rfc9110() {
        assert_eq!(extract_bearer_token("Bearer secret-123"), Some("secret-123"));
        assert_eq!(extract_bearer_token("bearer secret-123"), Some("secret-123"));
        assert_eq!(extract_bearer_token("BEARER secret-123"), Some("secret-123"));
        assert_eq!(extract_bearer_token("BeArEr secret-123"), Some("secret-123"));
        assert_eq!(extract_bearer_token("Basic secret-123"), None);
        assert_eq!(extract_bearer_token("Bearer\tsecret-123"), None);
        assert_eq!(extract_bearer_token("Bearer"), None);
    }

    fn send_raw_http_to_server(
        raw_req: &str,
        bearer_token: Option<&str>,
    ) -> String {
        use crate::engine::FirewallEngine;
        use crate::policy::{
            authenticate_policy_bundle_bytes, parse_firewall_policy_json, PolicyAuthMode,
        };

        let policy_json = serde_json::json!({
            "schema": "noble-agent-firewall-policy/v1",
            "policy_name": "transport-unit",
            "max_payload_bytes": 4096,
            "max_json_depth": 8,
            "allowed_methods": ["ping"],
            "allowed_tools": [],
            "blocked_ingress_patterns": [],
            "extra_blocked_egress_substrings": [],
            "block_host_paths": true,
            "require_expected_symbol": "mcp_gatekeeper"
        });
        let policy = parse_firewall_policy_json(
            serde_json::to_vec(&policy_json).expect("json").as_slice(),
        )
        .expect("policy");

        let (npkg, _hdr_b3, spec_id, _cid, _aid, artifact_b3, exec_b3) =
            crate::policy::build_test_minimal_npkg(br#"{"schema":"npkg-metadata/v1"}"#);

        let bundle = authenticate_policy_bundle_bytes(
            &npkg,
            policy,
            &PolicyAuthMode::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(artifact_b3),
            },
        )
        .expect("auth bundle");
        let mut engine = FirewallEngine::new(bundle, None, 64);

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("addr");
        let req_owned = raw_req.to_string();
        let client_thr = std::thread::spawn(move || {
            let mut s = TcpStream::connect(addr).expect("connect");
            s.write_all(req_owned.as_bytes()).expect("write req");
            s.flush().expect("flush");
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            resp
        });

        let (stream, _) = listener.accept().expect("accept");
        handle_http_connection(&mut engine, stream, bearer_token, &mut |_req| {
            Ok(br#"{"jsonrpc":"2.0","id":1,"result":{"ok":true}}"#.to_vec())
        })
        .expect("handle http");
        client_thr.join().expect("join client")
    }

    #[test]
    fn duplicate_security_headers_return_http_400_and_case_insensitive_bearer_succeeds() {
        // 1. Dual-Origin CSRF smuggling attempt -> 400 Bad Request
        let dup_origin = "GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nOrigin: https://evil.example\r\nOrigin: http://127.0.0.1\r\n\r\n";
        let resp = send_raw_http_to_server(dup_origin, None);
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "duplicate Origin header MUST return 400, got: {resp}"
        );

        // 2. Dual Sec-Fetch-Site CSRF smuggling attempt -> 400 Bad Request
        let dup_sfs = "GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nSec-Fetch-Site: cross-site\r\nSec-Fetch-Site: same-origin\r\n\r\n";
        let resp = send_raw_http_to_server(dup_sfs, None);
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "duplicate Sec-Fetch-Site header MUST return 400, got: {resp}"
        );

        // 3. Dual Content-Type -> 400 Bad Request
        let body = r#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#;
        let dup_ct = format!(
            "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: text/plain\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        );
        let resp = send_raw_http_to_server(&dup_ct, None);
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "duplicate Content-Type header MUST return 400, got: {resp}"
        );

        // 4. Dual Authorization -> 400 Bad Request
        let dup_auth = format!(
            "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nAuthorization: Bearer wrong\r\nAuthorization: Bearer tok123\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        );
        let resp = send_raw_http_to_server(&dup_auth, Some("tok123"));
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "duplicate Authorization header MUST return 400, got: {resp}"
        );

        // 5. RFC 9110 case-insensitive `BEARER` auth scheme -> 200 OK
        let upper_bearer = format!(
            "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nAuthorization: BEARER tok123\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        );
        let resp = send_raw_http_to_server(&upper_bearer, Some("tok123"));
        assert!(
            resp.starts_with("HTTP/1.1 200 OK\r\n"),
            "case-insensitive BEARER auth scheme MUST succeed, got: {resp}"
        );

        // 6. Duplicate Host header -> 400 Bad Request (Verus firewall_http_core)
        let dup_host = "GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nHost: localhost\r\n\r\n";
        let resp = send_raw_http_to_server(dup_host, None);
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "duplicate Host header MUST return 400, got: {resp}"
        );

        // 7. DNS-rebinding Host: evil.example -> 403 Forbidden
        let rebind_host = "GET /health HTTP/1.1\r\nHost: evil.example\r\n\r\n";
        let resp = send_raw_http_to_server(rebind_host, None);
        assert!(
            resp.starts_with("HTTP/1.1 403 Forbidden\r\n"),
            "DNS-rebinding Host MUST return 403, got: {resp}"
        );

        // 8. Transfer-Encoding smuggling -> 400 Bad Request
        let te_smuggle = "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nTransfer-Encoding: chunked\r\n\r\n";
        let resp = send_raw_http_to_server(te_smuggle, None);
        assert!(
            resp.starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "Transfer-Encoding MUST return 400, got: {resp}"
        );
    }
}
