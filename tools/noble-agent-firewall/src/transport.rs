#![forbid(unsafe_code)]
//! Fail-closed JSON-RPC 2.0 MCP proxy transports (`stdio`, Unix domain socket, loopback HTTP/1.1).

use std::io::{BufReader, Read as _, Write as _};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use crate::engine::{FirewallEngine, ValidatedMcpRequest};
use crate::error::{
    FirewallError, E_IO, E_NON_LOOPBACK_BIND, E_PAYLOAD_TOO_LARGE, E_SYMLINK_REJECTED, E_TRANSPORT,
};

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
        let stream = conn.map_err(|e| {
            FirewallError::new(E_TRANSPORT, format!("Unix accept failed: {e}"))
        })?;
        handle_unix_connection(engine, stream, &mut upstream)?;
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
    mut upstream: F,
) -> Result<usize, FirewallError>
where
    F: FnMut(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
{
    let mut handled: usize = 0;
    for conn in listener.incoming() {
        let stream = conn
            .map_err(|e| FirewallError::new(E_TRANSPORT, format!("HTTP accept failed: {e}")))?;
        match handle_http_connection(engine, stream, &mut upstream) {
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

fn is_valid_http_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                )
        })
}

fn has_disallowed_http_ctrl(s: &str) -> bool {
    s.bytes().any(|b| (b < 0x20 && b != b'\t') || b == 0x7f)
}

fn handle_http_connection<F>(
    engine: &mut FirewallEngine,
    mut stream: TcpStream,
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
    if has_disallowed_http_ctrl(req_str) {
        return write_http_response(
            &mut stream,
            "400 Bad Request",
            br#"{"error":"control char in request line"}"#,
        );
    }
    let parts: Vec<&str> = req_str.split(' ').collect();
    if parts.len() != 3 || parts[2] != "HTTP/1.1" {
        return write_http_response(
            &mut stream,
            "400 Bad Request",
            br#"{"error":"strict HTTP/1.1 request line required"}"#,
        );
    }
    let http_method = parts[0];
    let http_path = parts[1];

    let mut content_length: Option<usize> = None;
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
        if has_disallowed_http_ctrl(line_str) {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"control char in header"}"#,
            );
        }
        // Reject obs-fold (leading SP/HTAB) fail-closed per RFC 9112 §5.2.
        if line_str.starts_with(' ') || line_str.starts_with('\t') {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"obs-fold header forbidden"}"#,
            );
        }
        let Some(colon) = line_str.find(':') else {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"header missing colon"}"#,
            );
        };
        // RFC 9112 §5.1: NO whitespace allowed between header field-name and colon!
        let name = &line_str[..colon];
        if !is_valid_http_header_name(name) {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"invalid header field name"}"#,
            );
        }
        let val = line_str[colon.saturating_add(1)..].trim_matches(|c| c == ' ' || c == '\t');
        if name.eq_ignore_ascii_case("transfer-encoding") {
            return write_http_response(
                &mut stream,
                "400 Bad Request",
                br#"{"error":"Transfer-Encoding forbidden (anti-smuggling)"}"#,
            );
        }
        if name.eq_ignore_ascii_case("content-length") {
            if content_length.is_some() {
                return write_http_response(
                    &mut stream,
                    "400 Bad Request",
                    br#"{"error":"duplicate Content-Length header forbidden"}"#,
                );
            }
            if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                return write_http_response(
                    &mut stream,
                    "400 Bad Request",
                    br#"{"error":"invalid Content-Length header"}"#,
                );
            }
            let Ok(parsed_cl) = val.parse::<usize>() else {
                return write_http_response(
                    &mut stream,
                    "400 Bad Request",
                    br#"{"error":"Content-Length overflow"}"#,
                );
            };
            content_length = Some(parsed_cl);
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
