#![forbid(unsafe_code)]
//! Bounded HTTP/1.1 + SSE Mission Control Server built directly on `tokio::net::TcpListener`.
//!
//! Zero external HTTP framework crates, zero `unsafe`, bounded header/body reads, strict
//! localhost/same-origin CORS allowlist, and clean graceful shutdown.

use std::collections::BTreeMap;
use std::fs;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{watch, Semaphore};
use tokio::task::JoinHandle;

use crate::cluster::ArenaCluster;
use crate::types::{
    AttackFlipRequest, AttackFlipResponse, AttackPresetRequest, AttackPresetResponse,
    AutopilotRequest, AutopilotResponse, HotswapRequest, SqlApiRequest, SseEnvelope,
    TeleportResponse,
};
use crate::{default_repo_root, ArenaError};

const MAX_HEADER_BYTES: usize = 16 * 1024;
const MAX_BODY_BYTES: usize = 64 * 1024;
const MAX_CONCURRENT_HTTP_CONNS: usize = 64;
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(10);
const SSE_KEEPALIVE_INTERVAL: Duration = Duration::from_secs(15);
const AUTOPILOT_INTERVAL: Duration = Duration::from_secs(4);

/// Running HTTP/1.1 + SSE server handle with graceful shutdown.
pub struct ArenaServerHandle {
    local_addr: SocketAddr,
    shutdown_tx: watch::Sender<bool>,
    accept_task: JoinHandle<()>,
    autopilot_task: JoinHandle<()>,
}

impl ArenaServerHandle {
    pub const fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub async fn shutdown(self) {
        let _ = self.shutdown_tx.send(true);
        let _ = self.accept_task.await;
        let _ = self.autopilot_task.await;
    }
}

/// Bind and spawn the bounded HTTP/1.1 + SSE Mission Control server.
pub async fn spawn_arena_server(
    bind_addr: &str,
    cluster: Arc<ArenaCluster>,
    static_root: Option<PathBuf>,
) -> Result<ArenaServerHandle, ArenaError> {
    let listener = TcpListener::bind(bind_addr)
        .await
        .map_err(|e| ArenaError::Http(format!("bind `{bind_addr}` failed: {e}")))?;
    let local_addr = listener
        .local_addr()
        .map_err(|e| ArenaError::Http(format!("local_addr failed: {e}")))?;

    let static_dir = match static_root {
        Some(p) => p,
        None => default_repo_root()?.join("tools/noble-wasm-unikernel"),
    };

    let (shutdown_tx, mut shutdown_rx) = watch::channel(false);
    let mut autopilot_shutdown_rx = shutdown_tx.subscribe();

    let autopilot_cluster = Arc::clone(&cluster);
    let autopilot_task = tokio::spawn(async move {
        let mut interval = tokio::time::interval(AUTOPILOT_INTERVAL);
        interval.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
        loop {
            tokio::select! {
                _ = autopilot_shutdown_rx.changed() => {
                    if *autopilot_shutdown_rx.borrow() {
                        break;
                    }
                }
                _ = interval.tick() => {
                    if autopilot_cluster.autopilot_enabled().await {
                        let _ = autopilot_cluster.autopilot_tick().await;
                    }
                }
            }
        }
    });

    let conn_sem = Arc::new(Semaphore::new(MAX_CONCURRENT_HTTP_CONNS));
    let shutdown_tx_for_conns = shutdown_tx.clone();
    let accept_task = tokio::spawn(async move {
        loop {
            tokio::select! {
                _ = shutdown_rx.changed() => {
                    if *shutdown_rx.borrow() {
                        break;
                    }
                }
                accepted = listener.accept() => {
                    let Ok((stream, _peer)) = accepted else {
                        continue;
                    };
                    let Ok(permit) = Arc::clone(&conn_sem).try_acquire_owned() else {
                        drop(stream);
                        continue;
                    };
                    let c = Arc::clone(&cluster);
                    let sdir = static_dir.clone();
                    let srx = shutdown_tx_for_conns.subscribe();
                    tokio::spawn(async move {
                        let _permit = permit;
                        let _ = handle_connection(stream, c, sdir, srx).await;
                    });
                }
            }
        }
    });

    Ok(ArenaServerHandle {
        local_addr,
        shutdown_tx,
        accept_task,
        autopilot_task,
    })
}

struct ParsedHttpRequest {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
    body: Vec<u8>,
}

async fn read_http_request(stream: &mut TcpStream) -> Result<ParsedHttpRequest, ArenaError> {
    let deadline = tokio::time::Instant::now() + HTTP_READ_TIMEOUT;
    let mut buf: Vec<u8> = Vec::with_capacity(2048);
    let mut tmp = [0u8; 2048];
    let header_end = loop {
        if let Some(pos) = find_subslice(&buf, b"\r\n\r\n") {
            break pos + 4;
        }
        if buf.len() >= MAX_HEADER_BYTES {
            return Err(ArenaError::Http(
                "HTTP request headers exceed 16 KiB limit".to_string(),
            ));
        }
        let n = tokio::time::timeout_at(deadline, stream.read(&mut tmp))
            .await
            .map_err(|_| ArenaError::Http("HTTP request deadline exceeded".to_string()))?
            .map_err(|e| ArenaError::Http(format!("HTTP read error: {e}")))?;
        if n == 0 {
            return Err(ArenaError::Http("client closed connection before headers".to_string()));
        }
        buf.extend_from_slice(&tmp[..n]);
    };

    let header_str = std::str::from_utf8(&buf[..header_end - 4])
        .map_err(|_| ArenaError::Http("non-UTF8 HTTP request headers".to_string()))?;
    let mut lines = header_str.split("\r\n");
    let req_line = lines
        .next()
        .ok_or_else(|| ArenaError::Http("missing HTTP request line".to_string()))?;
    let mut parts = req_line.split_whitespace();
    let method = parts
        .next()
        .ok_or_else(|| ArenaError::Http("missing HTTP method".to_string()))?
        .to_string();
    let raw_target = parts
        .next()
        .ok_or_else(|| ArenaError::Http("missing HTTP target".to_string()))?;
    let path = raw_target
        .split('?')
        .next()
        .unwrap_or(raw_target)
        .to_string();

    let mut headers = BTreeMap::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }

    let content_length: usize = match headers.get("content-length") {
        Some(v) => v
            .parse::<usize>()
            .map_err(|_| ArenaError::Http("invalid Content-Length header".to_string()))?,
        None => 0,
    };
    if content_length > MAX_BODY_BYTES {
        return Err(ArenaError::Http(format!(
            "HTTP body {content_length} B exceeds {MAX_BODY_BYTES} B limit"
        )));
    }

    let mut body = buf[header_end..].to_vec();
    while body.len() < content_length {
        let remaining = content_length - body.len();
        let to_read = remaining.min(tmp.len());
        let n = tokio::time::timeout_at(deadline, stream.read(&mut tmp[..to_read]))
            .await
            .map_err(|_| ArenaError::Http("HTTP request body deadline exceeded".to_string()))?
            .map_err(|e| ArenaError::Http(format!("HTTP body read error: {e}")))?;
        if n == 0 {
            return Err(ArenaError::Http("truncated HTTP request body".to_string()));
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(content_length);

    Ok(ParsedHttpRequest {
        method,
        path,
        headers,
        body,
    })
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn is_valid_loopback_origin_with_port(origin: &str, prefix: &str) -> bool {
    let Some(port_str) = origin.strip_prefix(prefix) else {
        return false;
    };
    if port_str.is_empty() || !port_str.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    matches!(port_str.parse::<u16>(), Ok(p) if p >= 1)
}

/// Strictly allow CORS ONLY for explicit loopback origins (`http://localhost[:1..=65535]` and
/// `http://127.0.0.1[:1..=65535]`). Never reflects untrusted `Host` headers (prevents DNS-rebinding
/// CORS reflection; true same-origin requests do not require CORS headers).
fn allowed_cors_origin<'a>(headers: &'a BTreeMap<String, String>) -> Option<&'a str> {
    let origin = headers.get("origin")?.as_str();
    if origin.contains('\r') || origin.contains('\n') {
        return None;
    }
    if origin == "http://localhost"
        || origin == "http://127.0.0.1"
        || is_valid_loopback_origin_with_port(origin, "http://localhost:")
        || is_valid_loopback_origin_with_port(origin, "http://127.0.0.1:")
    {
        return Some(origin);
    }
    None
}

async fn write_http_response(
    stream: &mut TcpStream,
    status_code: u16,
    reason: &str,
    content_type: &str,
    cors_origin: Option<&str>,
    extra_headers: &[(&str, &str)],
    body: &[u8],
) -> Result<(), ArenaError> {
    let mut head = format!(
        "HTTP/1.1 {status_code} {reason}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\nX-Content-Type-Options: nosniff\r\n",
        body.len()
    );
    if let Some(origin) = cors_origin {
        head.push_str(&format!(
            "Access-Control-Allow-Origin: {origin}\r\nVary: Origin\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type\r\n"
        ));
    }
    for (k, v) in extra_headers {
        head.push_str(&format!("{k}: {v}\r\n"));
    }
    head.push_str("\r\n");

    stream
        .write_all(head.as_bytes())
        .await
        .map_err(|e| ArenaError::Http(format!("write HTTP response headers: {e}")))?;
    if !body.is_empty() {
        stream
            .write_all(body)
            .await
            .map_err(|e| ArenaError::Http(format!("write HTTP response body: {e}")))?;
    }
    stream
        .flush()
        .await
        .map_err(|e| ArenaError::Http(format!("flush HTTP response: {e}")))?;
    Ok(())
}

async fn write_json_response<T: serde::Serialize>(
    stream: &mut TcpStream,
    status_code: u16,
    reason: &str,
    cors_origin: Option<&str>,
    payload: &T,
) -> Result<(), ArenaError> {
    let bytes = serde_json::to_vec(payload)
        .map_err(|e| ArenaError::Http(format!("serialize JSON response: {e}")))?;
    write_http_response(
        stream,
        status_code,
        reason,
        "application/json; charset=utf-8",
        cors_origin,
        &[("Cache-Control", "no-store")],
        &bytes,
    )
    .await
}

async fn write_error_json(
    stream: &mut TcpStream,
    status_code: u16,
    reason: &str,
    cors_origin: Option<&str>,
    code: &str,
    message: &str,
) -> Result<(), ArenaError> {
    let body = serde_json::json!({
        "ok": false,
        "error_code": code,
        "error": message,
    });
    write_json_response(stream, status_code, reason, cors_origin, &body).await
}

async fn handle_sse_stream(
    stream: &mut TcpStream,
    cluster: Arc<ArenaCluster>,
    cors_origin: Option<&str>,
    mut shutdown_rx: watch::Receiver<bool>,
) -> Result<(), ArenaError> {
    let mut rx = cluster.subscribe_events();
    let mut head = String::from(
        "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream; charset=utf-8\r\nCache-Control: no-cache\r\nConnection: keep-alive\r\nX-Content-Type-Options: nosniff\r\n",
    );
    if let Some(origin) = cors_origin {
        head.push_str(&format!(
            "Access-Control-Allow-Origin: {origin}\r\nVary: Origin\r\n"
        ));
    }
    head.push_str("\r\n");
    stream
        .write_all(head.as_bytes())
        .await
        .map_err(|e| ArenaError::Http(format!("write SSE headers: {e}")))?;

    // Immediately push an initial snapshot so newly connected browsers render instantaneously.
    let initial = SseEnvelope {
        kind: "snapshot".to_string(),
        seq: 0,
        state: cluster.snapshot().await,
    };
    let init_line = format!(
        "data: {}\n\n",
        serde_json::to_string(&initial)
            .map_err(|e| ArenaError::Http(format!("serialize SSE snapshot: {e}")))?
    );
    stream
        .write_all(init_line.as_bytes())
        .await
        .map_err(|e| ArenaError::Http(format!("write SSE initial snapshot: {e}")))?;
    stream
        .flush()
        .await
        .map_err(|e| ArenaError::Http(format!("flush SSE initial snapshot: {e}")))?;

    let mut keepalive = tokio::time::interval(SSE_KEEPALIVE_INTERVAL);
    keepalive.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);

    loop {
        tokio::select! {
            _ = shutdown_rx.changed() => {
                if *shutdown_rx.borrow() {
                    break;
                }
            }
            _ = keepalive.tick() => {
                if stream.write_all(b": keepalive\n\n").await.is_err() || stream.flush().await.is_err() {
                    break;
                }
            }
            recv = rx.recv() => {
                match recv {
                    Ok(env) => {
                        let Ok(json) = serde_json::to_string(&env) else {
                            continue;
                        };
                        let frame = format!("data: {json}\n\n");
                        if stream.write_all(frame.as_bytes()).await.is_err() || stream.flush().await.is_err() {
                            break;
                        }
                    }
                    Err(tokio::sync::broadcast::error::RecvError::Lagged(_)) => {
                        let resync = SseEnvelope {
                            kind: "snapshot".to_string(),
                            seq: 0,
                            state: cluster.snapshot().await,
                        };
                        if let Ok(json) = serde_json::to_string(&resync) {
                            let frame = format!("data: {json}\n\n");
                            if stream.write_all(frame.as_bytes()).await.is_err() {
                                break;
                            }
                        }
                    }
                    Err(tokio::sync::broadcast::error::RecvError::Closed) => break,
                }
            }
        }
    }
    Ok(())
}

async fn serve_static_file(
    stream: &mut TcpStream,
    file_path: &Path,
    asset_label: &str,
    content_type: &str,
    cors_origin: Option<&str>,
) -> Result<(), ArenaError> {
    match fs::read(file_path) {
        Ok(bytes) => {
            write_http_response(
                stream,
                200,
                "OK",
                content_type,
                cors_origin,
                &[("Cache-Control", "no-cache")],
                &bytes,
            )
            .await
        }
        Err(_) => {
            write_error_json(
                stream,
                404,
                "Not Found",
                cors_origin,
                "E_ARENA_STATIC_NOT_FOUND",
                &format!("static asset `{asset_label}` not found"),
            )
            .await
        }
    }
}

async fn handle_connection(
    mut stream: TcpStream,
    cluster: Arc<ArenaCluster>,
    static_dir: PathBuf,
    shutdown_rx: watch::Receiver<bool>,
) -> Result<(), ArenaError> {
    let req = match read_http_request(&mut stream).await {
        Ok(r) => r,
        Err(e) => {
            let _ = write_error_json(
                &mut stream,
                400,
                "Bad Request",
                None,
                e.code(),
                &e.to_string(),
            )
            .await;
            return Ok(());
        }
    };

    let cors = allowed_cors_origin(&req.headers);

    if req.method == "OPTIONS" {
        return write_http_response(
            &mut stream,
            204,
            "No Content",
            "text/plain; charset=utf-8",
            cors,
            &[],
            &[],
        )
        .await;
    }

    match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/") | ("GET", "/arena") | ("GET", "/arena/") | ("GET", "/arena/index.html") => {
            serve_static_file(
                &mut stream,
                &static_dir.join("arena/index.html"),
                "arena/index.html",
                "text/html; charset=utf-8",
                cors,
            )
            .await
        }
        ("GET", "/blake3.mjs") | ("GET", "/arena/blake3.mjs") => {
            serve_static_file(
                &mut stream,
                &static_dir.join("blake3.mjs"),
                "blake3.mjs",
                "text/javascript; charset=utf-8",
                cors,
            )
            .await
        }
        ("GET", "/api/state") => {
            let snap = cluster.snapshot().await;
            write_json_response(&mut stream, 200, "OK", cors, &snap).await
        }
        ("GET", "/api/events") => handle_sse_stream(&mut stream, cluster, cors, shutdown_rx).await,
        ("GET", "/api/db/download") => match cluster.active_db_bytes().await {
            Ok(bytes) => {
                write_http_response(
                    &mut stream,
                    200,
                    "OK",
                    "application/vnd.sqlite3",
                    cors,
                    &[
                        ("Content-Disposition", "attachment; filename=\"noble-arena.db\""),
                        ("Cache-Control", "no-store"),
                    ],
                    &bytes,
                )
                .await
            }
            Err(e) => {
                write_error_json(
                    &mut stream,
                    500,
                    "Internal Server Error",
                    cors,
                    e.code(),
                    &e.to_string(),
                )
                .await
            }
        },
        ("POST", "/api/sql") => {
            let parsed: SqlApiRequest = match serde_json::from_slice(&req.body) {
                Ok(v) => v,
                Err(e) => {
                    return write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        "E_ARENA_BAD_JSON",
                        &format!("invalid JSON body: {e}"),
                    )
                    .await;
                }
            };
            match cluster.execute_sql(&parsed.sql).await {
                Ok(resp) => write_json_response(&mut stream, 200, "OK", cors, &resp).await,
                Err(e) => {
                    write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        e.code(),
                        &e.to_string(),
                    )
                    .await
                }
            }
        }
        ("POST", "/api/attack/preset") => {
            let parsed: AttackPresetRequest = match serde_json::from_slice(&req.body) {
                Ok(v) => v,
                Err(e) => {
                    return write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        "E_ARENA_BAD_JSON",
                        &format!("invalid JSON body: {e}"),
                    )
                    .await;
                }
            };
            match cluster.fire_attack_preset(&parsed.vector_id).await {
                Ok(results) => {
                    let state = cluster.snapshot().await;
                    let resp = AttackPresetResponse {
                        ok: true,
                        results,
                        state,
                    };
                    write_json_response(&mut stream, 200, "OK", cors, &resp).await
                }
                Err(e) => {
                    write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        e.code(),
                        &e.to_string(),
                    )
                    .await
                }
            }
        }
        ("POST", "/api/attack/flip-byte") => {
            let parsed: AttackFlipRequest = match serde_json::from_slice(&req.body) {
                Ok(v) => v,
                Err(e) => {
                    return write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        "E_ARENA_BAD_JSON",
                        &format!("invalid JSON body: {e}"),
                    )
                    .await;
                }
            };
            match cluster
                .fire_flip_byte(&parsed.kernel, parsed.offset, parsed.new_byte)
                .await
            {
                Ok(result) => {
                    let state = cluster.snapshot().await;
                    let resp = AttackFlipResponse {
                        ok: true,
                        result,
                        state,
                    };
                    write_json_response(&mut stream, 200, "OK", cors, &resp).await
                }
                Err(e) => {
                    write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        e.code(),
                        &e.to_string(),
                    )
                    .await
                }
            }
        }
        ("POST", "/api/hotswap") => {
            let parsed: HotswapRequest = match serde_json::from_slice(&req.body) {
                Ok(v) => v,
                Err(e) => {
                    return write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        "E_ARENA_BAD_JSON",
                        &format!("invalid JSON body: {e}"),
                    )
                    .await;
                }
            };
            match cluster.hotswap_tier(&parsed.tier_id).await {
                Ok(resp) => write_json_response(&mut stream, 200, "OK", cors, &resp).await,
                Err(e) => {
                    write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        e.code(),
                        &e.to_string(),
                    )
                    .await
                }
            }
        }
        ("POST", "/api/teleport") => match cluster.teleport_world().await {
            Ok(teleport) => {
                let state = cluster.snapshot().await;
                let resp = TeleportResponse {
                    ok: true,
                    teleport,
                    state,
                };
                write_json_response(&mut stream, 200, "OK", cors, &resp).await
            }
            Err(e) => {
                write_error_json(
                    &mut stream,
                    500,
                    "Internal Server Error",
                    cors,
                    e.code(),
                    &e.to_string(),
                )
                .await
            }
        },
        ("POST", "/api/autopilot") => {
            let parsed: AutopilotRequest = match serde_json::from_slice(&req.body) {
                Ok(v) => v,
                Err(e) => {
                    return write_error_json(
                        &mut stream,
                        400,
                        "Bad Request",
                        cors,
                        "E_ARENA_BAD_JSON",
                        &format!("invalid JSON body: {e}"),
                    )
                    .await;
                }
            };
            let state = cluster.set_autopilot(parsed.enabled).await;
            let resp = AutopilotResponse {
                ok: true,
                autopilot_enabled: parsed.enabled,
                state,
            };
            write_json_response(&mut stream, 200, "OK", cors, &resp).await
        }
        _ => {
            write_error_json(
                &mut stream,
                404,
                "Not Found",
                cors,
                "E_ARENA_NOT_FOUND",
                &format!("route `{} {}` not found", req.method, req.path),
            )
            .await
        }
    }
}
