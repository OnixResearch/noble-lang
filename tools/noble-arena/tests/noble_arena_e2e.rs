#![forbid(unsafe_code)]
//! Comprehensive 100% Real, Zero-Mock E2E Test Suite for Noble Arena (`tools/noble-arena/`).
//!
//! Exercises:
//! (a) Real `noble-sqlite.npkg` v3 startup & `#![no_std]` `NoStdLeanKernel` CIC replay + LMS auth
//! (b) All 3 Blue-AI verified hot-swaps over real Iroh QUIC with `0` dropped queries
//! (c) All 8 Red-AI preset attacks + arbitrary 1-byte hex flips (`0` breaches, `0` insns executed)
//! (d) 2-way live `Node-A -> Node-B -> Node-A` Iroh QUIC SQLite `World` teleport + split-brain
//!     `ERR_SIP_TRANSFERRED` + official `sqlite3` `PRAGMA integrity_check = ok`
//! (e) Live HTTP/1.1 + SSE Mission Control server hitting every `/api/*` endpoint and `/blake3.mjs`.

use std::fs;
use std::net::SocketAddr;
use std::sync::Arc;
use std::time::Duration;

use noble_arena::attack_engine::ALL_ATTACK_PRESETS;
use noble_arena::cluster::ArenaCluster;
use noble_arena::engine::{run_official_sqlite3_integrity_check, ArenaEngine, ArenaEngineConfig};
use noble_arena::server::spawn_arena_server;
use noble_arena::types::{
    ArenaStateSnapshot, AttackFlipResponse, AttackPresetResponse, AutopilotResponse,
    HotswapResponse, SqlApiResponse, SseEnvelope, TeleportResponse, ARENA_LIVE_MODE,
    ARENA_STATE_SCHEMA_V1, TIER_AVX512_SUPEROPT, TIER_BTREE_BSEARCH_OPT, TIER_SCALAR_BASELINE,
};
use noble_iroh_store::microvm_teleport::ERR_SIP_TRANSFERRED;
use noble_pack::unpkg::E_UNPKG_NOT_NPKG;
use noble_sqlite::{
    SQL_VDBE_ROOT_LINKED_BYTES, SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512,
    SYM_SQL_VARINT_BATCH_X86, SYM_SQL_VDBE_ROOT_EXEC, SYM_SQL_WAL_CHECKSUM_X86,
};
use noble_sqlite_kernels::{
    SQL_BTREE_BSEARCH_X86_LEN, SQL_FILTER_SUM_AVX512_LEN, SQL_VARINT_BATCH_X86_LEN,
    SQL_WAL_CHECKSUM_X86_LEN,
};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;

struct HttpRawResponse {
    status_line: String,
    headers: String,
    body: Vec<u8>,
}

async fn http_request_with_host(
    addr: SocketAddr,
    method: &str,
    path: &str,
    host_override: Option<&str>,
    origin: Option<&str>,
    body: Option<&str>,
) -> HttpRawResponse {
    let mut stream = TcpStream::connect(addr).await.expect("connect HTTP server");
    let body_bytes = body.map(|s| s.as_bytes()).unwrap_or(&[]);
    let host_val = host_override
        .map(str::to_string)
        .unwrap_or_else(|| addr.to_string());
    let mut req = format!(
        "{method} {path} HTTP/1.1\r\nHost: {host_val}\r\nConnection: close\r\nContent-Length: {}\r\n",
        body_bytes.len()
    );
    if !body_bytes.is_empty() {
        req.push_str("Content-Type: application/json\r\n");
    }
    if let Some(org) = origin {
        req.push_str(&format!("Origin: {org}\r\n"));
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes()).await.expect("write req head");
    if !body_bytes.is_empty() {
        stream.write_all(body_bytes).await.expect("write req body");
    }
    stream.flush().await.expect("flush req");

    let mut raw = Vec::new();
    stream.read_to_end(&mut raw).await.expect("read full HTTP resp");
    let split = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .expect("HTTP response header terminator");
    let head = String::from_utf8_lossy(&raw[..split]).to_string();
    let status_line = head.lines().next().unwrap_or("").to_string();
    let body = raw[split + 4..].to_vec();
    HttpRawResponse {
        status_line,
        headers: head,
        body,
    }
}

async fn http_request(
    addr: SocketAddr,
    method: &str,
    path: &str,
    origin: Option<&str>,
    body: Option<&str>,
) -> HttpRawResponse {
    http_request_with_host(addr, method, path, None, origin, body).await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn noble_arena_full_real_e2e_npkg_hotswap_attacks_teleport_and_http_sse() {
    // Share ONE real Zen 5 engine bootstrap across both direct cluster demo test & live HTTP server test
    // so the test executes 100% real Lean + Zen 5 silicon + Iroh QUIC without duplicating build time.
    let engine = Arc::new(
        ArenaEngine::bootstrap(ArenaEngineConfig::live_default())
            .expect("bootstrap real Noble Arena engine on Zen 5"),
    );

    // (a) Verify real `.npkg` v3 CIC replay flags and verbatim kernel sizes.
    assert!(!engine.verified_handle.admitted());
    assert!(!engine.verified_handle.spec_verified());
    assert!(engine.verified_handle.statement_bound());
    assert!(engine.verified_handle.witness().live_replayed());
    assert!(
        !engine.verified_handle.independent_kernel_verified(),
        "single-kernel in-process replay must honestly report independent_kernel_verified == false"
    );
    assert_eq!(
        engine
            .kernel_by_id(SYM_SQL_BTREE_BSEARCH_X86)
            .expect("btree")
            .size_bytes,
        SQL_BTREE_BSEARCH_X86_LEN
    );
    assert_eq!(
        engine
            .kernel_by_id(SYM_SQL_WAL_CHECKSUM_X86)
            .expect("wal")
            .size_bytes,
        SQL_WAL_CHECKSUM_X86_LEN
    );
    assert_eq!(
        engine
            .kernel_by_id(SYM_SQL_VARINT_BATCH_X86)
            .expect("varint")
            .size_bytes,
        SQL_VARINT_BATCH_X86_LEN
    );
    assert_eq!(
        engine
            .kernel_by_id(SYM_SQL_FILTER_SUM_AVX512)
            .expect("avx512")
            .size_bytes,
        SQL_FILTER_SUM_AVX512_LEN
    );
    assert_eq!(
        engine
            .kernel_by_id(SYM_SQL_VDBE_ROOT_EXEC)
            .expect("vdbe root")
            .size_bytes,
        SQL_VDBE_ROOT_LINKED_BYTES
    );

    // (b)-(d) Full cluster demo showcase (3 Blue-AI hot-swaps, 8 Red-AI attacks + custom flip,
    // 2-way Node-A -> Node-B -> Node-A Iroh QUIC World Teleport + ERR_SIP_TRANSFERRED + sqlite3 integrity_check).
    let demo_cluster = ArenaCluster::start_with_engine(Arc::clone(&engine))
        .await
        .expect("start demo cluster");
    let receipt = demo_cluster
        .run_full_demo()
        .await
        .expect("run_full_demo must succeed 100%");
    assert!(!receipt.admitted);
    assert!(!receipt.spec_verified);
    assert!(receipt.statement_bound);
    assert!(receipt.live_replayed);
    assert!(!receipt.independent_kernel_verified);
    assert_eq!(receipt.hotswaps_completed, 3);
    assert_eq!(receipt.dropped_queries, 0);
    assert_eq!(receipt.attacks_tested, ALL_ATTACK_PRESETS.len() + 1);
    assert_eq!(receipt.attacks_blocked, ALL_ATTACK_PRESETS.len() + 1);
    assert_eq!(receipt.breaches, 0);
    assert!(receipt.custom_byte_flip_blocked);
    assert_eq!(receipt.teleports_completed, 2);
    assert_eq!(receipt.lost_commits, 0);
    assert_eq!(receipt.split_brain_rejections_verified, 2);
    assert_eq!(receipt.sqlite_integrity_check, "ok");
    assert_eq!(receipt.final_row_count, 10); // 8 seed + 777 + 888
    assert_eq!(receipt.receipt_blake3.len(), 64);

    // Verify specific preset error codes (e.g. unpkg-smuggle -> E_UNPKG_NOT_NPKG).
    let unpkg_rec = receipt
        .attacks
        .iter()
        .find(|a| a.vector_id == "unpkg-smuggle")
        .expect("unpkg-smuggle record");
    assert_eq!(unpkg_rec.error_code, E_UNPKG_NOT_NPKG);
    assert!(!unpkg_rec.admitted);
    assert_eq!(unpkg_rec.instructions_executed, 0);
    for a in &receipt.attacks {
        assert!(!a.admitted, "attack `{}` must not be admitted", a.vector_id);
        assert_eq!(
            a.instructions_executed, 0,
            "attack `{}` must execute 0 instructions",
            a.vector_id
        );
    }
    // Verify newest-first ordering (descending id) for both `attacks` and `teleports` feeds!
    assert!(
        receipt.attacks.windows(2).all(|w| w[0].id > w[1].id),
        "attacks must be ordered newest-first (descending id)"
    );
    assert!(
        receipt.teleports.windows(2).all(|w| w[0].id > w[1].id),
        "teleports must be ordered newest-first (descending id)"
    );
    demo_cluster.shutdown().await;

    // (e) Live HTTP/1.1 + SSE server test hitting EVERY endpoint!
    let http_cluster = ArenaCluster::start_with_engine(Arc::clone(&engine))
        .await
        .expect("start HTTP cluster");
    let server = spawn_arena_server("127.0.0.1:0", Arc::clone(&http_cluster), None)
        .await
        .expect("bind ephemeral HTTP server");
    let addr = server.local_addr();

    // 1. GET /api/state + CORS allowlist check
    let st_resp = http_request(
        addr,
        "GET",
        "/api/state",
        Some("http://127.0.0.1:3000"),
        None,
    )
    .await;
    assert!(st_resp.status_line.contains("200 OK"));
    assert!(
        st_resp
            .headers
            .contains("Access-Control-Allow-Origin: http://127.0.0.1:3000"),
        "localhost CORS origin must be echoed"
    );
    let snap: ArenaStateSnapshot =
        serde_json::from_slice(&st_resp.body).expect("parse ArenaStateSnapshot");
    assert_eq!(snap.schema, ARENA_STATE_SCHEMA_V1);
    assert_eq!(snap.mode, ARENA_LIVE_MODE);
    assert_eq!(snap.active_node, "Node-A");
    assert_eq!(snap.standby_node, "Node-B");
    assert_eq!(snap.leaderboard.len(), 3);
    assert_eq!(snap.kernels.len(), 5);
    assert_eq!(snap.db_preview.integrity_check, "ok");

    // Verify untrusted origins (including prefix-spoofed localhost & DNS-rebinding Host reflection)
    // NEVER receive Access-Control-Allow-Origin!
    for (host_ovr, untrusted) in [
        (None, "https://evil.example"),
        (None, "http://localhost:80.evil.com"),
        (None, "http://127.0.0.1:0"),
        (Some("evil.example:8787"), "http://evil.example:8787"),
    ] {
        let bad_cors =
            http_request_with_host(addr, "GET", "/api/state", host_ovr, Some(untrusted), None).await;
        assert!(bad_cors.status_line.contains("200 OK"));
        assert!(
            !bad_cors.headers.contains("Access-Control-Allow-Origin"),
            "untrusted Origin `{untrusted}` (host={host_ovr:?}) must NEVER receive CORS allow header"
        );
    }

    // 2. GET /blake3.mjs static ES module check
    let b3_resp = http_request(addr, "GET", "/blake3.mjs", None, None).await;
    assert!(b3_resp.status_line.contains("200 OK"));
    assert!(b3_resp.body.len() > 100);

    // 3. GET /api/events SSE stream check (reads initial snapshot event)
    {
        let mut sse_stream = TcpStream::connect(addr).await.expect("connect SSE");
        let sse_req = format!("GET /api/events HTTP/1.1\r\nHost: {addr}\r\n\r\n");
        sse_stream
            .write_all(sse_req.as_bytes())
            .await
            .expect("write SSE req");
        let mut sse_buf = Vec::new();
        let mut chunk = [0u8; 4096];
        let deadline = tokio::time::Instant::now() + Duration::from_secs(3);
        while tokio::time::Instant::now() < deadline {
            let n = tokio::time::timeout(Duration::from_secs(2), sse_stream.read(&mut chunk))
                .await
                .expect("SSE read timeout")
                .expect("SSE read io");
            if n == 0 {
                break;
            }
            sse_buf.extend_from_slice(&chunk[..n]);
            let s = String::from_utf8_lossy(&sse_buf);
            if s.contains("data: ") && s.contains("\n\n") && s.contains("noble-arena-state/v1") {
                break;
            }
        }
        let sse_text = String::from_utf8_lossy(&sse_buf);
        assert!(sse_text.contains("text/event-stream"));
        let data_line = sse_text
            .lines()
            .find(|l| l.starts_with("data: "))
            .expect("initial SSE data line");
        let env: SseEnvelope =
            serde_json::from_str(data_line.trim_start_matches("data: ")).expect("parse SSE JSON");
        assert_eq!(env.kind, "snapshot");
        assert_eq!(env.state.schema, ARENA_STATE_SCHEMA_V1);
    }

    // 4. POST /api/sql (valid INSERT + SELECT + fail-closed JOIN)
    let ins_resp = http_request(
        addr,
        "POST",
        "/api/sql",
        None,
        Some(r#"{"sql":"INSERT INTO items VALUES (555, 1337)"}"#),
    )
    .await;
    assert!(ins_resp.status_line.contains("200 OK"));
    let ins_json: SqlApiResponse = serde_json::from_slice(&ins_resp.body).expect("parse sql resp");
    assert!(ins_json.ok);
    assert_eq!(ins_json.node, "Node-A");

    let neg_resp = http_request(
        addr,
        "POST",
        "/api/sql",
        None,
        Some(r#"{"sql":"SELECT * FROM items JOIN t2"}"#),
    )
    .await;
    assert!(neg_resp.status_line.contains("200 OK"));
    let neg_json: SqlApiResponse = serde_json::from_slice(&neg_resp.body).expect("parse neg sql");
    assert!(!neg_json.ok);
    assert!(neg_json.nssa_rc.unwrap_or(0) < 0);

    // 5. POST /api/attack/preset & POST /api/attack/flip-byte
    let atk_resp = http_request(
        addr,
        "POST",
        "/api/attack/preset",
        None,
        Some(r#"{"vector_id":"flip-btree-branch"}"#),
    )
    .await;
    assert!(atk_resp.status_line.contains("200 OK"));
    let atk_json: AttackPresetResponse =
        serde_json::from_slice(&atk_resp.body).expect("parse attack preset");
    assert!(atk_json.ok);
    assert_eq!(atk_json.results.len(), 1);
    assert!(!atk_json.results[0].admitted);
    assert_eq!(atk_json.results[0].instructions_executed, 0);

    let btree_byte0 = engine
        .kernel_by_id(SYM_SQL_BTREE_BSEARCH_X86)
        .expect("btree")
        .raw_bytes[0];
    let flipped_byte0 = btree_byte0 ^ 0x01;
    let flip_body = format!(
        r#"{{"kernel":"{}","offset":0,"new_byte":{}}}"#,
        SYM_SQL_BTREE_BSEARCH_X86, flipped_byte0
    );
    let flip_resp =
        http_request(addr, "POST", "/api/attack/flip-byte", None, Some(&flip_body)).await;
    assert!(flip_resp.status_line.contains("200 OK"));
    let flip_json: AttackFlipResponse =
        serde_json::from_slice(&flip_resp.body).expect("parse flip resp");
    assert!(flip_json.ok);
    assert!(!flip_json.result.admitted);
    assert_eq!(flip_json.result.instructions_executed, 0);
    assert_eq!(flip_json.state.metrics.breaches, 0);
    assert_eq!(
        flip_json.state.attacks[0].id, flip_json.result.id,
        "newest attack must appear at index 0 for live HUD verdict rendering"
    );
    assert!(flip_json.state.attacks.windows(2).all(|w| w[0].id > w[1].id));

    // 6. POST /api/hotswap (`btree-bsearch-opt` then `avx512-superopt`)
    for tier in [TIER_BTREE_BSEARCH_OPT, TIER_AVX512_SUPEROPT] {
        let hs_body = format!(r#"{{"tier_id":"{tier}"}}"#);
        let hs_resp = http_request(addr, "POST", "/api/hotswap", None, Some(&hs_body)).await;
        assert!(hs_resp.status_line.contains("200 OK"));
        let hs_json: HotswapResponse =
            serde_json::from_slice(&hs_resp.body).expect("parse hotswap");
        assert!(hs_json.ok);
        assert_eq!(hs_json.tier_id, tier);
        assert_eq!(hs_json.dropped_queries, 0);
    }

    // Also verify monotonic Pareto guard rejects regression back to `scalar-baseline`!
    let reg_body = format!(r#"{{"tier_id":"{TIER_SCALAR_BASELINE}"}}"#);
    let reg_resp = http_request(addr, "POST", "/api/hotswap", None, Some(&reg_body)).await;
    assert!(
        reg_resp.status_line.contains("400 Bad Request"),
        "downgrading from avx512-superopt to scalar-baseline must fail closed with ERR_HOTSWAP_REGRESSION"
    );

    // 7. POST /api/teleport (Node-A -> Node-B, then Node-B -> Node-A)
    let tp1_resp = http_request(addr, "POST", "/api/teleport", None, Some("{}")).await;
    assert!(tp1_resp.status_line.contains("200 OK"));
    let tp1_json: TeleportResponse =
        serde_json::from_slice(&tp1_resp.body).expect("parse teleport 1");
    assert!(tp1_json.ok);
    assert_eq!(tp1_json.teleport.from_node, "Node-A");
    assert_eq!(tp1_json.teleport.to_node, "Node-B");
    assert!(tp1_json.teleport.split_brain_rejected);
    assert_eq!(
        tp1_json.teleport.split_brain_error_code,
        ERR_SIP_TRANSFERRED
    );
    assert_eq!(tp1_json.teleport.integrity_check, "ok");
    assert_eq!(tp1_json.state.active_node, "Node-B");

    let tp2_resp = http_request(addr, "POST", "/api/teleport", None, Some("{}")).await;
    assert!(tp2_resp.status_line.contains("200 OK"));
    let tp2_json: TeleportResponse =
        serde_json::from_slice(&tp2_resp.body).expect("parse teleport 2");
    assert!(tp2_json.ok);
    assert_eq!(tp2_json.teleport.from_node, "Node-B");
    assert_eq!(tp2_json.teleport.to_node, "Node-A");
    assert_eq!(tp2_json.state.active_node, "Node-A");
    assert_eq!(
        tp2_json.state.teleports[0].id, tp2_json.teleport.id,
        "newest teleport must appear at index 0"
    );
    assert!(tp2_json.state.teleports.windows(2).all(|w| w[0].id > w[1].id));

    // 8. POST /api/autopilot toggle
    let ap_resp = http_request(
        addr,
        "POST",
        "/api/autopilot",
        None,
        Some(r#"{"enabled":true}"#),
    )
    .await;
    assert!(ap_resp.status_line.contains("200 OK"));
    let ap_json: AutopilotResponse =
        serde_json::from_slice(&ap_resp.body).expect("parse autopilot");
    assert!(ap_json.ok);
    assert!(ap_json.autopilot_enabled);

    let ap_off = http_request(
        addr,
        "POST",
        "/api/autopilot",
        None,
        Some(r#"{"enabled":false}"#),
    )
    .await;
    assert!(ap_off.status_line.contains("200 OK"));

    // 9. GET /api/db/download -> write to tempdir and verify with official `sqlite3`!
    let dl_resp = http_request(addr, "GET", "/api/db/download", None, None).await;
    assert!(dl_resp.status_line.contains("200 OK"));
    assert!(dl_resp.body.len() >= 8192);
    assert_eq!(&dl_resp.body[..16], b"SQLite format 3\0");

    let tmp_dl = std::env::temp_dir().join(format!(
        "noble-arena-download-verify-{}.db",
        std::process::id()
    ));
    fs::write(&tmp_dl, &dl_resp.body).expect("write downloaded db");
    let ic = run_official_sqlite3_integrity_check(&tmp_dl).expect("sqlite3 check downloaded db");
    let _ = fs::remove_file(&tmp_dl);
    assert_eq!(ic, "ok");

    server.shutdown().await;
    http_cluster.shutdown().await;
}
