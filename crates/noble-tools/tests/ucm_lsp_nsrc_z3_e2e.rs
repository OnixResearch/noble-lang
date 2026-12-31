#![forbid(unsafe_code)]
//! Noble v1.3.0 Track D End-to-End Tests:
//! - Live `.nsrc` diagnostics in `noble ucm lsp` (exact `(line, col)` for frozen parent,
//!   non-exhaustive match, recursion, duplicate enum discriminants)
//! - Live bounded Z3 `QF_BV` counterexample diagnostics (`E_Z3_COUNTEREXAMPLE`) & hover markdown
//!   plus graceful degradation when Z3 is absent
//! - `.nsrc` `textDocument/codeAction` quick-actions (`Auto-prove` & `Optimize`)
//! - Seamless `noble ucm add` ingestion of `.nsrc` files into CAS `NFD1` storage

use std::fs;
use std::io::{Cursor, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::structured_frontend::{
    E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT, E_STRUCTURED_NONEXHAUSTIVE_MATCH,
    E_STRUCTURED_PARENT_FROZEN, E_STRUCTURED_RECURSION_FORBIDDEN,
};
use noble_tools::ucm_cli::run_ucm_cli;
use noble_tools::ucm_lsp::{run_lsp_session, E_Z3_COUNTEREXAMPLE, LSP_DIAGNOSTIC_SOURCE};
use noble_tools::z3_contract_oracle::{discover_z3_binary, Z3OracleConfig};
use serde_json::{json, Value};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-lsp-nsrc-z3-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn frame_json(msg: &Value) -> Vec<u8> {
    let body = serde_json::to_vec(msg).expect("encode JSON-RPC message");
    let mut out = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(&body);
    out
}

fn parse_lsp_frames(raw: &[u8]) -> Vec<Value> {
    let mut cursor = 0usize;
    let mut messages = Vec::new();
    while cursor < raw.len() {
        let rest = &raw[cursor..];
        let sep = rest
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .expect("valid LSP CRLFCRLF separator");
        let header_str = std::str::from_utf8(&rest[..sep]).expect("UTF-8 LSP headers");
        let mut content_len: Option<usize> = None;
        for line in header_str.split("\r\n") {
            if let Some((name, val)) = line.split_once(':') {
                if name.trim().eq_ignore_ascii_case("content-length") {
                    content_len =
                        Some(val.trim().parse::<usize>().expect("decimal Content-Length"));
                }
            }
        }
        let body_len = content_len.expect("Content-Length header");
        let body_start = cursor + sep + 4;
        let body_end = body_start + body_len;
        let val: Value =
            serde_json::from_slice(&raw[body_start..body_end]).expect("valid JSON-RPC body");
        messages.push(val);
        cursor = body_end;
    }
    messages
}

fn run_in_memory_session(store_dir: &Path, requests: &[Value]) -> Vec<Value> {
    let mut input_bytes = Vec::new();
    for msg in requests {
        input_bytes.extend_from_slice(&frame_json(msg));
    }
    let mut reader = Cursor::new(input_bytes);
    let mut output_bytes = Vec::new();
    run_lsp_session(&mut reader, &mut output_bytes, store_dir, "main")
        .expect("in-memory LSP session must succeed");
    parse_lsp_frames(&output_bytes)
}

fn init_and_shutdown_wrap(mut middle: Vec<Value>) -> Vec<Value> {
    let mut seq = vec![
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "processId": null, "rootUri": null, "capabilities": {} }
        }),
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
    ];
    seq.append(&mut middle);
    seq.push(json!({ "jsonrpc": "2.0", "id": 999, "method": "shutdown", "params": null }));
    seq.push(json!({ "jsonrpc": "2.0", "method": "exit", "params": null }));
    seq
}

fn find_diagnostics_for_uri<'a>(msgs: &'a [Value], uri: &str) -> Vec<&'a Value> {
    msgs.iter()
        .filter(|m| {
            m.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
                && m["params"]["uri"].as_str() == Some(uri)
        })
        .collect()
}

fn find_response_by_id<'a>(msgs: &'a [Value], id: i64) -> &'a Value {
    msgs.iter()
        .find(|m| m.get("id").and_then(Value::as_i64) == Some(id))
        .expect("expected JSON-RPC response by id")
}

#[test]
fn lsp_nsrc_valid_zero_errors_and_invalid_exact_line_col_diagnostics_and_code_actions() {
    let tmp = TempDirGuard::create("nsrc-diags");
    let store = tmp.path().join("store");
    let store_s = store.to_str().expect("utf8 store path");
    run_ucm_cli(&[
        "init".to_string(),
        "--store".to_string(),
        store_s.to_string(),
    ])
    .expect("ucm init");

    let valid_nsrc = "\
enum Tag {
    Ping = 1,
    Get = 2,
}
fn handle_tag(tag: u64) -> i64 {
    let mut out = 0;
    match tag {
        Tag::Ping => { out = 11; },
        Tag::Get => { out = 22; },
        _ => { out = 0; },
    }
    return out;
}
";

    // Line 4 (1-based) => 0-based line 3, col 9 (`buf[0] = 1;` starts at col 9, 0-based char 8).
    let frozen_parent_nsrc = "\
@pre writable_const(buf, 32)
fn bad_frozen(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 16) { |left, right|
        buf[0] = 1;
        left[0] = 2;
        right[0] = 3;
    }
    return 0;
}
";

    // Line 7 (1-based) => 0-based line 6 (`match tag {` starts at col 5, 0-based char 4).
    let nonexhaustive_nsrc = "\
enum Tag {
    Ping = 1,
    Get = 2,
    Set = 3,
}
fn bad_match(tag: u64) -> i64 {
    let mut out = 0;
    match tag {
        Tag::Ping => { out = 1; },
        Tag::Get => { out = 2; },
    }
    return out;
}
";

    // Line 2 (1-based) => 0-based line 1 (`return call loop_self(x);`).
    let recursive_nsrc = "\
fn loop_self(x: u64) -> i64 {
    return call loop_self(x);
}
";

    let dup_enum_nsrc = "\
enum Bad {
    A = 7,
    B = 7,
}
fn ok(x: u64) -> i64 { return x; }
";

    let uri_valid = "file:///workspace/valid.nsrc";
    let uri_frozen = "file:///workspace/frozen.nsrc";
    let uri_match = "file:///workspace/nonexhaustive.nsrc";
    let uri_rec = "file:///workspace/recursive.nsrc";
    let uri_dup = "file:///workspace/dup_enum.nsrc";

    let msgs = run_in_memory_session(
        &store,
        &init_and_shutdown_wrap(vec![
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_valid, "languageId": "nsrc", "version": 1, "text": valid_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 10,
                "method": "textDocument/codeAction",
                "params": {
                    "textDocument": { "uri": uri_valid },
                    "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 5, "character": 0 } },
                    "context": { "diagnostics": [] }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_frozen, "languageId": "nsrc", "version": 1, "text": frozen_parent_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_match, "languageId": "nsrc", "version": 1, "text": nonexhaustive_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_rec, "languageId": "nsrc", "version": 1, "text": recursive_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_dup, "languageId": "nsrc", "version": 1, "text": dup_enum_nsrc }
                }
            }),
        ]),
    );

    // 1. Valid `.nsrc` -> 0 diagnostics!
    let valid_pub = find_diagnostics_for_uri(&msgs, uri_valid);
    assert_eq!(valid_pub.len(), 1);
    assert_eq!(
        valid_pub[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array")
            .len(),
        0,
        "valid .nsrc must emit 0 diagnostics"
    );

    // 2. `.nsrc` codeActions include Auto-prove and Optimize quick-actions with execution_admitted=false!
    let ca_resp = find_response_by_id(&msgs, 10);
    let actions = ca_resp["result"].as_array().expect("codeAction array");
    let titles: Vec<&str> = actions.iter().filter_map(|a| a["title"].as_str()).collect();
    assert!(
        titles.contains(&"Auto-prove via noble ucm prove --auto"),
        "missing Auto-prove codeAction in {titles:?}"
    );
    assert!(
        titles.contains(&"Optimize via noble evolve --synthesize"),
        "missing Optimize codeAction in {titles:?}"
    );
    for act in actions {
        if let Some(args) = act["command"]["arguments"].as_array() {
            for arg in args {
                if let Some(obj) = arg.as_object() {
                    if let Some(adm) = obj.get("execution_admitted") {
                        assert_eq!(adm, &Value::Bool(false));
                    }
                }
            }
        }
    }

    // 3. Frozen parent -> exact line 3 (0-based), col 8 (0-based), E_STRUCTURED_PARENT_FROZEN!
    let frozen_pub = find_diagnostics_for_uri(&msgs, uri_frozen);
    let frozen_diags = frozen_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("frozen diagnostics");
    assert_eq!(frozen_diags.len(), 1);
    assert_eq!(frozen_diags[0]["code"], E_STRUCTURED_PARENT_FROZEN);
    assert_eq!(frozen_diags[0]["source"], LSP_DIAGNOSTIC_SOURCE);
    assert_eq!(frozen_diags[0]["range"]["start"]["line"], 3);
    assert_eq!(frozen_diags[0]["range"]["start"]["character"], 8);

    // 4. Non-exhaustive match -> exact line 7 (0-based), col 4 (0-based), E_STRUCTURED_NONEXHAUSTIVE_MATCH!
    let match_pub = find_diagnostics_for_uri(&msgs, uri_match);
    let match_diags = match_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("match diagnostics");
    assert_eq!(match_diags.len(), 1);
    assert_eq!(match_diags[0]["code"], E_STRUCTURED_NONEXHAUSTIVE_MATCH);
    assert_eq!(match_diags[0]["range"]["start"]["line"], 7);
    assert_eq!(match_diags[0]["range"]["start"]["character"], 4);

    // 5. Recursion -> exact line 1 (0-based), E_STRUCTURED_RECURSION_FORBIDDEN!
    let rec_pub = find_diagnostics_for_uri(&msgs, uri_rec);
    let rec_diags = rec_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("recursion diagnostics");
    assert_eq!(rec_diags.len(), 1);
    assert_eq!(rec_diags[0]["code"], E_STRUCTURED_RECURSION_FORBIDDEN);
    assert_eq!(rec_diags[0]["range"]["start"]["line"], 1);

    // 6. Duplicate enum discriminant -> E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT!
    let dup_pub = find_diagnostics_for_uri(&msgs, uri_dup);
    let dup_diags = dup_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("dup enum diagnostics");
    assert_eq!(dup_diags.len(), 1);
    assert_eq!(
        dup_diags[0]["code"],
        E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT
    );
    assert_eq!(dup_diags[0]["range"]["start"]["line"], 2);
}

#[test]
fn lsp_live_z3_counterexample_in_diagnostics_and_hover_and_graceful_degradation() {
    let tmp = TempDirGuard::create("nsrc-z3");
    let store = tmp.path().join("store");
    let store_s = store.to_str().expect("utf8 store path");
    run_ucm_cli(&[
        "init".to_string(),
        "--store".to_string(),
        store_s.to_string(),
    ])
    .expect("ucm init");

    // Buggy contract: `@pre(x < 100)` + `@post(ret > x)` on `x + y` fails when y == 0 or on wraparound!
    let buggy_nsrc = "\
@pre(x < 100)
@post(ret > x)
fn buggy_add(x: u64, y: u64) -> u64 {
    return x + y;
}
";

    // Valid contract: `x < 100 && y < 100` implies `x + y >= x` (no 64-bit wraparound).
    let sound_nsrc = "\
@pre(x < 100 && y < 100)
@post(ret >= x)
fn safe_add(x: u64, y: u64) -> u64 {
    return x + y;
}
";

    let uri_buggy = "file:///workspace/buggy_add.nsrc";
    let uri_sound = "file:///workspace/safe_add.nsrc";

    let z3_available = discover_z3_binary(&Z3OracleConfig::new()).is_some();
    assert!(
        z3_available,
        "live Z3 binary must be discoverable via NOBLE_Z3_BIN, VERUS_Z3_PATH, or PATH for live Z3 LSP test"
    );

    let msgs = run_in_memory_session(
        &store,
        &init_and_shutdown_wrap(vec![
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_buggy, "languageId": "nsrc", "version": 1, "text": buggy_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 20,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri_buggy },
                    "position": { "line": 2, "character": 5 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri_sound, "languageId": "nsrc", "version": 1, "text": sound_nsrc }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 21,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri_sound },
                    "position": { "line": 2, "character": 5 }
                }
            }),
        ]),
    );

    // Buggy contract must emit live E_Z3_COUNTEREXAMPLE on line 1 (`@post(ret > x)`)!
    let buggy_pub = find_diagnostics_for_uri(&msgs, uri_buggy);
    let buggy_diags = buggy_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("buggy z3 diagnostics");
    assert_eq!(buggy_diags.len(), 1);
    assert_eq!(buggy_diags[0]["code"], E_Z3_COUNTEREXAMPLE);
    assert_eq!(buggy_diags[0]["range"]["start"]["line"], 1);
    let diag_msg = buggy_diags[0]["message"].as_str().expect("diag message");
    assert!(
        diag_msg.contains("ret > %x") && diag_msg.contains("%x =") && diag_msg.contains("%y ="),
        "expected concrete counterexample bindings in diagnostic: {diag_msg}"
    );
    assert!(diag_msg.contains("execution_admitted=false"));

    // Hover markdown on buggy doc must surface the Z3 counterexample & untrusted boundary!
    let hover_buggy = find_response_by_id(&msgs, 20);
    let hover_md = hover_buggy["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown");
    assert!(hover_md.contains("Live Z3 QF_BV Contract Check"));
    assert!(hover_md.contains(E_Z3_COUNTEREXAMPLE));
    assert!(hover_md.contains("%x ="));
    assert!(hover_md.contains("**trusted**: `false`"));
    assert!(hover_md.contains("**execution_admitted**: `false`"));

    // Sound contract must emit 0 diagnostics and report `unsat_hint_only` in hover!
    let sound_pub = find_diagnostics_for_uri(&msgs, uri_sound);
    let sound_diags = sound_pub[0]["params"]["diagnostics"]
        .as_array()
        .expect("sound z3 diagnostics");
    assert_eq!(
        sound_diags.len(),
        0,
        "sound contract must emit 0 diagnostics, got {sound_diags:?}"
    );
    let hover_sound = find_response_by_id(&msgs, 21);
    let sound_md = hover_sound["result"]["contents"]["value"]
        .as_str()
        .expect("sound hover markdown");
    assert!(sound_md.contains("unsat_hint_only"));
    assert!(sound_md.contains("**trusted**: `false`"));

    // Graceful degradation when Z3 binary is completely absent (spawned CLI with empty PATH).
    let mut child = Command::new(noble_bin())
        .args(["ucm", "lsp", "--store", store_s])
        .env_clear()
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noble ucm lsp without Z3");
    {
        let stdin = child.stdin.as_mut().expect("child stdin");
        for msg in init_and_shutdown_wrap(vec![json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri_buggy, "languageId": "nsrc", "version": 1, "text": buggy_nsrc }
            }
        })]) {
            stdin
                .write_all(&frame_json(&msg))
                .expect("write LSP frame to child");
        }
    }
    let out = child.wait_with_output().expect("wait child lsp");
    assert!(
        out.status.success(),
        "LSP must degrade cleanly without Z3, stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let degraded_msgs = parse_lsp_frames(&out.stdout);
    let degraded_pub = find_diagnostics_for_uri(&degraded_msgs, uri_buggy);
    assert_eq!(degraded_pub.len(), 1);
    assert_eq!(
        degraded_pub[0]["params"]["diagnostics"]
            .as_array()
            .expect("degraded diagnostics")
            .len(),
        0,
        "absent Z3 must degrade cleanly with 0 panics and 0 false error diagnostics"
    );
}

#[test]
fn ucm_add_ingests_nsrc_file_into_nfd1_cas_store_and_projects_canonical_nssa() {
    let tmp = TempDirGuard::create("ucm-add-nsrc");
    let store = tmp.path().join("store");
    let store_s = store.to_str().expect("utf8 store path");
    let nsrc_file = tmp.path().join("wire_tag.nsrc");
    let nsrc_src = r#"
enum Op {
    Add = 1,
    Xor = 2,
}

fn eval_op(op: u64, a: u64, b: u64) -> i64 {
    let mut out = 0;
    match op {
        Op::Add => { out = a + b; },
        Op::Xor => { out = a ^ b; },
        _ => { out = 0; },
    }
    return out;
}
"#;
    fs::write(&nsrc_file, nsrc_src).expect("write .nsrc file");

    let init_out = Command::new(noble_bin())
        .args(["ucm", "init", "--store", store_s, "--json"])
        .output()
        .expect("run noble ucm init");
    assert!(init_out.status.success());

    let add_out = Command::new(noble_bin())
        .args([
            "ucm",
            "add",
            nsrc_file.to_str().expect("utf8 nsrc path"),
            "--as",
            "wire.eval_op",
            "--store",
            store_s,
            "--json",
        ])
        .output()
        .expect("run noble ucm add on .nsrc");
    assert!(
        add_out.status.success(),
        "ucm add .nsrc failed: stderr={}",
        String::from_utf8_lossy(&add_out.stderr)
    );
    let add_json: Value =
        serde_json::from_slice(&add_out.stdout).expect("parse ucm add JSON report");
    assert_eq!(add_json["ok"], true);
    assert_eq!(add_json["path"], "wire.eval_op");
    assert_eq!(add_json["source_kind"], "nsrc");
    assert_eq!(add_json["execution_admitted"], false);
    let src_digest = add_json["structured_source_blake3"]
        .as_str()
        .expect("structured_source_blake3");
    assert_eq!(src_digest.len(), 64);

    // Project stored NFD1 term back out via `noble ucm view` and confirm valid canonical `.nssa`!
    let view_out = Command::new(noble_bin())
        .args([
            "ucm",
            "view",
            "wire.eval_op",
            "--store",
            store_s,
            "--style",
            "nssa",
            "--json",
        ])
        .output()
        .expect("run noble ucm view");
    assert!(view_out.status.success());
    let view_json: Value =
        serde_json::from_slice(&view_out.stdout).expect("parse ucm view JSON report");
    assert_eq!(view_json["ok"], true);
    assert_eq!(view_json["dag_root"], add_json["dag_root"]);
    assert_eq!(view_json["execution_admitted"], false);
    let rendered = view_json["rendered"].as_str().expect("rendered nssa");
    assert!(rendered.contains("i64.add"));
    assert!(rendered.contains("i64.xor"));
}

#[test]
fn lsp_live_z3_runs_on_did_open_and_did_save_only_while_did_change_clears_stale_fast() {
    let tmp = TempDirGuard::create("nssa-z3-change-save");
    let store = tmp.path().join("store");
    let store_s = store.to_str().expect("utf8 store path");
    run_ucm_cli(&[
        "init".to_string(),
        "--store".to_string(),
        store_s.to_string(),
    ])
    .expect("ucm init");

    assert!(
        discover_z3_binary(&Z3OracleConfig::new()).is_some(),
        "live Z3 binary must be discoverable via NOBLE_Z3_BIN, VERUS_Z3_PATH, or PATH"
    );

    let buggy_nssa = "\
@ensures ret > %x
fn inc_wrap(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
";
    let still_buggy_nssa = "\
@ensures ret > %x
fn inc_wrap(%x: u64) -> u64 {
  %c2 = const 2
  %r = i64.add %x, %c2
  ret %r
}
";
    let fixed_nssa = "\
@requires %x < 1000
@ensures ret > %x
fn inc_wrap(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
";
    let uri = "file:///workspace/inc_wrap.nssa";
    let msgs = run_in_memory_session(
        &store,
        &init_and_shutdown_wrap(vec![
            // 1. didOpen (buggy) -> runs live Z3 and emits E_Z3_COUNTEREXAMPLE.
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": { "uri": uri, "languageId": "nssa", "version": 1, "text": buggy_nssa }
                }
            }),
            // 2. didChange (still buggy) -> MUST NOT run Z3 synchronously; clears stale Z3 diag fast!
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": { "uri": uri, "version": 2 },
                    "contentChanges": [{ "text": still_buggy_nssa }]
                }
            }),
            // 3. didSave (still buggy) -> re-runs live Z3 and emits E_Z3_COUNTEREXAMPLE again!
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didSave",
                "params": {
                    "textDocument": { "uri": uri },
                    "text": still_buggy_nssa
                }
            }),
            // 4. didChange (fixed) -> fast parse clears stale Z3 diag immediately.
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": { "uri": uri, "version": 3 },
                    "contentChanges": [{ "text": fixed_nssa }]
                }
            }),
            // 5. didSave (fixed) -> re-runs live Z3, 0 error diagnostics and hover reports unsat_hint_only!
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didSave",
                "params": {
                    "textDocument": { "uri": uri },
                    "text": fixed_nssa
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 42,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 2, "character": 5 }
                }
            }),
        ]),
    );

    let pubs = find_diagnostics_for_uri(&msgs, uri);
    assert_eq!(pubs.len(), 5);

    // 1. didOpen: live Z3 counterexample emitted.
    let d1 = pubs[0]["params"]["diagnostics"]
        .as_array()
        .expect("didOpen diagnostics");
    assert_eq!(d1.len(), 1);
    assert_eq!(d1[0]["code"], E_Z3_COUNTEREXAMPLE);
    let msg1 = d1[0]["message"].as_str().expect("counterexample message");
    assert!(
        msg1.contains("18446744073709551615"),
        "expected u64::MAX wraparound counterexample in {msg1}"
    );

    // 2. didChange (still buggy): MUST clear stale Z3 diagnostic without invoking Z3 synchronously!
    let d2 = pubs[1]["params"]["diagnostics"]
        .as_array()
        .expect("didChange diagnostics");
    assert_eq!(
        d2.len(),
        0,
        "didChange must NOT run Z3 synchronously and must clear stale Z3 diag fast, got {d2:?}"
    );

    // 3. didSave (still buggy): re-runs live Z3 and emits E_Z3_COUNTEREXAMPLE!
    let d3 = pubs[2]["params"]["diagnostics"]
        .as_array()
        .expect("didSave buggy diagnostics");
    assert_eq!(d3.len(), 1);
    assert_eq!(d3[0]["code"], E_Z3_COUNTEREXAMPLE);

    // 4. didChange (fixed): clears stale Z3 diag fast.
    let d4 = pubs[3]["params"]["diagnostics"]
        .as_array()
        .expect("didChange fixed diagnostics");
    assert_eq!(d4.len(), 0);

    // 5. didSave (fixed): 0 error diagnostics (no E_Z3_COUNTEREXAMPLE) + hover reports unsat_hint_only!
    let d5 = pubs[4]["params"]["diagnostics"]
        .as_array()
        .expect("didSave fixed diagnostics");
    assert!(
        !d5.iter().any(|d| d["code"] == E_Z3_COUNTEREXAMPLE),
        "fixed contract on didSave must not emit E_Z3_COUNTEREXAMPLE, got {d5:?}"
    );
    assert!(
        !d5.iter().any(|d| d["severity"] == 1),
        "fixed contract on didSave must emit 0 error diagnostics, got {d5:?}"
    );
    let hover = find_response_by_id(&msgs, 42);
    let hover_md = hover["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown after didSave");
    assert!(hover_md.contains("unsat_hint_only"));
}
