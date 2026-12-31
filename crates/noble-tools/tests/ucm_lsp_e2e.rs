#![forbid(unsafe_code)]
//! Comprehensive end-to-end integration tests for `noble ucm lsp`
//! (bounded stdio JSON-RPC 2.0 LSP server over Noble's content-addressed UCM store).

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, BufReader, Cursor, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{AtomicWorldRootRef, LocalOfflineStore};
use noble_store_core::merkle_world::{
    commit_world_root, hamt_get, pareto_frontier_key, ParetoCandidate, ParetoCandidateMetrics,
    ParetoFrontierTable, WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_tools::ucm_cli::{run_ucm_cli, E_NUCM_AMBIGUOUS_HASH, E_NUCM_IO, E_NUCM_REMOTE_TAMPER};
use noble_tools::ucm_lsp::{
    run_lsp_session, E_NUCM_LSP_CAPACITY, E_NUCM_LSP_FRAME_TOO_LARGE, E_NUCM_LSP_PROTOCOL,
    E_NUCM_LSP_UNCLEAN_EXIT, LSP_DIAGNOSTIC_SOURCE, LSP_SERVER_NAME, MAX_LSP_CODE_ACTIONS,
    MAX_LSP_CODE_ACTION_KIND_BYTES, MAX_LSP_CODE_ACTION_ONLY_KINDS, MAX_LSP_DOC_BYTES,
    MAX_LSP_HEADER_LINE_BYTES, MAX_LSP_INLAY_HASH_SCANS, MAX_LSP_INLAY_HINTS,
    MAX_LSP_MESSAGE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::store_linked::StoreCasNode;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::{json, Value};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-lsp-e2e-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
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

const NSSA_ADD_VALID: &str = "\
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_ADD_BROKEN: &str = "\
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.not_a_real_op %a, %b
  ret %s
}
";

const NSSA_CALLER_VALID: &str = "\
fn double_add(%x: i64, %y: i64) -> i64 {
  %t = i64.add %x, %y
  %out = i64.add %t, %t
  ret %out
}
";

const NSSA_XOR_VALID: &str = "\
fn xor_pair(%a: i64, %b: i64) -> i64 {
  %out = i64.xor %a, %b
  ret %out
}
";

fn frame_json(msg: &Value) -> Vec<u8> {
    let body = serde_json::to_vec(msg).expect("encode JSON-RPC message");
    frame_raw(&body)
}

fn frame_raw(body: &[u8]) -> Vec<u8> {
    let mut out = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(body);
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
            .expect("valid LSP CRLFCRLF header terminator");
        let header_str = std::str::from_utf8(&rest[..sep]).expect("UTF-8 LSP headers");
        let mut content_len: Option<usize> = None;
        for line in header_str.split("\r\n") {
            if let Some((k, v)) = line.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    content_len = Some(v.trim().parse::<usize>().expect("decimal content-length"));
                }
            }
        }
        let len = content_len.expect("Content-Length header present");
        let body_start = cursor + sep + 4;
        let body_end = body_start + len;
        assert!(body_end <= raw.len(), "truncated LSP body in output");
        let val: Value =
            serde_json::from_slice(&raw[body_start..body_end]).expect("valid JSON in LSP frame");
        messages.push(val);
        cursor = body_end;
    }
    messages
}

fn run_ucm_in_proc(args: &[&str]) {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
    run_ucm_cli(&owned).expect("run_ucm_cli should succeed");
}

fn run_ucm_json_cmd(args: &[&str]) -> Value {
    let out = Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .output()
        .expect("execute noble ucm");
    assert!(
        out.status.success(),
        "noble ucm {:?} failed: stdout={} stderr={}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse ucm JSON output")
}

fn build_minimal_nld1_delta(root_name: &str) -> Vec<u8> {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    let base_decl_names = std::collections::BTreeSet::from(["NobleBaseId".to_string()]);
    let mut full = String::from(base_ndjson);
    let mut prev_id: u32 = 0;
    for (step, seg) in root_name.split('.').enumerate() {
        let next_id = 10u32 + (step as u32);
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
    }
    full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
        .expect("encode NLD1 delta")
}

fn build_structural_npkg_for_spec(spec_id: &Blake3Hex32, tag: &str) -> Vec<u8> {
    let code = [0x90u8, 0x90u8, 0x90u8, 0xc3u8];
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(&code);

    let contract = *Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes()).as_bytes();
    let abi = *Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes()).as_bytes();
    let target_root = format!("Noble.Lsp.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_lsp_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *spec_id.as_bytes(),
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: contract,
        abi_id: abi,
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build structural .npkg v3")
}

#[test]
fn lsp_test1_full_lifecycle_and_live_diagnostics() {
    let dir = TempDirGuard::create("lifecycle");
    let store_dir = dir.path().join("empty_store");

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "processId": null, "rootUri": null, "capabilities": {} }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///scratch/add.nssa",
                "languageId": "nssa",
                "version": 1,
                "text": NSSA_ADD_VALID
            }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": "file:///scratch/add.nssa", "version": 2 },
            "contentChanges": [{ "text": NSSA_ADD_BROKEN }]
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didSave",
        "params": {
            "textDocument": { "uri": "file:///scratch/add.nssa" },
            "text": NSSA_ADD_VALID
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "noble/unknownMethod",
        "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didClose",
        "params": { "textDocument": { "uri": "file:///scratch/add.nssa" } }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "shutdown"
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "exit"
    })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("clean LSP lifecycle should succeed");

    let frames = parse_lsp_frames(&output);
    assert_eq!(frames.len(), 7, "expected 7 frames: {frames:?}");

    // 1. initialize response
    assert_eq!(frames[0]["id"], 1);
    assert_eq!(frames[0]["result"]["serverInfo"]["name"], LSP_SERVER_NAME);
    assert_eq!(frames[0]["result"]["capabilities"]["hoverProvider"], true);
    assert_eq!(
        frames[0]["result"]["capabilities"]["definitionProvider"],
        true
    );
    assert_eq!(
        frames[0]["result"]["capabilities"]["workspaceSymbolProvider"],
        true
    );
    assert_eq!(
        frames[0]["result"]["capabilities"]["textDocumentSync"]["change"],
        1
    );
    assert_eq!(
        frames[0]["result"]["capabilities"]["textDocumentSync"]["save"]["includeText"],
        true
    );

    // 2. didOpen valid .nssa -> 0 diagnostics
    assert_eq!(frames[1]["method"], "textDocument/publishDiagnostics");
    assert_eq!(frames[1]["params"]["uri"], "file:///scratch/add.nssa");
    assert_eq!(
        frames[1]["params"]["diagnostics"]
            .as_array()
            .expect("arr")
            .len(),
        0
    );

    // 3. didChange broken .nssa -> >= 1 error diagnostic
    assert_eq!(frames[2]["method"], "textDocument/publishDiagnostics");
    let diags = frames[2]["params"]["diagnostics"].as_array().expect("arr");
    assert!(!diags.is_empty(), "broken .nssa must publish diagnostics");
    assert_eq!(diags[0]["severity"], 1);
    assert_eq!(diags[0]["source"], LSP_DIAGNOSTIC_SOURCE);
    assert_eq!(diags[0]["range"]["start"]["line"], 1);

    // 4. didSave fixed .nssa -> 0 diagnostics
    assert_eq!(frames[3]["method"], "textDocument/publishDiagnostics");
    assert_eq!(
        frames[3]["params"]["diagnostics"]
            .as_array()
            .expect("arr")
            .len(),
        0
    );

    // 5. unknown method -> -32601 MethodNotFound
    assert_eq!(frames[4]["id"], 2);
    assert_eq!(frames[4]["error"]["code"], -32601);

    // 6. didClose -> empty diagnostics
    assert_eq!(frames[5]["method"], "textDocument/publishDiagnostics");
    assert_eq!(
        frames[5]["params"]["diagnostics"]
            .as_array()
            .expect("arr")
            .len(),
        0
    );

    // 7. shutdown -> null result
    assert_eq!(frames[6]["id"], 3);
    assert!(frames[6]["result"].is_null());
}

#[test]
fn lsp_test2_hover_hash_path_buffer_callers_and_pareto() {
    let dir = TempDirGuard::create("hover");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");
    let add_path = dir.path().join("add.nssa");
    let caller_path = dir.path().join("caller.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add.nssa");
    fs::write(&caller_path, NSSA_CALLER_VALID).expect("write caller.nssa");

    let spec_hex = "a".repeat(64);
    let spec_id = Blake3Hex32::parse_hex(&spec_hex).expect("spec_id");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--doc",
        "Verified 64-bit addition kernel",
        "--json",
    ]);
    let add_dag_root = add_res["dag_root"].as_str().expect("dag_root").to_string();
    let add_sig = add_res["signature_digest"]
        .as_str()
        .expect("signature_digest")
        .to_string();
    let hash_prefix12 = &add_dag_root[..12];

    let _ = run_ucm_json_cmd(&[
        "add",
        caller_path.to_str().expect("utf8"),
        "--as",
        "app.double_add",
        "--store",
        store_s,
        "--callee-root",
        &add_dag_root,
        "--doc",
        "Caller invoking math.add",
        "--json",
    ]);

    // Populate a Pareto frontier entry and world_root.hex in the same store for math.add's spec_id.
    let npkg_bytes = build_structural_npkg_for_spec(&spec_id, "add_pareto");
    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg blob");
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, vec![], &[0])
        .expect("StoreCasNode");
    let proof_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify structural");
    let proof_digest = Blake3Hex32::from_bytes(*proof_view.proof_table_blake3());
    store
        .put_blob_verified(&proof_digest, proof_view.proof_table_slice())
        .expect("put proof blob");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 12,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("build unadmitted pareto candidate");
    let mut pareto_table = ParetoFrontierTable::empty();
    let _ = pareto_table
        .insert_candidate_unadmitted(&mut store, cand)
        .expect("insert pareto candidate");
    let world_snap = commit_world_root(
        &mut store,
        WorldRootCommitInput::genesis(None, pareto_table.root().cloned(), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world root ref");
    world_ref.swap_atomic(&world_snap).expect("swap world root");

    let doc_text = format!("// ref hash #{hash_prefix12} and path math.add\n{NSSA_ADD_VALID}");
    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///work/notes.nssa",
                "version": 1,
                "text": doc_text
            }
        }
    })));
    // Hover #1: on `#<hash_prefix12>` at line 0, col 14
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///work/notes.nssa" },
            "position": { "line": 0, "character": 14 }
        }
    })));
    // Hover #2: on `math.add` at line 0, col 36
    let math_col = doc_text.find("math.add").expect("math.add offset");
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///work/notes.nssa" },
            "position": { "line": 0, "character": math_col + 2 }
        }
    })));
    // Open clean valid `.nssa` buffer and hover on `add_v1` (line 0, col 4)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///work/clean.nssa",
                "version": 1,
                "text": NSSA_ADD_VALID
            }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///work/clean.nssa" },
            "position": { "line": 0, "character": 4 }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("hover session ok");

    let frames = parse_lsp_frames(&output);
    let hover_hash = frames
        .iter()
        .find(|f| f["id"] == 10)
        .expect("hover hash frame");
    let hover_path = frames
        .iter()
        .find(|f| f["id"] == 11)
        .expect("hover path frame");
    let hover_buf = frames
        .iter()
        .find(|f| f["id"] == 12)
        .expect("hover buffer frame");

    for (label, frame) in [
        ("hash", hover_hash),
        ("path", hover_path),
        ("buffer", hover_buf),
    ] {
        assert_eq!(
            frame["result"]["contents"]["kind"], "markdown",
            "{label} hover kind"
        );
        let md = frame["result"]["contents"]["value"]
            .as_str()
            .expect("markdown text");
        assert!(
            md.contains(&format!("#{add_dag_root}")),
            "{label} missing #dag_root: {md}"
        );
        assert!(
            md.contains(&add_sig),
            "{label} missing signature_digest: {md}"
        );
        assert!(md.contains(&spec_hex), "{label} missing spec_id: {md}");
        assert!(
            md.contains("app.double_add"),
            "{label} missing reverse-dep caller: {md}"
        );
        assert!(
            md.contains("npkg_v3"),
            "{label} missing .npkg v3 status: {md}"
        );
        assert!(
            md.contains("execution_admitted**: `false`")
                || md.contains("execution_admitted: false"),
            "{label} missing execution_admitted: false: {md}"
        );
        assert!(
            md.contains("x86_64-baseline"),
            "{label} missing Pareto multi-ISA frontier entry: {md}"
        );
    }
    let buf_md = hover_buf["result"]["contents"]["value"]
        .as_str()
        .expect("buf md");
    assert!(
        buf_md.contains("arity"),
        "buffer hover missing arity: {buf_md}"
    );
    assert!(
        buf_md.contains("dag_nodes"),
        "buffer hover missing dag_nodes: {buf_md}"
    );
}

#[test]
fn lsp_test3_definition_resolves_hash_path_and_null_unknown() {
    let dir = TempDirGuard::create("definition");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let dag_root = add_res["dag_root"].as_str().expect("dag_root");
    let prefix16 = &dag_root[..16];
    let expected_uri = format!("noble-ucm:///main/math.add#{prefix16}");

    let doc_text = format!("math.add #{prefix16} nonexistent.term\n");
    let hash_col = doc_text.find('#').expect("hash col");
    let unk_col = doc_text.find("nonexistent.term").expect("unk col");

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///def.nssa", "version": 1, "text": doc_text }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///def.nssa" },
            "position": { "line": 0, "character": 2 }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///def.nssa" },
            "position": { "line": 0, "character": hash_col + 3 }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///def.nssa" },
            "position": { "line": 0, "character": unk_col + 2 }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 5, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("def session ok");

    let frames = parse_lsp_frames(&output);
    let def_path = frames.iter().find(|f| f["id"] == 2).expect("def path");
    let def_hash = frames.iter().find(|f| f["id"] == 3).expect("def hash");
    let def_unk = frames.iter().find(|f| f["id"] == 4).expect("def unk");

    assert_eq!(def_path["result"]["uri"], expected_uri);
    assert_eq!(def_path["result"]["range"]["start"]["line"], 0);
    assert_eq!(def_hash["result"]["uri"], expected_uri);
    assert!(
        def_unk["result"].is_null(),
        "unknown symbol must return null"
    );
}

#[test]
fn lsp_test4_workspace_symbol_prefix_hash_and_all() {
    let dir = TempDirGuard::create("symbols");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let f_add = dir.path().join("add.nssa");
    let f_xor = dir.path().join("xor.nssa");
    fs::write(&f_add, NSSA_ADD_VALID).expect("write");
    fs::write(&f_xor, NSSA_XOR_VALID).expect("write");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        f_add.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--doc",
        "Sum two words",
        "--json",
    ]);
    let xor_res = run_ucm_json_cmd(&[
        "add",
        f_xor.to_str().expect("utf8"),
        "--as",
        "crypto.xor_pair",
        "--store",
        store_s,
        "--doc",
        "Bitwise mixing primitive",
        "--json",
    ]);
    let xor_prefix = &xor_res["dag_root"].as_str().expect("xor root")[..10];
    let add_prefix16 = &add_res["dag_root"].as_str().expect("add root")[..16];

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 2, "method": "workspace/symbol", "params": { "query": "math" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "workspace/symbol",
        "params": { "query": format!("#{xor_prefix}") }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 4, "method": "workspace/symbol", "params": { "query": "" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 5, "method": "workspace/symbol", "params": { "query": "mixing" }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 6, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("sym session ok");

    let frames = parse_lsp_frames(&output);
    let by_prefix = frames.iter().find(|f| f["id"] == 2).expect("prefix")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(by_prefix.len(), 1);
    assert_eq!(by_prefix[0]["name"], "math.add");
    assert_eq!(by_prefix[0]["kind"], 12);
    assert_eq!(by_prefix[0]["containerName"], "math");
    assert_eq!(
        by_prefix[0]["location"]["uri"],
        format!("noble-ucm:///main/math.add#{add_prefix16}")
    );

    let by_hash = frames.iter().find(|f| f["id"] == 3).expect("hash")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(by_hash.len(), 1);
    assert_eq!(by_hash[0]["name"], "crypto.xor_pair");

    let all_syms = frames.iter().find(|f| f["id"] == 4).expect("all")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(all_syms.len(), 2);

    let by_doc = frames.iter().find(|f| f["id"] == 5).expect("doc")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(by_doc.len(), 1);
    assert_eq!(by_doc[0]["name"], "crypto.xor_pair");
}

#[test]
fn lsp_test5_adversarial_fail_closed_controls() {
    let dir = TempDirGuard::create("adversarial");
    let store_dir = dir.path().join("store");

    // 5a. Oversized Content-Length (> 1 MiB) rejected fail-closed without OOM!
    let huge_len = MAX_LSP_MESSAGE_BYTES + 4096;
    let huge_frame = format!("Content-Length: {huge_len}\r\n\r\n{{}}");
    let mut reader = BufReader::new(Cursor::new(huge_frame.into_bytes()));
    let mut output = Vec::new();
    let err = run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect_err("oversized Content-Length must fail closed");
    assert_eq!(err.code, E_NUCM_LSP_FRAME_TOO_LARGE);
    let frames = parse_lsp_frames(&output);
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0]["error"]["code"], -32600);
    assert_eq!(
        frames[0]["error"]["data"]["error_code"],
        E_NUCM_LSP_FRAME_TOO_LARGE
    );

    // 5b. Duplicate Content-Length header rejected fail-closed.
    let dup_hdr = b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}";
    let mut reader = BufReader::new(Cursor::new(dup_hdr.to_vec()));
    let mut output = Vec::new();
    let err = run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect_err("duplicate Content-Length must fail closed");
    assert_eq!(err.code, E_NUCM_LSP_PROTOCOL);

    // 5c. Duplicate JSON keys + Unicode/emoji/OOB hover/definition + request after shutdown.
    let mut input = Vec::new();
    input.extend(frame_raw(
        br#"{"jsonrpc":"2.0","id":1,"method":"initialize","method":"shutdown"}"#,
    ));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///unicode.nssa",
                "version": 1,
                "text": "// 🚀🎉 αβγ math.add\n"
            }
        }
    })));
    // Hover mid-surrogate emoji (char=4), OOB char (9999), OOB line (9999)
    for (req_id, line, ch) in [(10, 0, 4), (11, 0, 9999), (12, 9999, 0)] {
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///unicode.nssa" },
                "position": { "line": line, "character": ch }
            }
        })));
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "id": req_id + 100,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": "file:///unicode.nssa" },
                "position": { "line": line, "character": ch }
            }
        })));
    }
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 50, "method": "shutdown" }),
    ));
    // Request after shutdown MUST return -32600 InvalidRequest
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 51, "method": "workspace/symbol", "params": { "query": "" }
    })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("session after duplicate key error recovers and shuts down cleanly");

    let frames = parse_lsp_frames(&output);
    // First response is duplicate key rejection
    assert_eq!(frames[0]["error"]["code"], -32600);
    // Unicode/OOB hovers and definitions return null without panicking
    for id in [10, 11, 12, 110, 111, 112] {
        let f = frames
            .iter()
            .find(|x| x["id"] == id)
            .expect("unicode frame");
        assert!(
            f["result"].is_null(),
            "expected null for id={id}, got {f:?}"
        );
    }
    let post_shutdown = frames
        .iter()
        .find(|x| x["id"] == 51)
        .expect("post-shutdown frame");
    assert_eq!(post_shutdown["error"]["code"], -32600);

    // 5d. `exit` without prior `shutdown` returns non-zero fail-closed error!
    let mut unclean = Vec::new();
    unclean.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    unclean.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut reader = BufReader::new(Cursor::new(unclean));
    let mut output = Vec::new();
    let err = run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect_err("exit without shutdown must return error");
    assert_eq!(err.code, E_NUCM_LSP_UNCLEAN_EXIT);
    assert_eq!(err.exit_code, 1);
}

#[test]
fn lsp_test6_e2e_run_ucm_cli_and_live_spawned_child_process() {
    let dir = TempDirGuard::create("e2e_live");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let f_callee = dir.path().join("callee.nssa");
    let f_caller = dir.path().join("caller.nssa");
    fs::write(&f_callee, NSSA_ADD_VALID).expect("write callee");
    fs::write(&f_caller, NSSA_CALLER_VALID).expect("write caller");

    // Populate store via in-process `run_ucm_cli`
    run_ucm_in_proc(&["init", "--store", store_s, "--branch", "dev"]);
    run_ucm_in_proc(&[
        "add",
        f_callee.to_str().expect("utf8"),
        "--as",
        "core.add",
        "--store",
        store_s,
        "--branch",
        "dev",
    ]);

    // Fetch callee dag_root via `noble ucm find --json` to wire caller reverse-dep
    let find_j = run_ucm_json_cmd(&[
        "find", "--store", store_s, "--branch", "dev", "--prefix", "core.add", "--json",
    ]);
    let callee_root = find_j["matches"][0]["dag_root"]
        .as_str()
        .expect("callee dag_root")
        .to_string();

    run_ucm_in_proc(&[
        "add",
        f_caller.to_str().expect("utf8"),
        "--as",
        "svc.double_add",
        "--store",
        store_s,
        "--branch",
        "dev",
        "--callee-root",
        &callee_root,
    ]);

    // Part A: Direct `run_lsp_session` verifies reverse-dep hover on `core.add`
    let mut session_in = Vec::new();
    session_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    session_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///ref.nssa",
                "version": 1,
                "text": "core.add\n"
            }
        }
    })));
    session_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///ref.nssa" },
            "position": { "line": 0, "character": 3 }
        }
    })));
    session_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    session_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(session_in.clone()));
    let mut out_in_proc = Vec::new();
    run_lsp_session(&mut reader, &mut out_in_proc, &store_dir, "dev")
        .expect("in-process run_lsp_session ok");
    let frames_a = parse_lsp_frames(&out_in_proc);
    let hover_a = frames_a.iter().find(|f| f["id"] == 2).expect("hover a");
    let md_a = hover_a["result"]["contents"]["value"]
        .as_str()
        .expect("md a");
    assert!(md_a.contains(&format!("#{callee_root}")));
    assert!(md_a.contains("svc.double_add"));
    assert!(md_a.contains("execution_admitted"));

    // Part B: Spawn real `noble ucm lsp --store <dir> --branch dev` child process over stdio pipes!
    let mut child = Command::new(noble_bin())
        .args(["ucm", "lsp", "--store", store_s, "--branch", "dev"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noble ucm lsp");
    {
        let mut child_stdin = child.stdin.take().expect("child stdin");
        child_stdin
            .write_all(&session_in)
            .expect("write framed LSP requests to child stdin");
    }
    let child_out = child.wait_with_output().expect("wait noble ucm lsp");
    assert!(
        child_out.status.success(),
        "noble ucm lsp child failed: stderr={}",
        String::from_utf8_lossy(&child_out.stderr)
    );
    let frames_b = parse_lsp_frames(&child_out.stdout);
    let hover_b = frames_b.iter().find(|f| f["id"] == 2).expect("hover b");
    let md_b = hover_b["result"]["contents"]["value"]
        .as_str()
        .expect("md b");
    assert!(md_b.contains(&format!("#{callee_root}")));
    assert!(md_b.contains("svc.double_add"));
}

#[test]
fn lsp_test7_lifecycle_pre_initialize_and_duplicate_initialize() {
    let dir = TempDirGuard::create("pre_init");
    let store_dir = dir.path().join("store");

    // 7a. Pre-initialize request -> -32002; pre-initialize notification ignored;
    //     valid initialize succeeds; duplicate initialize -> -32600.
    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "workspace/symbol",
        "params": { "query": "" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///ignored_before_init.nssa",
                "version": 1,
                "text": NSSA_ADD_BROKEN
            }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "initialize",
        "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "initialize",
        "params": {}
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("session with pre-init and duplicate init should shut down cleanly");

    let frames = parse_lsp_frames(&output);
    // No publishDiagnostics emitted for pre-initialize didOpen notification!
    assert_eq!(frames.len(), 4, "expected 4 response frames: {frames:?}");
    assert_eq!(frames[0]["id"], 1);
    assert_eq!(frames[0]["error"]["code"], -32002);
    assert_eq!(frames[1]["id"], 2);
    assert_eq!(frames[1]["result"]["serverInfo"]["name"], LSP_SERVER_NAME);
    assert_eq!(frames[2]["id"], 3);
    assert_eq!(frames[2]["error"]["code"], -32600);
    assert_eq!(frames[3]["id"], 4);
    assert!(frames[3]["result"].is_null());

    // 7b. `exit` before `initialize` exits uncleanly with exit code 1.
    let exit_only = frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" }));
    let mut reader = BufReader::new(Cursor::new(exit_only));
    let mut output = Vec::new();
    let err = run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect_err("exit before initialize must return unclean exit error");
    assert_eq!(err.code, E_NUCM_LSP_UNCLEAN_EXIT);
    assert_eq!(err.exit_code, 1);
}

#[test]
fn lsp_test8_tampered_snapshot_and_pareto_blobs_fail_closed() {
    let dir = TempDirGuard::create("tamper");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add.nssa");

    let spec_hex = "b".repeat(64);
    let spec_id = Blake3Hex32::parse_hex(&spec_hex).expect("spec_id");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);

    // Insert a Pareto frontier entry and commit world_root.hex.
    let npkg_bytes = build_structural_npkg_for_spec(&spec_id, "tamper_pareto");
    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, vec![], &[0])
        .expect("cas node");
    let proof_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify structural");
    let proof_digest = Blake3Hex32::from_bytes(*proof_view.proof_table_blake3());
    store
        .put_blob_verified(&proof_digest, proof_view.proof_table_slice())
        .expect("put proof blob");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 9,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("pareto cand");
    let mut pareto_table = ParetoFrontierTable::empty();
    let _ = pareto_table
        .insert_candidate_unadmitted(&mut store, cand)
        .expect("insert pareto");
    let world_snap = commit_world_root(
        &mut store,
        WorldRootCommitInput::genesis(None, pareto_table.root().cloned(), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world ref");
    world_ref.swap_atomic(&world_snap).expect("swap world root");

    // 8a. Tamper Pareto frontier blob on disk -> hover MUST fail closed with -32603 E_NUCM_REMOTE_TAMPER
    //     and NEVER silently claim `(structural_unadmitted only)`.
    let frontier_key = pareto_frontier_key(&spec_id, "x86_64-baseline");
    let frontier_blob_hash = hamt_get(&store, pareto_table.root(), &frontier_key)
        .expect("hamt_get")
        .expect("frontier blob exists");
    let frontier_blob_path = store_dir
        .join("blobs")
        .join(format!("{}.blob", frontier_blob_hash.to_hex()));
    let orig_frontier_bytes = fs::read(&frontier_blob_path).expect("read frontier blob");
    let mut tampered_frontier = orig_frontier_bytes.clone();
    tampered_frontier[0] ^= 0xff;
    fs::write(&frontier_blob_path, &tampered_frontier).expect("write tampered frontier");

    let mut pareto_in = Vec::new();
    pareto_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    pareto_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///pareto_tamper.nssa",
                "version": 1,
                "text": "math.add\n"
            }
        }
    })));
    pareto_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///pareto_tamper.nssa" },
            "position": { "line": 0, "character": 2 }
        }
    })));
    pareto_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    pareto_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(pareto_in));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("session handles tamper as RPC error");
    let frames = parse_lsp_frames(&output);
    let hover_err = frames.iter().find(|f| f["id"] == 2).expect("hover resp");
    assert_eq!(hover_err["error"]["code"], -32603, "got: {hover_err:?}");
    assert_eq!(
        hover_err["error"]["data"]["error_code"],
        E_NUCM_REMOTE_TAMPER
    );

    // Restore frontier blob, then tamper snapshot blob -> hover, definition, workspace/symbol ALL fail closed!
    fs::write(&frontier_blob_path, &orig_frontier_bytes).expect("restore frontier blob");
    let head_hex = fs::read_to_string(store_dir.join("ucm-branches").join("main.head"))
        .expect("read main.head")
        .trim()
        .to_string();
    let snap_blob_path = store_dir.join("blobs").join(format!("{head_hex}.blob"));
    let mut tampered_snap = fs::read(&snap_blob_path).expect("read snap blob");
    tampered_snap[0] ^= 0xff;
    fs::write(&snap_blob_path, &tampered_snap).expect("tamper snap blob");

    let mut snap_in = Vec::new();
    snap_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    snap_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///snap_tamper.nssa",
                "version": 1,
                "text": "math.add\n"
            }
        }
    })));
    snap_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///snap_tamper.nssa" },
            "position": { "line": 0, "character": 2 }
        }
    })));
    snap_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///snap_tamper.nssa" },
            "position": { "line": 0, "character": 2 }
        }
    })));
    snap_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "workspace/symbol",
        "params": { "query": "" }
    })));
    snap_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 13, "method": "shutdown" }),
    ));
    snap_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(snap_in));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("session reports snapshot tamper via RPC -32603");
    let frames = parse_lsp_frames(&output);
    for id in [10, 11, 12] {
        let resp = frames.iter().find(|f| f["id"] == id).expect("resp");
        assert_eq!(resp["error"]["code"], -32603, "id={id} resp={resp:?}");
        assert_eq!(
            resp["error"]["data"]["error_code"], E_NUCM_REMOTE_TAMPER,
            "id={id} resp={resp:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn lsp_test9_symlink_store_and_branch_head_rejected_fail_closed() {
    use std::os::unix::fs::symlink;

    let dir = TempDirGuard::create("symlink");
    let real_store = dir.path().join("real_store");
    let real_store_s = real_store.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");
    let _ = run_ucm_json_cmd(&["init", "--store", real_store_s, "--json"]);
    let _ = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        real_store_s,
        "--json",
    ]);

    // 9a. Symlink `--store` rejected immediately by run_lsp_session.
    let link_store = dir.path().join("link_store");
    symlink(&real_store, &link_store).expect("create symlink store");
    let mut reader = BufReader::new(Cursor::new(Vec::<u8>::new()));
    let mut output = Vec::new();
    let err = run_lsp_session(&mut reader, &mut output, &link_store, "main")
        .expect_err("symlink store must fail closed");
    assert_eq!(err.code, E_NUCM_IO);

    // 9b. Symlink `ucm-branches/main.head` rejected fail-closed with JSON-RPC -32603!
    let head_file = real_store.join("ucm-branches").join("main.head");
    let decoy_head = dir.path().join("decoy.head");
    fs::copy(&head_file, &decoy_head).expect("copy head");
    fs::remove_file(&head_file).expect("remove real head");
    symlink(&decoy_head, &head_file).expect("symlink head");

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "workspace/symbol",
        "params": { "query": "" }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &real_store, "main")
        .expect("session reports symlink head as RPC error");
    let frames = parse_lsp_frames(&output);
    let sym_resp = frames.iter().find(|f| f["id"] == 2).expect("sym resp");
    assert_eq!(sym_resp["error"]["code"], -32603, "got: {sym_resp:?}");
    assert_eq!(sym_resp["error"]["data"]["error_code"], E_NUCM_IO);
}

#[test]
fn lsp_test10_ambiguous_hash_uppercase_hash_and_double_hash_token() {
    let dir = TempDirGuard::create("ambiguous_hash");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);

    // Add distinct terms until two share the exact same first hex nibble (guaranteed <= 17 terms).
    let mut by_nibble: BTreeMap<char, (String, String, String)> = BTreeMap::new();
    let mut collision: Option<(char, (String, String, String), (String, String, String))> = None;
    for idx in 0..32u64 {
        let src = format!(
            "fn k_{idx}(%a: i64) -> i64 {{\n  %c = const {idx}\n  %r = i64.add %a, %c\n  ret %r\n}}\n"
        );
        let fpath = dir.path().join(format!("k_{idx}.nssa"));
        fs::write(&fpath, &src).expect("write kernel");
        let term_path = format!("pkg.k_{idx}");
        let res = run_ucm_json_cmd(&[
            "add",
            fpath.to_str().expect("utf8"),
            "--as",
            &term_path,
            "--store",
            store_s,
            "--json",
        ]);
        let dag_root = res["dag_root"].as_str().expect("dag_root").to_string();
        let nibble = dag_root.chars().next().expect("first nibble");
        if let Some(prev) = by_nibble.get(&nibble) {
            collision = Some((nibble, prev.clone(), (term_path, dag_root, src)));
            break;
        }
        by_nibble.insert(nibble, (term_path, dag_root, src));
    }
    let (nibble, (path_a, root_a, src_a), (path_b, _root_b, _src_b)) =
        collision.expect("pigeonhole guarantees nibble collision within 17 terms");
    let upper_prefix12 = root_a[..12].to_ascii_uppercase();
    let lower_prefix12 = &root_a[..12];
    let expected_uri_a = format!("noble-ucm:///main/{path_a}#{}", &root_a[..16]);

    // Open a valid .nssa document whose OWN dag_root starts with `nibble` (`src_a`),
    // to prove ambiguous `#{nibble}` NEVER falls through to the open buffer hover!
    let doc_text =
        format!("// ambig #{nibble} upper #{upper_prefix12} dbl ##{lower_prefix12}\n{src_a}");
    let ambig_col = doc_text.find(&format!("#{nibble}")).expect("ambig col") + 1;
    let upper_col = doc_text
        .find(&format!("#{upper_prefix12}"))
        .expect("upper col")
        + 3;
    let dbl_col = doc_text
        .find(&format!("##{lower_prefix12}"))
        .expect("dbl col")
        + 4;

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///ambig.nssa",
                "version": 1,
                "text": doc_text
            }
        }
    })));
    // 10a. Hover on ambiguous 1-char `#<nibble>` -> disambiguation hover (NOT open buffer!)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///ambig.nssa" },
            "position": { "line": 0, "character": ambig_col }
        }
    })));
    // 10b. Hover on uppercase `#<UPPER_PREFIX12>` -> resolves stored term `path_a`
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///ambig.nssa" },
            "position": { "line": 0, "character": upper_col }
        }
    })));
    // 10c. Definition on uppercase `#<UPPER_PREFIX12>` -> resolves `expected_uri_a`
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///ambig.nssa" },
            "position": { "line": 0, "character": upper_col }
        }
    })));
    // 10d. Hover on `##<lower_prefix12>` -> nearest-left `#` slices `#<lower_prefix12>` cleanly!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 13,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///ambig.nssa" },
            "position": { "line": 0, "character": dbl_col }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 14, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("ambiguous/uppercase hash session ok");
    let frames = parse_lsp_frames(&output);

    let ambig_md = frames.iter().find(|f| f["id"] == 10).expect("ambig hover")["result"]
        ["contents"]["value"]
        .as_str()
        .expect("ambig md");
    assert!(
        ambig_md.contains(E_NUCM_AMBIGUOUS_HASH),
        "must report E_NUCM_AMBIGUOUS_HASH: {ambig_md}"
    );
    assert!(ambig_md.contains(&path_a), "missing {path_a}: {ambig_md}");
    assert!(ambig_md.contains(&path_b), "missing {path_b}: {ambig_md}");
    assert!(
        !ambig_md.contains("Noble SSA Buffer"),
        "must NOT fall through to open buffer hover: {ambig_md}"
    );

    let upper_md = frames.iter().find(|f| f["id"] == 11).expect("upper hover")["result"]
        ["contents"]["value"]
        .as_str()
        .expect("upper md");
    assert!(upper_md.contains(&path_a), "upper hover: {upper_md}");
    assert!(
        upper_md.contains(&format!("#{root_a}")),
        "upper hover: {upper_md}"
    );

    let upper_def = frames.iter().find(|f| f["id"] == 12).expect("upper def");
    assert_eq!(upper_def["result"]["uri"], expected_uri_a);

    let dbl_md = frames.iter().find(|f| f["id"] == 13).expect("dbl hover")["result"]["contents"]
        ["value"]
        .as_str()
        .expect("dbl md");
    assert!(dbl_md.contains(&path_a), "double-hash hover: {dbl_md}");
    assert!(
        dbl_md.contains(&format!("#{root_a}")),
        "double-hash hover: {dbl_md}"
    );
}

#[test]
fn lsp_test11_modified_buffer_divergent_hash_no_identity_confusion() {
    let dir = TempDirGuard::create("divergent_hash");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");

    let spec_hex = "c".repeat(64);
    let spec_id = Blake3Hex32::parse_hex(&spec_hex).expect("spec_id");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add_v1",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let stored_dag_root = add_res["dag_root"].as_str().expect("dag_root").to_string();

    // Populate Pareto frontier for math.add_v1's spec_id.
    let npkg_bytes = build_structural_npkg_for_spec(&spec_id, "div_pareto");
    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, vec![], &[0])
        .expect("cas node");
    let proof_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify structural");
    let proof_digest = Blake3Hex32::from_bytes(*proof_view.proof_table_blake3());
    store
        .put_blob_verified(&proof_digest, proof_view.proof_table_slice())
        .expect("put proof blob");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 7,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("pareto cand");
    let mut pareto_table = ParetoFrontierTable::empty();
    let _ = pareto_table
        .insert_candidate_unadmitted(&mut store, cand)
        .expect("insert pareto");
    let world_snap = commit_world_root(
        &mut store,
        WorldRootCommitInput::genesis(None, pareto_table.root().cloned(), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world ref");
    world_ref.swap_atomic(&world_snap).expect("swap world root");

    // Modified buffer with SAME leaf name `add_v1` but DIFFERENT body (`i64.sub` instead of `i64.add`).
    let modified_nssa = "\
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.sub %a, %b
  ret %s
}
";
    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///edited_add_v1.nssa",
                "version": 1,
                "text": modified_nssa
            }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///edited_add_v1.nssa" },
            "position": { "line": 0, "character": 4 }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("divergent buffer session ok");

    let frames = parse_lsp_frames(&output);
    let md = frames.iter().find(|f| f["id"] == 2).expect("hover resp")["result"]["contents"]
        ["value"]
        .as_str()
        .expect("md");
    assert!(
        md.contains("uncommitted_edit_diverges_from_stored_term"),
        "must clearly mark divergent edit: {md}"
    );
    assert!(
        md.contains(&stored_dag_root),
        "must show stored_dag_root for contrast: {md}"
    );
    assert!(
        !md.contains(&spec_hex),
        "must NEVER attach stored spec_id to modified buffer hash: {md}"
    );
    assert!(
        !md.contains("Pareto Multi-ISA Frontier"),
        "must NEVER attach stored Pareto frontier to modified buffer hash: {md}"
    );
    assert!(
        !md.contains("x86_64-baseline"),
        "must NEVER leak stored ISA entry onto modified buffer hash: {md}"
    );
    assert!(
        md.contains("- **spec_id**: `none`"),
        "expected spec_id none: {md}"
    );
    assert!(
        md.contains("- **npkg_v3**: absent [execution_admitted: false]"),
        "expected npkg_v3 absent: {md}"
    );
}

#[test]
fn lsp_test12_incremental_did_change_refused_and_oversized_evicts_stale_buffer() {
    let dir = TempDirGuard::create("doc_sync");
    let store_dir = dir.path().join("store");
    let oversized_text = " ".repeat(MAX_LSP_DOC_BYTES + 1);

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    // 1. Open valid v1 buffer -> 0 diagnostics
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///sync.nssa",
                "version": 1,
                "text": NSSA_ADD_VALID
            }
        }
    })));
    // 2. Incremental didChange with `range` -> refused with E_NUCM_LSP_PROTOCOL, v1 preserved!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": "file:///sync.nssa", "version": 2 },
            "contentChanges": [{
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 0, "character": 2 }
                },
                "text": "broken_fragment"
            }]
        }
    })));
    // 3. didSave with `text: None` -> re-validates preserved valid v1 buffer -> 0 diagnostics!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didSave",
        "params": { "textDocument": { "uri": "file:///sync.nssa" } }
    })));
    // 4. Oversized full didChange (> MAX_LSP_DOC_BYTES) -> E_NUCM_LSP_CAPACITY + evicts v1!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": "file:///sync.nssa", "version": 3 },
            "contentChanges": [{ "text": oversized_text }]
        }
    })));
    // 5. didSave with `text: None` after eviction -> MUST NOT re-validate stale v1!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didSave",
        "params": { "textDocument": { "uri": "file:///sync.nssa" } }
    })));
    // 6. Hover on evicted buffer -> returns null (stale v1 is gone!)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": "file:///sync.nssa" },
            "position": { "line": 0, "character": 4 }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("doc sync session ok");

    let frames = parse_lsp_frames(&output);
    let diag_frames: Vec<&Value> = frames
        .iter()
        .filter(|f| f["method"] == "textDocument/publishDiagnostics")
        .collect();
    // Exactly 4 publishDiagnostics: didOpen(0), incremental refusal(1), didSave v1(0), oversized(1).
    // The 5th step (didSave after eviction) MUST emit NO diagnostics!
    assert_eq!(diag_frames.len(), 4, "diag frames: {diag_frames:?}");
    assert_eq!(
        diag_frames[0]["params"]["diagnostics"]
            .as_array()
            .expect("arr")
            .len(),
        0
    );
    assert_eq!(
        diag_frames[1]["params"]["diagnostics"][0]["code"],
        E_NUCM_LSP_PROTOCOL
    );
    assert_eq!(
        diag_frames[2]["params"]["diagnostics"]
            .as_array()
            .expect("arr")
            .len(),
        0
    );
    assert_eq!(
        diag_frames[3]["params"]["diagnostics"][0]["code"],
        E_NUCM_LSP_CAPACITY
    );

    let hover_after_evict = frames.iter().find(|f| f["id"] == 2).expect("hover resp");
    assert!(
        hover_after_evict["result"].is_null(),
        "evicted doc must not serve stale hover: {hover_after_evict:?}"
    );
}

struct EintrInjectingReader {
    inner: Cursor<Vec<u8>>,
    inject_once: bool,
}

impl Read for EintrInjectingReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.inner.read(buf)
    }
}

impl BufRead for EintrInjectingReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.inject_once {
            self.inject_once = false;
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "simulated EINTR",
            ));
        }
        self.inner.fill_buf()
    }

    fn consume(&mut self, amt: usize) {
        self.inner.consume(amt);
    }
}

struct LiveUpdateReader {
    part1: Cursor<Vec<u8>>,
    part2: Cursor<Vec<u8>>,
    switched: bool,
    on_switch: Option<Box<dyn FnOnce()>>,
}

impl Read for LiveUpdateReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if !self.switched {
            let n = self.part1.read(buf)?;
            if n > 0 {
                return Ok(n);
            }
            self.switched = true;
            if let Some(cb) = self.on_switch.take() {
                cb();
            }
        }
        self.part2.read(buf)
    }
}

impl BufRead for LiveUpdateReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if !self.switched {
            if !self.part1.fill_buf()?.is_empty() {
                return self.part1.fill_buf();
            }
            self.switched = true;
            if let Some(cb) = self.on_switch.take() {
                cb();
            }
        }
        self.part2.fill_buf()
    }

    fn consume(&mut self, amt: usize) {
        if !self.switched {
            self.part1.consume(amt);
        } else {
            self.part2.consume(amt);
        }
    }
}

#[test]
fn lsp_test13_malformed_framing_params_uri_line_eintr_and_live_update() {
    let dir = TempDirGuard::create("framing_and_live");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    // 13a. Malformed framing controls: +10, 0, non-ASCII whitespace, 40-digit overflow,
    //      >4096 B header line, and truncated body EOF.
    let too_long_hdr = format!(
        "X-Pad: {}\r\nContent-Length: 2\r\n\r\n{{}}",
        "a".repeat(MAX_LSP_HEADER_LINE_BYTES + 32)
    );
    let cases: [(&str, Vec<u8>, &str); 6] = [
        (
            "plus_sign",
            b"Content-Length: +10\r\n\r\n{\"a\":1234}".to_vec(),
            E_NUCM_LSP_PROTOCOL,
        ),
        (
            "zero_len",
            b"Content-Length: 0\r\n\r\n".to_vec(),
            E_NUCM_LSP_PROTOCOL,
        ),
        (
            "non_ascii_ws",
            "Content-Length: \u{00A0}2\r\n\r\n{}".as_bytes().to_vec(),
            E_NUCM_LSP_PROTOCOL,
        ),
        (
            "overflow_40_digits",
            b"Content-Length: 9999999999999999999999999999999999999999\r\n\r\n{}".to_vec(),
            E_NUCM_LSP_FRAME_TOO_LARGE,
        ),
        (
            "oversized_header_line",
            too_long_hdr.into_bytes(),
            E_NUCM_LSP_PROTOCOL,
        ),
        (
            "truncated_body_eof",
            b"Content-Length: 64\r\n\r\n{\"jsonrpc\":\"2.0\"}".to_vec(),
            E_NUCM_LSP_PROTOCOL,
        ),
    ];
    for (label, raw_bytes, expected_code) in cases {
        let mut reader = BufReader::new(Cursor::new(raw_bytes));
        let mut output = Vec::new();
        let err = run_lsp_session(&mut reader, &mut output, &store_dir, "main")
            .expect_err(&format!("{label} must fail closed"));
        assert_eq!(err.code, expected_code, "case {label}");
    }

    // 13b. >32-level nested JSON, non-object `workspace/symbol` params (123 & []),
    //      URI `file:///work/line 99/foo.nssa` line extraction, and EINTR retry!
    let mut deep_json = String::new();
    for _ in 0..40 {
        deep_json.push('[');
    }
    for _ in 0..40 {
        deep_json.push(']');
    }
    let mut input = Vec::new();
    input.extend(frame_raw(deep_json.as_bytes()));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 2, "method": "workspace/symbol", "params": 123
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 3, "method": "workspace/symbol", "params": []
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///work/line 99/foo.nssa",
                "version": 1,
                "text": NSSA_ADD_BROKEN
            }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut eintr_reader = EintrInjectingReader {
        inner: Cursor::new(input),
        inject_once: true,
    };
    let mut output = Vec::new();
    run_lsp_session(&mut eintr_reader, &mut output, &store_dir, "main")
        .expect("EINTR retry + protocol checks should finish cleanly");
    let frames = parse_lsp_frames(&output);
    // Deep nesting rejected with JSON-RPC error
    assert!(
        frames[0]["error"]["code"].is_i64(),
        "deep JSON must produce RPC error: {:?}",
        frames[0]
    );
    let sym_num = frames.iter().find(|f| f["id"] == 2).expect("sym 123");
    assert_eq!(sym_num["error"]["code"], -32602);
    let sym_arr = frames.iter().find(|f| f["id"] == 3).expect("sym []");
    assert_eq!(sym_arr["error"]["code"], -32602);
    let diag_frame = frames
        .iter()
        .find(|f| f["method"] == "textDocument/publishDiagnostics")
        .expect("uri line diag");
    assert_eq!(
        diag_frame["params"]["diagnostics"][0]["range"]["start"]["line"], 1,
        "URI `line 99` must not hijack diagnostic line number: {diag_frame:?}"
    );

    // 13c. Live mid-session snapshot update on disk visible immediately without restarting LSP!
    let f_add = dir.path().join("add.nssa");
    let f_xor = dir.path().join("xor.nssa");
    fs::write(&f_add, NSSA_ADD_VALID).expect("write add");
    fs::write(&f_xor, NSSA_XOR_VALID).expect("write xor");
    run_ucm_in_proc(&["init", "--store", store_s]);
    run_ucm_in_proc(&[
        "add",
        f_add.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
    ]);

    let mut part1 = Vec::new();
    part1.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    part1.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 2, "method": "workspace/symbol", "params": { "query": "" }
    })));

    let mut part2 = Vec::new();
    part2.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 3, "method": "workspace/symbol", "params": { "query": "" }
    })));
    part2.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" }),
    ));
    part2.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let store_s_owned = store_s.to_string();
    let f_xor_owned = f_xor.to_str().expect("utf8").to_string();
    let mut live_reader = LiveUpdateReader {
        part1: Cursor::new(part1),
        part2: Cursor::new(part2),
        switched: false,
        on_switch: Some(Box::new(move || {
            run_ucm_in_proc(&[
                "add",
                &f_xor_owned,
                "--as",
                "crypto.xor_pair",
                "--store",
                &store_s_owned,
            ]);
        })),
    };
    let mut output = Vec::new();
    run_lsp_session(&mut live_reader, &mut output, &store_dir, "main")
        .expect("live mid-session snapshot update session ok");
    let frames = parse_lsp_frames(&output);
    let syms_before = frames.iter().find(|f| f["id"] == 2).expect("syms before")["result"]
        .as_array()
        .expect("arr");
    let syms_after = frames.iter().find(|f| f["id"] == 3).expect("syms after")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(syms_before.len(), 1);
    assert_eq!(syms_after.len(), 2);
}

#[test]
fn lsp_test14_virtual_document_projection_and_fail_closed_controls() {
    let dir = TempDirGuard::create("virtual_doc");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add.nssa");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let dag_root = add_res["dag_root"].as_str().expect("dag_root").to_string();
    let dag_blob = add_res["dag_blob"].as_str().expect("dag_blob").to_string();
    let root16 = &dag_root[..16];
    let root12 = &dag_root[..12];
    let wrong_first = if dag_root.starts_with('0') { '1' } else { '0' };
    let bad_hash = format!("{wrong_first}{}", &dag_root[1..16]);

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    // Valid projections: default nssa, rust, c, nssa-annotated via #hash selector
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "noble/virtualDocument",
        "params": { "uri": "noble-ucm:///main/math.add" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/math.add#{root16}?style=rust") }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/math.add#{root16}?style=c") }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 13,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/#{root12}?style=nssa-annotated") }
    })));

    // Negative controls (all MUST return -32602 InvalidParams)
    let bad_uris = [
        (20, "file:///etc/passwd".to_string()),
        (21, "noble-ucm:///../math.add".to_string()),
        (22, format!("noble-ucm:///main/math.add#{bad_hash}")),
        (23, "noble-ucm:///main/math.add?foo=bar".to_string()),
        (
            24,
            "noble-ucm:///main/math.add?style=rust&style=c".to_string(),
        ),
        (25, "noble-ucm:///main/math.add?style=python".to_string()),
        (26, "noble-ucm:///nonexistent/math.add".to_string()),
        (27, "noble-ucm:///main/does.not.exist".to_string()),
    ];
    for (req_id, uri) in &bad_uris {
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "noble/virtualDocument",
            "params": { "uri": uri }
        })));
    }
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 28,
        "method": "noble/virtualDocument",
        "params": { "uri": 123 }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("virtualDocument session ok");
    let frames = parse_lsp_frames(&output);

    // Check advertised capabilities on initialize
    let init_caps = &frames[0]["result"]["capabilities"];
    assert_eq!(init_caps["inlayHintProvider"], true);
    assert_eq!(init_caps["codeActionProvider"], true);
    assert_eq!(init_caps["experimental"]["nobleVirtualDocument"], true);

    // Check valid projections
    let v_nssa = &frames.iter().find(|f| f["id"] == 10).expect("nssa")["result"];
    assert_eq!(v_nssa["branch"], "main");
    assert_eq!(v_nssa["path"], "math.add");
    assert_eq!(v_nssa["dag_root"], dag_root);
    assert_eq!(v_nssa["dag_blob"], dag_blob);
    assert_eq!(v_nssa["style"], "nssa");
    assert_eq!(v_nssa["languageId"], "nssa");
    assert_eq!(v_nssa["readOnly"], true);
    assert_eq!(v_nssa["nonAuthoritativeView"], true);
    assert_eq!(v_nssa["execution_admitted"], false);
    assert!(
        v_nssa["text"]
            .as_str()
            .expect("nssa text")
            .contains("i64.add"),
        "projected nssa missing i64.add: {}",
        v_nssa["text"]
    );

    let v_rust = &frames.iter().find(|f| f["id"] == 11).expect("rust")["result"];
    assert_eq!(v_rust["style"], "rust");
    assert_eq!(v_rust["languageId"], "rust");
    assert_eq!(v_rust["readOnly"], true);
    assert_eq!(v_rust["nonAuthoritativeView"], true);
    assert_eq!(v_rust["execution_admitted"], false);
    let rust_txt = v_rust["text"].as_str().expect("rust text");
    assert!(
        rust_txt.contains("NON_AUTHORITATIVE_VIEW_ONLY") && rust_txt.contains("fn add"),
        "projected rust view unexpected: {rust_txt}"
    );

    let v_c = &frames.iter().find(|f| f["id"] == 12).expect("c")["result"];
    assert_eq!(v_c["style"], "c");
    assert_eq!(v_c["languageId"], "c");
    assert_eq!(v_c["readOnly"], true);
    assert_eq!(v_c["execution_admitted"], false);
    let c_txt = v_c["text"].as_str().expect("c text");
    assert!(
        c_txt.contains("NON_AUTHORITATIVE_VIEW_ONLY") && c_txt.contains("add("),
        "projected c view unexpected: {c_txt}"
    );

    let v_ann = &frames.iter().find(|f| f["id"] == 13).expect("annotated")["result"];
    assert_eq!(v_ann["style"], "nssa-annotated");
    assert_eq!(v_ann["languageId"], "nssa");
    assert_eq!(v_ann["path"], "math.add");
    assert_eq!(v_ann["readOnly"], true);
    assert_eq!(v_ann["execution_admitted"], false);

    // All negative controls MUST fail closed with -32602
    for req_id in 20..=28 {
        let resp = frames.iter().find(|f| f["id"] == req_id).expect("neg resp");
        assert_eq!(
            resp["error"]["code"], -32602,
            "negative control id={req_id} must return -32602: {resp:?}"
        );
    }

    // Tamper the NFD1 DAG blob on disk -> noble/virtualDocument MUST fail closed with -32603!
    let dag_blob_path = store_dir.join("blobs").join(format!("{dag_blob}.blob"));
    let mut tampered = fs::read(&dag_blob_path).expect("read dag blob");
    tampered[0] ^= 0xff;
    fs::write(&dag_blob_path, &tampered).expect("write tampered dag blob");

    let mut tamper_in = Vec::new();
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "noble/virtualDocument",
        "params": { "uri": "noble-ucm:///main/math.add?style=rust" }
    })));
    tamper_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    tamper_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(tamper_in));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("tamper session returns RPC error");
    let t_frames = parse_lsp_frames(&output);
    let t_resp = t_frames.iter().find(|f| f["id"] == 2).expect("tamper resp");
    assert_eq!(
        t_resp["error"]["code"], -32603,
        "expected -32603: {t_resp:?}"
    );
    assert_eq!(t_resp["error"]["data"]["error_code"], E_NUCM_REMOTE_TAMPER);
}

#[test]
fn lsp_test15_inlay_hints_range_utf16_effects_and_no_divergent_pareto() {
    let dir = TempDirGuard::create("inlay_hints");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    let xor_path = dir.path().join("xor.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");
    fs::write(&xor_path, NSSA_XOR_VALID).expect("write xor");

    let spec_hex = "b".repeat(64);
    let spec_id = Blake3Hex32::parse_hex(&spec_hex).expect("spec_id");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let xor_res = run_ucm_json_cmd(&[
        "add",
        xor_path.to_str().expect("utf8"),
        "--as",
        "crypto.xor_pair",
        "--store",
        store_s,
        "--json",
    ]);
    let add_root = add_res["dag_root"].as_str().expect("add root").to_string();
    let add_root8 = &add_root[..8];
    let add_root12 = &add_root[..12];
    let xor_root12 = &xor_res["dag_root"].as_str().expect("xor root")[..12];

    // Attach Pareto frontier entry to math.add's spec_id
    let npkg_bytes = build_structural_npkg_for_spec(&spec_id, "inlay_pareto");
    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, vec![], &[0])
        .expect("cas node");
    let proof_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify structural");
    let proof_digest = Blake3Hex32::from_bytes(*proof_view.proof_table_blake3());
    store
        .put_blob_verified(&proof_digest, proof_view.proof_table_slice())
        .expect("put proof");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 9,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("pareto cand");
    let mut pareto_table = ParetoFrontierTable::empty();
    let _ = pareto_table
        .insert_candidate_unadmitted(&mut store, cand)
        .expect("insert pareto");
    let world_snap = commit_world_root(
        &mut store,
        WorldRootCommitInput::genesis(None, pareto_table.root().cloned(), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world ref");
    world_ref.swap_atomic(&world_snap).expect("swap world root");

    let line0 = format!("// 🚀 ref #{add_root12} and call_sw @xor#{xor_root12}(%a, %b)");
    let exact_doc = format!("{line0}\n{NSSA_ADD_VALID}");
    let expected_first_hash_utf16: usize = line0
        .split_once(&format!("#{add_root12}"))
        .expect("first hash")
        .0
        .chars()
        .map(char::len_utf16)
        .sum::<usize>()
        + 1
        + add_root12.len();
    let expected_second_hash_utf16: usize = line0
        .split_once(&format!("#{xor_root12}"))
        .expect("second hash")
        .0
        .chars()
        .map(char::len_utf16)
        .sum::<usize>()
        + 1
        + xor_root12.len();

    // Divergent buffer with SAME leaf name `add` -> MUST NOT attach Pareto hints!
    let divergent_doc = "\
fn add(%a: i64, %b: i64) -> i64 {
  %s = i64.sub %a, %b
  ret %s
}
";

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///exact.nssa", "version": 1, "text": exact_doc }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///divergent.nssa", "version": 1, "text": divergent_doc }
        }
    })));
    // Full range on exact_doc
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///exact.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 10, "character": 0 }
            }
        }
    })));
    // Restricted range (line 0 only -> no fn header hint)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///exact.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 120 }
            }
        }
    })));
    // Divergent buffer inlayHint -> NO Pareto hint leaked!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///divergent.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 4, "character": 0 }
            }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("inlayHint session ok");
    let frames = parse_lsp_frames(&output);

    let full_hints = frames.iter().find(|f| f["id"] == 10).expect("full hints")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(full_hints.len(), 3, "expected 3 hints: {full_hints:?}");
    assert!(full_hints.len() <= MAX_LSP_INLAY_HINTS);

    // Line 0 UTF-16 hash hints
    assert_eq!(full_hints[0]["position"]["line"], 0);
    assert_eq!(
        full_hints[0]["position"]["character"],
        expected_first_hash_utf16
    );
    assert!(full_hints[0]["label"]
        .as_str()
        .expect("lbl0")
        .contains("math.add [no_npkg]"));
    assert_eq!(full_hints[1]["position"]["line"], 0);
    assert_eq!(
        full_hints[1]["position"]["character"],
        expected_second_hash_utf16
    );
    assert!(full_hints[1]["label"]
        .as_str()
        .expect("lbl1")
        .contains("crypto.xor_pair [no_npkg]"));

    // Line 1 fn header hint (ExactHash with Pareto)
    assert_eq!(full_hints[2]["position"]["line"], 1);
    assert_eq!(full_hints[2]["kind"], 1);
    let fn_label = full_hints[2]["label"].as_str().expect("fn label");
    assert!(
        fn_label.contains(&format!("#{add_root8}")),
        "missing root8: {fn_label}"
    );
    assert!(fn_label.contains("arity=2"), "missing arity: {fn_label}");
    assert!(fn_label.contains("effect=PURE"), "missing PURE: {fn_label}");
    assert!(
        fn_label.contains("math.add"),
        "missing stored path: {fn_label}"
    );
    assert!(
        fn_label.contains("pareto=[x86_64-baseline]"),
        "missing Pareto hint on ExactHash: {fn_label}"
    );

    // Range-restricted (line 0 only)
    let line0_hints = frames.iter().find(|f| f["id"] == 11).expect("line0 hints")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(line0_hints.len(), 2, "only line 0 hints: {line0_hints:?}");
    assert!(line0_hints.iter().all(|h| h["position"]["line"] == 0));

    // Divergent buffer -> NO Pareto hint!
    let div_hints = frames.iter().find(|f| f["id"] == 12).expect("div hints")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(div_hints.len(), 1, "expected 1 fn hint: {div_hints:?}");
    let div_lbl = div_hints[0]["label"].as_str().expect("div label");
    assert!(div_lbl.contains("arity=2"), "missing arity: {div_lbl}");
    assert!(div_lbl.contains("effect=PURE"), "missing PURE: {div_lbl}");
    assert!(
        div_lbl.contains("uncommitted"),
        "must mark uncommitted: {div_lbl}"
    );
    assert!(
        !div_lbl.contains("pareto") && !div_lbl.contains("x86_64-baseline"),
        "must NEVER attach Pareto hint to NameMatchDivergentHash: {div_lbl}"
    );
}

#[test]
fn lsp_test16_code_actions_all_states_and_tampered_store_fail_closed() {
    let dir = TempDirGuard::create("code_actions");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    let caller_path = dir.path().join("caller.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");
    fs::write(&caller_path, NSSA_CALLER_VALID).expect("write caller");

    let spec_hex = "c".repeat(64);
    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add_v1",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let add_root = add_res["dag_root"].as_str().expect("add root").to_string();
    let add_root16 = &add_root[..16];

    let _ = run_ucm_json_cmd(&[
        "add",
        caller_path.to_str().expect("utf8"),
        "--as",
        "app.double_add",
        "--store",
        store_s,
        "--callee-root",
        &add_root,
        "--json",
    ]);

    let divergent_add = "\
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.sub %a, %b
  ret %s
}
";

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    for (uri, text) in [
        ("file:///exact.nssa", NSSA_ADD_VALID),
        ("file:///divergent.nssa", divergent_add),
        ("file:///brand_new.nssa", NSSA_XOR_VALID),
    ] {
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "version": 1, "text": text }
            }
        })));
    }
    let full_range = json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 4, "character": 0 }
    });
    for (req_id, uri, ctx) in [
        (10, "file:///exact.nssa", json!({ "diagnostics": [] })),
        (
            11,
            "file:///exact.nssa",
            json!({ "diagnostics": [], "only": ["refactor"] }),
        ),
        (12, "file:///divergent.nssa", json!({ "diagnostics": [] })),
        (13, "file:///brand_new.nssa", json!({ "diagnostics": [] })),
    ] {
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": full_range,
                "context": ctx
            }
        })));
    }
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("codeAction session ok");
    let frames = parse_lsp_frames(&output);

    // 1. ExactHash with 1 caller + spec_id -> 5 structured actions (incl. zero-cost rename preview)
    let exact_acts = frames.iter().find(|f| f["id"] == 10).expect("exact acts")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        exact_acts.len(),
        5,
        "expected 5 exact actions: {exact_acts:?}"
    );
    assert!(exact_acts.len() <= MAX_LSP_CODE_ACTIONS);
    assert_eq!(
        exact_acts[0]["title"],
        "Noble UCM: Open projected Rust view"
    );
    assert_eq!(
        exact_acts[0]["command"]["command"],
        "noble.ucm.openVirtualDocument"
    );
    assert_eq!(
        exact_acts[0]["command"]["arguments"][0],
        format!("noble-ucm:///main/math.add_v1#{add_root16}?style=rust")
    );
    assert_eq!(exact_acts[1]["title"], "Noble UCM: Open projected C view");
    assert_eq!(
        exact_acts[1]["command"]["command"],
        "noble.ucm.openVirtualDocument"
    );
    assert_eq!(
        exact_acts[1]["command"]["arguments"][0],
        format!("noble-ucm:///main/math.add_v1#{add_root16}?style=c")
    );
    assert_eq!(
        exact_acts[2]["title"],
        "Noble UCM: Propagate to 1 caller(s)"
    );
    assert_eq!(
        exact_acts[2]["command"]["command"],
        "noble.ucm.propagateTerm"
    );
    assert_eq!(exact_acts[2]["command"]["arguments"][0]["branch"], "main");
    assert_eq!(
        exact_acts[2]["command"]["arguments"][0]["path"],
        "math.add_v1"
    );
    assert_eq!(
        exact_acts[2]["command"]["arguments"][0]["dag_root"],
        add_root
    );
    assert_eq!(
        exact_acts[2]["command"]["arguments"][0]["affected_callers"],
        1
    );
    assert_eq!(
        exact_acts[2]["command"]["arguments"][0]["execution_admitted"],
        false
    );
    assert_eq!(
        exact_acts[3]["title"],
        "Noble UCM: Resolve Pareto ISA frontier"
    );
    assert_eq!(
        exact_acts[3]["command"]["command"],
        "noble.ucm.resolvePareto"
    );
    assert_eq!(
        exact_acts[3]["command"]["arguments"][0]["spec_id"],
        spec_hex
    );
    assert_eq!(
        exact_acts[3]["command"]["arguments"][0]["execution_admitted"],
        false
    );
    assert_eq!(exact_acts[4]["kind"], "refactor.rewrite");
    assert_eq!(exact_acts[4]["command"]["command"], "noble.ucm.moveTerm");
    assert_eq!(
        exact_acts[4]["command"]["arguments"][0]["old_path"],
        "math.add_v1"
    );
    assert_eq!(
        exact_acts[4]["command"]["arguments"][0]["zero_cost_hash_preserved"],
        true
    );
    assert_eq!(
        exact_acts[4]["command"]["arguments"][0]["proposal_only"],
        true
    );
    assert_eq!(
        exact_acts[4]["command"]["arguments"][0]["execution_admitted"],
        false
    );

    // Filtered by context.only = ["refactor"] -> propagateTerm + moveTerm (refactor.rewrite)
    let filtered_acts = frames.iter().find(|f| f["id"] == 11).expect("filtered")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(filtered_acts.len(), 2);
    assert_eq!(
        filtered_acts[0]["command"]["command"],
        "noble.ucm.propagateTerm"
    );
    assert_eq!(filtered_acts[1]["command"]["command"], "noble.ucm.moveTerm");

    // 2. NameMatchDivergentHash -> updateTerm + patchPreview
    let div_acts = frames.iter().find(|f| f["id"] == 12).expect("div acts")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        div_acts.len(),
        2,
        "expected 2 divergent actions: {div_acts:?}"
    );
    assert_eq!(
        div_acts[0]["title"],
        "Noble UCM: Update `math.add_v1` in store (hash diverged)"
    );
    assert_eq!(div_acts[0]["command"]["command"], "noble.ucm.updateTerm");
    assert_eq!(
        div_acts[0]["command"]["arguments"][0]["path"],
        "math.add_v1"
    );
    assert_eq!(
        div_acts[0]["command"]["arguments"][0]["old_dag_root"],
        add_root
    );
    assert_ne!(
        div_acts[0]["command"]["arguments"][0]["new_dag_root"],
        add_root
    );
    assert_eq!(
        div_acts[0]["command"]["arguments"][0]["execution_admitted"],
        false
    );
    assert_eq!(div_acts[1]["kind"], "refactor.rewrite");
    assert_eq!(div_acts[1]["command"]["command"], "noble.ucm.patchPreview");
    assert_eq!(
        div_acts[1]["command"]["arguments"][0]["proposal_only"],
        true
    );
    assert_eq!(
        div_acts[1]["command"]["arguments"][0]["execution_admitted"],
        false
    );

    // 3. Brand-new uncommitted .nssa -> addTerm
    let new_acts = frames.iter().find(|f| f["id"] == 13).expect("new acts")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(new_acts.len(), 1, "expected 1 add action: {new_acts:?}");
    assert_eq!(new_acts[0]["title"], "Noble UCM: Add `xor_pair` to store");
    assert_eq!(new_acts[0]["command"]["command"], "noble.ucm.addTerm");
    assert_eq!(
        new_acts[0]["command"]["arguments"][0]["suggested_path"],
        "xor_pair"
    );
    assert_eq!(
        new_acts[0]["command"]["arguments"][0]["execution_admitted"],
        false
    );

    // Tamper branch snapshot blob -> codeAction MUST fail closed with -32603!
    let head_hex = fs::read_to_string(store_dir.join("ucm-branches").join("main.head"))
        .expect("read main.head")
        .trim()
        .to_string();
    let snap_path = store_dir.join("blobs").join(format!("{head_hex}.blob"));
    let mut tampered_snap = fs::read(&snap_path).expect("read snap");
    tampered_snap[0] ^= 0xff;
    fs::write(&snap_path, &tampered_snap).expect("write tampered snap");

    let mut tamper_in = Vec::new();
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///exact.nssa", "version": 1, "text": NSSA_ADD_VALID }
        }
    })));
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///exact.nssa" },
            "range": full_range,
            "context": { "diagnostics": [] }
        }
    })));
    tamper_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
    ));
    tamper_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(tamper_in));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("tamper codeAction session handles RPC error");
    let t_frames = parse_lsp_frames(&output);
    let t_resp = t_frames.iter().find(|f| f["id"] == 2).expect("tamper resp");
    assert_eq!(
        t_resp["error"]["code"], -32603,
        "expected -32603: {t_resp:?}"
    );
    assert_eq!(t_resp["error"]["data"]["error_code"], E_NUCM_REMOTE_TAMPER);
}

#[test]
fn lsp_test17_lifecycle_enforcement_for_virtual_doc_inlay_hint_and_code_action() {
    let dir = TempDirGuard::create("lifecycle_new_methods");
    let store_dir = dir.path().join("store");
    let range_obj = json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 1, "character": 0 }
    });

    let mut input = Vec::new();
    // Pre-initialize: ALL 3 new methods MUST return -32002 ServerNotInitialized
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "noble/virtualDocument",
        "params": { "uri": "noble-ucm:///main/math.add" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/inlayHint",
        "params": { "textDocument": { "uri": "file:///a.nssa" }, "range": range_obj }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///a.nssa" },
            "range": range_obj,
            "context": { "diagnostics": [] }
        }
    })));
    // Initialize then shutdown
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 10, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 11, "method": "shutdown"
    })));
    // Post-shutdown: ALL 3 new methods MUST return -32600 InvalidRequest
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 21,
        "method": "noble/virtualDocument",
        "params": { "uri": "noble-ucm:///main/math.add" }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 22,
        "method": "textDocument/inlayHint",
        "params": { "textDocument": { "uri": "file:///a.nssa" }, "range": range_obj }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 23,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///a.nssa" },
            "range": range_obj,
            "context": { "diagnostics": [] }
        }
    })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("lifecycle session should exit cleanly");
    let frames = parse_lsp_frames(&output);

    for pre_id in [1, 2, 3] {
        let resp = frames.iter().find(|f| f["id"] == pre_id).expect("pre resp");
        assert_eq!(
            resp["error"]["code"], -32002,
            "pre-init id={pre_id} must return -32002: {resp:?}"
        );
    }
    for post_id in [21, 22, 23] {
        let resp = frames
            .iter()
            .find(|f| f["id"] == post_id)
            .expect("post resp");
        assert_eq!(
            resp["error"]["code"], -32600,
            "post-shutdown id={post_id} must return -32600: {resp:?}"
        );
    }
}

#[test]
fn lsp_test18_inlay_hint_effects_mem_r_mem_w_and_malformed_params() {
    let dir = TempDirGuard::create("effects_and_params");
    let store_dir = dir.path().join("store");

    let mem_r_nssa = "\
fn sum_u8(buf.u8 %src, %n: i64) -> i64 {
  let mut %acc = 0
  for %i in 0..%n {
    %b = buf.load.u8 %src, %i
    %acc = i64.add %acc, %b
  }
  ret %acc
}
";
    let mem_w_nssa = "\
fn zero_u8(buf.u8 %dst, %n: i64) -> i64 {
  %zero = const 0
  for %i in 0..%n {
    buf.store.u8 %dst, %i, %zero
  }
  ret %n
}
";
    let range_full = json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 10, "character": 0 }
    });

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///mem_r.nssa", "version": 1, "text": mem_r_nssa }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///mem_w.nssa", "version": 1, "text": mem_w_nssa }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/inlayHint",
        "params": { "textDocument": { "uri": "file:///mem_r.nssa" }, "range": range_full }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/inlayHint",
        "params": { "textDocument": { "uri": "file:///mem_w.nssa" }, "range": range_full }
    })));
    // Malformed inlayHint (inverted range) & malformed codeAction (missing context) -> -32602
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 20,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///mem_r.nssa" },
            "range": {
                "start": { "line": 3, "character": 0 },
                "end": { "line": 1, "character": 0 }
            }
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 21,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///mem_r.nssa" },
            "range": range_full
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("effects session ok");
    let frames = parse_lsp_frames(&output);

    let r_lbl = frames.iter().find(|f| f["id"] == 10).expect("mem_r")["result"][0]["label"]
        .as_str()
        .expect("lbl");
    assert!(r_lbl.contains("effect=MEM_R"), "expected MEM_R: {r_lbl}");
    let w_lbl = frames.iter().find(|f| f["id"] == 11).expect("mem_w")["result"][0]["label"]
        .as_str()
        .expect("lbl");
    assert!(w_lbl.contains("effect=MEM_W"), "expected MEM_W: {w_lbl}");

    assert_eq!(
        frames.iter().find(|f| f["id"] == 20).expect("inv")["error"]["code"],
        -32602
    );
    assert_eq!(
        frames.iter().find(|f| f["id"] == 21).expect("noctx")["error"]["code"],
        -32602
    );
}

#[test]
fn lsp_test19_inlay_hint_character_range_and_bounded_hash_scan() {
    let dir = TempDirGuard::create("inlay_range_and_scan_budget");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    let xor_path = dir.path().join("xor.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");
    fs::write(&xor_path, NSSA_XOR_VALID).expect("write xor");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let xor_res = run_ucm_json_cmd(&[
        "add",
        xor_path.to_str().expect("utf8"),
        "--as",
        "crypto.xor_pair",
        "--store",
        store_s,
        "--json",
    ]);
    let add_root12 = &add_res["dag_root"].as_str().expect("add root")[..12];
    let xor_root12 = &xor_res["dag_root"].as_str().expect("xor root")[..12];

    let line0 = format!("// ref #{add_root12} and #{xor_root12}");
    let first_end =
        line0.find(&format!("#{add_root12}")).expect("first hash") + 1 + add_root12.len();
    let fn_line = NSSA_ADD_VALID.lines().next().expect("fn line");
    let doc_text = format!("{line0}\n{NSSA_ADD_VALID}");

    // 5,000 non-matching `#deadbe` tokens (> MAX_LSP_INLAY_HASH_SCANS) followed by a real hash
    let mut spam_line = String::from("// ");
    for _ in 0..5_000 {
        spam_line.push_str("#deadbe ");
    }
    spam_line.push_str(&format!("#{add_root12}"));
    let spam_doc_after = format!("{spam_line}\n{NSSA_ADD_VALID}");

    let mut spam_line_before = format!("// #{add_root12} ");
    for _ in 0..5_000 {
        spam_line_before.push_str("#deadbe ");
    }
    let spam_doc_before = format!("{spam_line_before}\n{NSSA_ADD_VALID}");

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    for (uri, text) in [
        ("file:///range.nssa", doc_text.as_str()),
        ("file:///spam_after.nssa", spam_doc_after.as_str()),
        ("file:///spam_before.nssa", spam_doc_before.as_str()),
    ] {
        input.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "version": 1, "text": text }
            }
        })));
    }
    // 10: Half-open single-line range (0,0)..(1,0) -> line 0 hash hints ONLY, no line 1 fn hint
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 1, "character": 0 }
            }
        }
    })));
    // 11: Sub-line range (0,0)..(0,5) -> empty (before both hash hints)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 5 }
            }
        }
    })));
    // 12: Sub-line range (0,0)..(0,first_end) -> only first hash hint
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": first_end }
            }
        }
    })));
    // 13: Sub-line range (0,first_end+1)..(0,120) -> only second hash hint
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 13,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 0, "character": first_end + 1 },
                "end": { "line": 0, "character": 120 }
            }
        }
    })));
    // 14: Partial fn line (1,0)..(1,5) -> excludes fn header hint at end of line 1
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 14,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": 5 }
            }
        }
    })));
    // 15: Exact fn line end (1,0)..(1,fn_line.len()) -> includes fn header hint
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 15,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///range.nssa" },
            "range": {
                "start": { "line": 1, "character": 0 },
                "end": { "line": 1, "character": fn_line.len() }
            }
        }
    })));
    // 16: 5,000 `#deadbe` tokens before real hash -> scan budget caps at MAX_LSP_INLAY_HASH_SCANS
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 16,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///spam_after.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 10, "character": 0 }
            }
        }
    })));
    // 17: Real hash before 5,000 `#deadbe` tokens -> real hash IS emitted + bounded fast exit
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 17,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": "file:///spam_before.nssa" },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 10, "character": 0 }
            }
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let start = std::time::Instant::now();
    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("range and budget session ok");
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 5,
        "bounded inlayHint scan took unexpectedly long: {elapsed:?}"
    );
    assert_eq!(MAX_LSP_INLAY_HASH_SCANS, 1024);

    let frames = parse_lsp_frames(&output);
    let r10 = frames.iter().find(|f| f["id"] == 10).expect("id 10")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r10.len(),
        2,
        "(0,0)..(1,0) must exclude line 1 fn hint: {r10:?}"
    );
    assert!(r10.iter().all(|h| h["position"]["line"] == 0));

    let r11 = frames.iter().find(|f| f["id"] == 11).expect("id 11")["result"]
        .as_array()
        .expect("arr");
    assert!(r11.is_empty(), "(0,0)..(0,5) must return no hints: {r11:?}");

    let r12 = frames.iter().find(|f| f["id"] == 12).expect("id 12")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r12.len(),
        1,
        "(0,0)..(0,first_end) must return only first hint: {r12:?}"
    );
    assert!(r12[0]["label"].as_str().expect("lbl").contains("math.add"));

    let r13 = frames.iter().find(|f| f["id"] == 13).expect("id 13")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r13.len(),
        1,
        "(0,first_end+1)..(0,120) must return only second hint: {r13:?}"
    );
    assert!(r13[0]["label"]
        .as_str()
        .expect("lbl")
        .contains("crypto.xor_pair"));

    let r14 = frames.iter().find(|f| f["id"] == 14).expect("id 14")["result"]
        .as_array()
        .expect("arr");
    assert!(
        r14.is_empty(),
        "(1,0)..(1,5) must exclude line 1 fn hint: {r14:?}"
    );

    let r15 = frames.iter().find(|f| f["id"] == 15).expect("id 15")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r15.len(),
        1,
        "(1,0)..(1,fn_len) must include fn hint: {r15:?}"
    );
    assert_eq!(r15[0]["position"]["line"], 1);

    let r16 = frames.iter().find(|f| f["id"] == 16).expect("id 16")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r16.len(),
        1,
        "hash past MAX_LSP_INLAY_HASH_SCANS must be skipped, leaving only fn hint: {r16:?}"
    );
    assert_eq!(r16[0]["position"]["line"], 1);

    let r17 = frames.iter().find(|f| f["id"] == 17).expect("id 17")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(
        r17.len(),
        2,
        "hash before spam + fn hint must both appear within budget: {r17:?}"
    );
    assert_eq!(r17[0]["position"]["line"], 0);
    assert!(r17[0]["label"].as_str().expect("lbl").contains("math.add"));
    assert_eq!(r17[1]["position"]["line"], 1);
}

#[test]
fn lsp_test20_code_action_only_bounds_and_virtual_doc_query_before_uppercase_hash() {
    let dir = TempDirGuard::create("code_action_bounds_and_vdoc_order");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let add_root = add_res["dag_root"].as_str().expect("add root").to_string();
    let upper_prefix12 = add_root[..12].to_ascii_uppercase();
    let wrong_upper = if upper_prefix12.starts_with('0') {
        format!("FFFF{}", &upper_prefix12[4..])
    } else {
        format!("0000{}", &upper_prefix12[4..])
    };

    let full_range = json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 4, "character": 0 }
    });
    let exact_max_kinds: Vec<String> = (0..MAX_LSP_CODE_ACTION_ONLY_KINDS)
        .map(|i| format!("source.k{i}"))
        .collect();
    let over_max_kinds: Vec<String> = (0..=MAX_LSP_CODE_ACTION_ONLY_KINDS)
        .map(|i| format!("source.k{i}"))
        .collect();
    let exact_max_kind_str = "a".repeat(MAX_LSP_CODE_ACTION_KIND_BYTES);
    let over_max_kind_str = "a".repeat(MAX_LSP_CODE_ACTION_KIND_BYTES + 1);

    let mut input = Vec::new();
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": "file:///add.nssa",
                "version": 1,
                "text": NSSA_ADD_VALID
            }
        }
    })));
    // 10: 64 entries in params.context.only -> accepted
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///add.nssa" },
            "range": full_range,
            "context": { "diagnostics": [], "only": exact_max_kinds }
        }
    })));
    // 11: 65 entries in params.context.only -> fail-closed -32602
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///add.nssa" },
            "range": full_range,
            "context": { "diagnostics": [], "only": over_max_kinds }
        }
    })));
    // 12: 128-byte kind string -> accepted
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///add.nssa" },
            "range": full_range,
            "context": { "diagnostics": [], "only": [exact_max_kind_str] }
        }
    })));
    // 13: 129-byte kind string -> fail-closed -32602
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 13,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": "file:///add.nssa" },
            "range": full_range,
            "context": { "diagnostics": [], "only": [over_max_kind_str] }
        }
    })));
    // 20: noble/virtualDocument with `?style=rust#UPPER_HASH` on path
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 20,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/math.add?style=rust#{upper_prefix12}") }
    })));
    // 21: noble/virtualDocument with `?style=rust#UPPER_HASH` hash-only selector
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 21,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/?style=rust#{upper_prefix12}") }
    })));
    // 22: noble/virtualDocument with `?style=rust#WRONG_UPPER_HASH` -> fail-closed -32602
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 22,
        "method": "noble/virtualDocument",
        "params": { "uri": format!("noble-ucm:///main/math.add?style=rust#{wrong_upper}") }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("bounds and virtualDocument session ok");
    let frames = parse_lsp_frames(&output);

    assert_eq!(MAX_LSP_CODE_ACTION_ONLY_KINDS, 64);
    assert_eq!(MAX_LSP_CODE_ACTION_KIND_BYTES, 128);

    assert!(
        frames.iter().find(|f| f["id"] == 10).expect("id 10")["result"].is_array(),
        "64 only kinds must be accepted"
    );
    let r11 = frames.iter().find(|f| f["id"] == 11).expect("id 11");
    assert_eq!(
        r11["error"]["code"], -32602,
        "65 only kinds must fail closed: {r11:?}"
    );
    assert_eq!(r11["error"]["data"]["error_code"], E_NUCM_LSP_PROTOCOL);

    assert!(
        frames.iter().find(|f| f["id"] == 12).expect("id 12")["result"].is_array(),
        "128-byte kind must be accepted"
    );
    let r13 = frames.iter().find(|f| f["id"] == 13).expect("id 13");
    assert_eq!(
        r13["error"]["code"], -32602,
        "129-byte kind must fail closed: {r13:?}"
    );
    assert_eq!(r13["error"]["data"]["error_code"], E_NUCM_LSP_PROTOCOL);

    for req_id in [20, 21] {
        let res = &frames.iter().find(|f| f["id"] == req_id).expect("vdoc")["result"];
        assert_eq!(res["style"], "rust", "id={req_id} style");
        assert_eq!(res["languageId"], "rust", "id={req_id} languageId");
        assert_eq!(res["path"], "math.add", "id={req_id} path");
        assert_eq!(res["dag_root"], add_root, "id={req_id} dag_root");
        assert_eq!(res["readOnly"], true);
        assert_eq!(res["nonAuthoritativeView"], true);
        assert_eq!(res["execution_admitted"], false);
        let txt = res["text"].as_str().expect("rust text");
        assert!(
            txt.contains("NON_AUTHORITATIVE_VIEW_ONLY") && txt.contains("fn add"),
            "id={req_id} unexpected projected text: {txt}"
        );
    }

    let r22 = frames.iter().find(|f| f["id"] == 22).expect("id 22");
    assert_eq!(
        r22["error"]["code"], -32602,
        "mismatched uppercase hash after query must fail closed: {r22:?}"
    );
}

fn build_structural_npkg_for_isa(
    spec_id: &Blake3Hex32,
    isa: NpkgCoreIsaProfile,
    tag: &str,
) -> Vec<u8> {
    let (e_machine, code): (u16, Vec<u8>) = match isa {
        NpkgCoreIsaProfile::Aarch64Neon => (183, vec![0xc0, 0x03, 0x5f, 0xd6]),
        NpkgCoreIsaProfile::Riscv64 => (243, vec![0x67, 0x80, 0x00, 0x00]),
        _ => (62, vec![0x90, 0x90, 0x90, 0xc3]),
    };
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(&code);

    let contract = *Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes()).as_bytes();
    let abi = *Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes()).as_bytes();
    let target_root = format!("Noble.Lsp.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_lsp_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 16,
        isa_profile: isa,
        spec_id: *spec_id.as_bytes(),
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: contract,
        abi_id: abi,
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build structural .npkg v3 for isa")
}

#[test]
fn lsp_test21_live_npc1_badge_transition_did_save_and_multi_isa_pareto() {
    let dir = TempDirGuard::create("npc1_badge_did_save");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let add_path = dir.path().join("add.nssa");
    fs::write(&add_path, NSSA_ADD_VALID).expect("write add");

    let spec_hex = "d".repeat(64);
    let spec_id = Blake3Hex32::parse_hex(&spec_hex).expect("spec_id");

    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);
    let add_res = run_ucm_json_cmd(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let add_root = add_res["dag_root"].as_str().expect("dag_root").to_string();
    let _ = run_ucm_json_cmd(&[
        "alias", "math.add", "math.sum", "--store", store_s, "--json",
    ]);

    // Populate multi-ISA Pareto frontier (x86_64-baseline, aarch64-neon, riscv64)
    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let mut pareto_table = ParetoFrontierTable::empty();
    for (isa, tag, steps) in [
        (NpkgCoreIsaProfile::X86_64Baseline, "x86_multi", 10u64),
        (NpkgCoreIsaProfile::Aarch64Neon, "a64_multi", 12u64),
        (NpkgCoreIsaProfile::Riscv64, "rv64_multi", 14u64),
    ] {
        let npkg_bytes = build_structural_npkg_for_isa(&spec_id, isa, tag);
        let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
        store
            .put_blob_verified(&npkg_digest, &npkg_bytes)
            .expect("put npkg");
        let proof_view =
            noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
                .expect("verify structural");
        let proof_digest = Blake3Hex32::from_bytes(*proof_view.proof_table_blake3());
        store
            .put_blob_verified(&proof_digest, proof_view.proof_table_slice())
            .expect("put proof table");
        let abi_id = Blake3Hex32::from_bytes(*proof_view.abi_id());
        let pe0 = &proof_view.proof_entries()[0];
        let nld1_b3 = Blake3Hex32::from_bytes(*pe0.nld1_blake3());
        store
            .put_blob_verified(&nld1_b3, pe0.nld1_slice())
            .expect("put nld1 proof blob");
        let cand = ParetoCandidate::from_npkg_v3_entry_unadmitted(
            &npkg_bytes,
            isa,
            &spec_id,
            &abi_id,
            &nld1_b3,
            ParetoCandidateMetrics {
                step_bound: steps,
                ct_level: 2,
                dep_cut_mask: 0,
            },
        )
        .expect("pareto cand");
        let _ = pareto_table
            .insert_candidate_unadmitted(&mut store, cand)
            .expect("insert pareto");
    }
    let world_snap = commit_world_root(
        &mut store,
        WorldRootCommitInput::genesis(None, pareto_table.root().cloned(), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world root");
    world_ref.swap_atomic(&world_snap).expect("swap world root");

    let run_probe = |store_dir: &Path| -> (Value, String) {
        let mut inp = Vec::new();
        inp.extend(frame_json(&json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
        })));
        inp.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": "file:///work/add.nssa",
                    "version": 1,
                    "text": NSSA_ADD_VALID
                }
            }
        })));
        inp.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didSave",
            "params": {
                "textDocument": { "uri": "file:///work/add.nssa" },
                "text": NSSA_ADD_VALID
            }
        })));
        inp.extend(frame_json(&json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///work/add.nssa" },
                "position": { "line": 0, "character": 4 }
            }
        })));
        inp.extend(frame_json(
            &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
        ));
        inp.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));
        let mut reader = BufReader::new(Cursor::new(inp));
        let mut out = Vec::new();
        run_lsp_session(&mut reader, &mut out, store_dir, "main").expect("probe session ok");
        let frames = parse_lsp_frames(&out);
        let save_diags = frames
            .iter()
            .filter(|f| f["method"] == "textDocument/publishDiagnostics")
            .nth(1)
            .expect("didSave publishDiagnostics")["params"]["diagnostics"]
            .clone();
        let hover_md = frames.iter().find(|f| f["id"] == 10).expect("hover")["result"]["contents"]
            ["value"]
            .as_str()
            .expect("hover md")
            .to_string();
        (save_diags, hover_md)
    };

    // 1. Before `noble ucm test`: both didSave diagnostic and hover report `[Unproved]`!
    let (diags_before, hover_before) = run_probe(&store_dir);
    assert_eq!(diags_before.as_array().expect("arr").len(), 1);
    assert_eq!(diags_before[0]["severity"], 4);
    assert_eq!(diags_before[0]["code"], "noble.ucm.cacheStatus");
    let before_msg = diags_before[0]["message"].as_str().expect("msg");
    assert!(
        before_msg.contains("[Unproved]"),
        "expected [Unproved]: {before_msg}"
    );
    assert!(
        before_msg.contains("execution_admitted=false"),
        "missing execution_admitted: {before_msg}"
    );

    assert!(
        hover_before.contains("[Unproved]"),
        "hover before: {hover_before}"
    );
    assert!(
        hover_before.contains(&format!("#{add_root}")),
        "hover dag_root: {hover_before}"
    );
    assert!(
        hover_before.contains("math.sum"),
        "hover aliases: {hover_before}"
    );
    assert!(
        hover_before.contains("effects**: `pure`"),
        "hover effects: {hover_before}"
    );
    assert!(
        hover_before.contains("world_ownership=`linear-world`"),
        "hover world ownership: {hover_before}"
    );
    assert!(
        hover_before.contains("x86_64-baseline"),
        "hover x86_64: {hover_before}"
    );
    assert!(
        hover_before.contains("aarch64-neon"),
        "hover aarch64: {hover_before}"
    );
    assert!(
        hover_before.contains("riscv64-lp64"),
        "hover riscv64-lp64: {hover_before}"
    );
    assert!(
        hover_before.contains("steps=`10`"),
        "hover step bound: {hover_before}"
    );
    assert!(
        hover_before.contains("stack=`16B`"),
        "hover stack bound: {hover_before}"
    );
    assert!(
        hover_before.contains("execution_admitted**: `false`"),
        "hover execution_admitted: {hover_before}"
    );

    // 2. Run `noble ucm test math.add --args 20,22` -> populates NPC1 PureTest cache!
    let test_res = run_ucm_json_cmd(&[
        "test", "math.add", "--store", store_s, "--args", "20,22", "--json",
    ]);
    assert_eq!(test_res["return_value"], 42);

    // 3. After `noble ucm test`: didSave and hover live-refresh to `[PureTest Cached]`!
    let (diags_after, hover_after) = run_probe(&store_dir);
    assert_eq!(diags_after.as_array().expect("arr").len(), 1);
    assert_eq!(diags_after[0]["severity"], 4);
    let after_msg = diags_after[0]["message"].as_str().expect("msg");
    assert!(
        after_msg.contains("[PureTest Cached]"),
        "expected [PureTest Cached] on didSave refresh: {after_msg}"
    );
    assert!(
        hover_after.contains("[PureTest Cached]"),
        "expected [PureTest Cached] on hover: {hover_after}"
    );
    assert!(
        hover_after.contains("pure_tests=1"),
        "expected pure_tests=1 on hover: {hover_after}"
    );

    // 4. Tamper NPC1 proof-cache root blob -> didSave publishes fail-closed severity=1 error!
    let cache_root_hex = fs::read_to_string(store_dir.join("ucm-proof-cache.root"))
        .expect("read cache root")
        .trim()
        .to_string();
    let cache_blob_path = store_dir
        .join("blobs")
        .join(&cache_root_hex[0..2])
        .join(&cache_root_hex[2..4])
        .join(format!("{cache_root_hex}.blob"));
    let mut corrupt = fs::read(&cache_blob_path).expect("read cache blob");
    corrupt[0] ^= 0xff;
    fs::write(&cache_blob_path, &corrupt).expect("write tampered cache blob");

    let mut tamper_in = Vec::new();
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}
    })));
    tamper_in.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didSave",
        "params": {
            "textDocument": { "uri": "file:///work/add.nssa" },
            "text": NSSA_ADD_VALID
        }
    })));
    tamper_in.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    tamper_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut reader = BufReader::new(Cursor::new(tamper_in));
    let mut out = Vec::new();
    run_lsp_session(&mut reader, &mut out, &store_dir, "main").expect("tamper session ok");
    let frames = parse_lsp_frames(&out);
    let tamper_diags = frames
        .iter()
        .find(|f| f["method"] == "textDocument/publishDiagnostics")
        .expect("tamper diag")["params"]["diagnostics"]
        .as_array()
        .expect("arr");
    assert_eq!(tamper_diags.len(), 1);
    assert_eq!(
        tamper_diags[0]["severity"], 1,
        "tampered NPC1 must emit error: {tamper_diags:?}"
    );
}

#[test]
fn lsp_test22_definition_ambiguous_fail_closed_and_rename_preview() {
    let dir = TempDirGuard::create("def_ambig_and_rename");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let _ = run_ucm_json_cmd(&["init", "--store", store_s, "--json"]);

    let mut by_nibble: BTreeMap<char, (String, String)> = BTreeMap::new();
    let mut collision: Option<(char, String, String, String)> = None;
    for idx in 0..32u64 {
        let src = format!(
            "fn f_{idx}(%a: i64) -> i64 {{\n  %c = const {idx}\n  %r = i64.add %a, %c\n  ret %r\n}}\n"
        );
        let fpath = dir.path().join(format!("f_{idx}.nssa"));
        fs::write(&fpath, &src).expect("write");
        let tpath = format!("pkg.f_{idx}");
        let res = run_ucm_json_cmd(&[
            "add",
            fpath.to_str().expect("utf8"),
            "--as",
            &tpath,
            "--store",
            store_s,
            "--json",
        ]);
        let root = res["dag_root"].as_str().expect("root").to_string();
        let nib = root.chars().next().expect("nibble");
        if let Some((prev_path, prev_root)) = by_nibble.get(&nib) {
            collision = Some((nib, prev_path.clone(), prev_root.clone(), tpath));
            break;
        }
        by_nibble.insert(nib, (tpath, root));
    }
    let (nibble, path_a, root_a, path_b) = collision.expect("pigeonhole collision");
    let head_before = fs::read_to_string(store_dir.join("ucm-branches").join("main.head"))
        .expect("read head before");

    let doc_text = format!("// refs: {path_a} #{root_a} #{nibble}\n");
    let path_col = doc_text.find(&path_a).expect("path col");
    let full_hash_col = doc_text.find(&format!("#{root_a}")).expect("full hash col");
    let ambig_col = doc_text.rfind(&format!("#{nibble}")).expect("ambig col");

    let mut input = Vec::new();
    // Pre-init rename must return -32002
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": path_col + 1 },
            "newName": "pkg.renamed"
        }
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {}
    })));
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": "file:///r.nssa", "version": 1, "text": doc_text }
        }
    })));
    // Full 64-hex definition -> resolves canonical noble-ucm:/// URI
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": full_hash_col + 4 }
        }
    })));
    // Ambiguous 1-hex definition -> MUST fail closed with E_NUCM_AMBIGUOUS_HASH (-32602)!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": ambig_col + 1 }
        }
    })));
    // prepareRename on path_a -> returns placeholder + exact range
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 12,
        "method": "textDocument/prepareRename",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": path_col + 1 }
        }
    })));
    // rename preview on path_a -> pkg.moved_fn (non-mutating WorkspaceEdit + nobleUcmRenamePreview)
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 13,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": path_col + 1 },
            "newName": "pkg.moved_fn"
        }
    })));
    // rename collision onto existing path_b -> MUST fail closed -32602!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 14,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": path_col + 1 },
            "newName": path_b
        }
    })));
    // rename on ambiguous hash -> MUST fail closed E_NUCM_AMBIGUOUS_HASH (-32602)!
    input.extend(frame_json(&json!({
        "jsonrpc": "2.0",
        "id": 15,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": "file:///r.nssa" },
            "position": { "line": 0, "character": ambig_col + 1 },
            "newName": "pkg.moved_ambig"
        }
    })));
    input.extend(frame_json(
        &json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" }),
    ));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("session ok");
    let frames = parse_lsp_frames(&output);

    assert_eq!(
        frames.iter().find(|f| f["id"] == 1).expect("pre")["error"]["code"],
        -32002
    );
    let init = frames.iter().find(|f| f["id"] == 2).expect("init");
    assert_eq!(
        init["result"]["capabilities"]["renameProvider"]["prepareProvider"],
        true
    );

    let full_def = frames.iter().find(|f| f["id"] == 10).expect("full def");
    assert_eq!(
        full_def["result"]["uri"],
        format!("noble-ucm:///main/{path_a}#{}", &root_a[..16])
    );

    let ambig_def = frames.iter().find(|f| f["id"] == 11).expect("ambig def");
    assert_eq!(ambig_def["error"]["code"], -32602);
    assert_eq!(
        ambig_def["error"]["data"]["error_code"],
        E_NUCM_AMBIGUOUS_HASH
    );

    let prep = frames.iter().find(|f| f["id"] == 12).expect("prep")["result"].clone();
    assert_eq!(prep["placeholder"], path_a);
    assert_eq!(prep["range"]["start"]["character"], path_col);

    let ren = frames.iter().find(|f| f["id"] == 13).expect("ren")["result"].clone();
    let edits = ren["changes"]["file:///r.nssa"].as_array().expect("edits");
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["newText"], "pkg.moved_fn");
    let preview = &ren["nobleUcmRenamePreview"];
    assert_eq!(preview["proposal_only"], true);
    assert_eq!(preview["store_mutated"], false);
    assert_eq!(preview["zero_cost_hash_preserved"], true);
    assert_eq!(preview["old_path"], path_a);
    assert_eq!(preview["new_path"], "pkg.moved_fn");
    assert_eq!(preview["dag_root"], root_a);
    assert_eq!(preview["execution_admitted"], false);
    assert!(preview["cli_command"]
        .as_str()
        .expect("cmd")
        .contains(&format!("noble ucm move {path_a} pkg.moved_fn")));

    assert_eq!(
        frames.iter().find(|f| f["id"] == 14).expect("collide")["error"]["code"],
        -32602
    );
    let ambig_ren = frames.iter().find(|f| f["id"] == 15).expect("ambig ren");
    assert_eq!(ambig_ren["error"]["code"], -32602);
    assert_eq!(
        ambig_ren["error"]["data"]["error_code"],
        E_NUCM_AMBIGUOUS_HASH
    );

    // Store MUST remain completely unmodified by read-only rename preview!
    let head_after = fs::read_to_string(store_dir.join("ucm-branches").join("main.head"))
        .expect("read head after");
    assert_eq!(
        head_before, head_after,
        "rename preview must NEVER mutate UCM store"
    );
}
