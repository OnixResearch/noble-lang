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
use noble_tools::ucm_cli::{
    run_ucm_cli, E_NUCM_AMBIGUOUS_HASH, E_NUCM_IO, E_NUCM_REMOTE_TAMPER,
};
use noble_tools::ucm_lsp::{
    run_lsp_session, E_NUCM_LSP_CAPACITY, E_NUCM_LSP_FRAME_TOO_LARGE, E_NUCM_LSP_PROTOCOL,
    E_NUCM_LSP_UNCLEAN_EXIT, LSP_DIAGNOSTIC_SOURCE, LSP_SERVER_NAME, MAX_LSP_DOC_BYTES,
    MAX_LSP_HEADER_LINE_BYTES, MAX_LSP_MESSAGE_BYTES,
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
    assert_eq!(frames[0]["result"]["capabilities"]["definitionProvider"], true);
    assert_eq!(frames[0]["result"]["capabilities"]["workspaceSymbolProvider"], true);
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
    assert_eq!(frames[1]["params"]["diagnostics"].as_array().expect("arr").len(), 0);

    // 3. didChange broken .nssa -> >= 1 error diagnostic
    assert_eq!(frames[2]["method"], "textDocument/publishDiagnostics");
    let diags = frames[2]["params"]["diagnostics"].as_array().expect("arr");
    assert!(!diags.is_empty(), "broken .nssa must publish diagnostics");
    assert_eq!(diags[0]["severity"], 1);
    assert_eq!(diags[0]["source"], LSP_DIAGNOSTIC_SOURCE);
    assert_eq!(diags[0]["range"]["start"]["line"], 1);

    // 4. didSave fixed .nssa -> 0 diagnostics
    assert_eq!(frames[3]["method"], "textDocument/publishDiagnostics");
    assert_eq!(frames[3]["params"]["diagnostics"].as_array().expect("arr").len(), 0);

    // 5. unknown method -> -32601 MethodNotFound
    assert_eq!(frames[4]["id"], 2);
    assert_eq!(frames[4]["error"]["code"], -32601);

    // 6. didClose -> empty diagnostics
    assert_eq!(frames[5]["method"], "textDocument/publishDiagnostics");
    assert_eq!(frames[5]["params"]["diagnostics"].as_array().expect("arr").len(), 0);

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

    let doc_text = format!(
        "// ref hash #{hash_prefix12} and path math.add\n{NSSA_ADD_VALID}"
    );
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown" })));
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
        assert!(md.contains(&format!("#{add_dag_root}")), "{label} missing #dag_root: {md}");
        assert!(md.contains(&add_sig), "{label} missing signature_digest: {md}");
        assert!(md.contains(&spec_hex), "{label} missing spec_id: {md}");
        assert!(md.contains("app.double_add"), "{label} missing reverse-dep caller: {md}");
        assert!(md.contains("npkg_v3"), "{label} missing .npkg v3 status: {md}");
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
    assert!(buf_md.contains("arity"), "buffer hover missing arity: {buf_md}");
    assert!(buf_md.contains("dag_nodes"), "buffer hover missing dag_nodes: {buf_md}");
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 5, "method": "shutdown" })));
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
    assert!(def_unk["result"].is_null(), "unknown symbol must return null");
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 6, "method": "shutdown" })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main").expect("sym session ok");

    let frames = parse_lsp_frames(&output);
    let by_prefix = frames
        .iter()
        .find(|f| f["id"] == 2)
        .expect("prefix")["result"]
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

    let by_hash = frames
        .iter()
        .find(|f| f["id"] == 3)
        .expect("hash")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(by_hash.len(), 1);
    assert_eq!(by_hash[0]["name"], "crypto.xor_pair");

    let all_syms = frames
        .iter()
        .find(|f| f["id"] == 4)
        .expect("all")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(all_syms.len(), 2);

    let by_doc = frames
        .iter()
        .find(|f| f["id"] == 5)
        .expect("doc")["result"]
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 50, "method": "shutdown" })));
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
        let f = frames.iter().find(|x| x["id"] == id).expect("unicode frame");
        assert!(f["result"].is_null(), "expected null for id={id}, got {f:?}");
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
        "find",
        "--store",
        store_s,
        "--branch",
        "dev",
        "--prefix",
        "core.add",
        "--json",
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
    session_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" })));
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" })));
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
    pareto_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" })));
    pareto_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(pareto_in));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("session handles tamper as RPC error");
    let frames = parse_lsp_frames(&output);
    let hover_err = frames.iter().find(|f| f["id"] == 2).expect("hover resp");
    assert_eq!(hover_err["error"]["code"], -32603, "got: {hover_err:?}");
    assert_eq!(hover_err["error"]["data"]["error_code"], E_NUCM_REMOTE_TAMPER);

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
    snap_in.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 13, "method": "shutdown" })));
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" })));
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
    let doc_text = format!(
        "// ambig #{nibble} upper #{upper_prefix12} dbl ##{lower_prefix12}\n{src_a}"
    );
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 14, "method": "shutdown" })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("ambiguous/uppercase hash session ok");
    let frames = parse_lsp_frames(&output);

    let ambig_md = frames
        .iter()
        .find(|f| f["id"] == 10)
        .expect("ambig hover")["result"]["contents"]["value"]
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

    let upper_md = frames
        .iter()
        .find(|f| f["id"] == 11)
        .expect("upper hover")["result"]["contents"]["value"]
        .as_str()
        .expect("upper md");
    assert!(upper_md.contains(&path_a), "upper hover: {upper_md}");
    assert!(upper_md.contains(&format!("#{root_a}")), "upper hover: {upper_md}");

    let upper_def = frames
        .iter()
        .find(|f| f["id"] == 12)
        .expect("upper def");
    assert_eq!(upper_def["result"]["uri"], expected_uri_a);

    let dbl_md = frames
        .iter()
        .find(|f| f["id"] == 13)
        .expect("dbl hover")["result"]["contents"]["value"]
        .as_str()
        .expect("dbl md");
    assert!(dbl_md.contains(&path_a), "double-hash hover: {dbl_md}");
    assert!(dbl_md.contains(&format!("#{root_a}")), "double-hash hover: {dbl_md}");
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("divergent buffer session ok");

    let frames = parse_lsp_frames(&output);
    let md = frames
        .iter()
        .find(|f| f["id"] == 2)
        .expect("hover resp")["result"]["contents"]["value"]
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
    assert!(md.contains("- **spec_id**: `none`"), "expected spec_id none: {md}");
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" })));
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    run_lsp_session(&mut reader, &mut output, &store_dir, "main")
        .expect("doc sync session ok");

    let frames = parse_lsp_frames(&output);
    let diag_frames: Vec<&Value> = frames
        .iter()
        .filter(|f| f["method"] == "textDocument/publishDiagnostics")
        .collect();
    // Exactly 4 publishDiagnostics: didOpen(0), incremental refusal(1), didSave v1(0), oversized(1).
    // The 5th step (didSave after eviction) MUST emit NO diagnostics!
    assert_eq!(diag_frames.len(), 4, "diag frames: {diag_frames:?}");
    assert_eq!(diag_frames[0]["params"]["diagnostics"].as_array().expect("arr").len(), 0);
    assert_eq!(diag_frames[1]["params"]["diagnostics"][0]["code"], E_NUCM_LSP_PROTOCOL);
    assert_eq!(diag_frames[2]["params"]["diagnostics"].as_array().expect("arr").len(), 0);
    assert_eq!(diag_frames[3]["params"]["diagnostics"][0]["code"], E_NUCM_LSP_CAPACITY);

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
            return Err(io::Error::new(io::ErrorKind::Interrupted, "simulated EINTR"));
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
    input.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" })));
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
    part2.extend(frame_json(&json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" })));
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
    let syms_before = frames
        .iter()
        .find(|f| f["id"] == 2)
        .expect("syms before")["result"]
        .as_array()
        .expect("arr");
    let syms_after = frames
        .iter()
        .find(|f| f["id"] == 3)
        .expect("syms after")["result"]
        .as_array()
        .expect("arr");
    assert_eq!(syms_before.len(), 1);
    assert_eq!(syms_after.len(), 2);
}
