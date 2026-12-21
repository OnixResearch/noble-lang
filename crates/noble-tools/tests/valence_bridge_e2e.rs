#![forbid(unsafe_code)]
//! Wave 47 Pillar #7 E2E tests for:
//! - `noble guard-nssa <FILE> [--json]` and `--stdin` (`noble.guard-nssa.v1`)
//! - `noble valence-export` (`valence.verification-cache.v1`, strict TCB non-fabrication)
//! - `noble_guard_nssa` MCP tool dispatch & path/symlink confinement.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_tools::mcp_server::NobleMcpServer;
use noble_tools::valence_bridge::{
    compute_valence_key_hash, guard_nssa_source, ValenceVerificationCache,
    BADGE_NOBLE_NPKG_REFUTED, BADGE_NOBLE_NPKG_UNKNOWN, BADGE_NOBLE_NPKG_VERIFIED,
    GUARD_NSSA_SCHEMA_V1, VERIFICATION_CACHE_SCHEMA, VERIFICATION_RECEIPT_SCHEMA,
    VERIFIER_KIND_NOBLE_NPKG,
};
use noble_verify_core::npkg_core::{
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::validate_blake3_hex64;
use serde_json::{json, Value};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-valence-bridge-e2e-{label}-{}-{id}",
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

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    e[0..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_legacy_v1_npkg(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    sym_name: &str,
    exec_text: &[u8],
) -> Vec<u8> {
    let symtab = make_symtab_entry(sym_name, 0, exec_text.len() as u32, 64, "x86_64-baseline");
    let metadata =
        br#"{"schema":"npkg-metadata/v1","verification_depth":"authenticated_unreplayed"}"#;
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(exec_text);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    let abi_id = *blake3::hash(b"valence-bridge-test-abi").as_bytes();
    let payload_b3 = *blake3::hash(exec_text).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

const BOUND_SPEC_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"il\":1,\"succ\":0}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleSpecTag\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"NobleSpecVerified\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"NobleSpecProof\"}}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"s\"}}\n",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"e\"}}\n",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"NobleSpecId\"}}\n",
    "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"NobleExecText\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"sort\":1}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":1,\"value\":0}}\n",
    "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
    "{\"ie\":3,\"bvar\":0}\n",
    "{\"ie\":4,\"bvar\":1}\n",
    "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":4,\"name\":7,\"type\":3}}\n",
    "{\"ie\":6,\"forallE\":{\"binderInfo\":\"default\",\"body\":5,\"name\":6,\"type\":0}}\n",
    "{\"ie\":7,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":5,\"type\":2}}\n",
    "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":4,\"type\":2}}\n",
    "{\"ie\":9,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":5,\"type\":2}}\n",
    "{\"ie\":10,\"lam\":{\"binderInfo\":\"default\",\"body\":9,\"name\":4,\"type\":2}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":8,\"value\":10}}\n",
    "{\"ie\":11,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":7,\"type\":3}}\n",
    "{\"ie\":12,\"lam\":{\"binderInfo\":\"default\",\"body\":11,\"name\":6,\"type\":0}}\n",
    "{\"ie\":13,\"const\":{\"name\":2,\"us\":[]}}\n",
    "{\"ie\":14,\"app\":{\"arg\":4,\"fn\":13}}\n",
    "{\"ie\":15,\"app\":{\"arg\":3,\"fn\":14}}\n",
    "{\"ie\":16,\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":5,\"type\":2}}\n",
    "{\"ie\":17,\"forallE\":{\"binderInfo\":\"default\",\"body\":16,\"name\":4,\"type\":2}}\n",
    "{\"ie\":18,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":5,\"type\":2}}\n",
    "{\"ie\":19,\"lam\":{\"binderInfo\":\"default\",\"body\":18,\"name\":4,\"type\":2}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":17,\"value\":19}}\n"
);

fn bound_spec_full_ndjson(spec_id_hex: &str, exec_text_hex: &str) -> String {
    format!(
        "{BOUND_SPEC_BASE_NDJSON}\
{{\"in\":10,\"str\":{{\"pre\":8,\"str\":\"{spec_id_hex}\"}}}}\n\
{{\"in\":11,\"str\":{{\"pre\":9,\"str\":\"{exec_text_hex}\"}}}}\n\
{{\"in\":12,\"str\":{{\"pre\":0,\"str\":\"DeltaBoundSpecThm\"}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":10,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":11,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"ie\":20,\"const\":{{\"name\":10,\"us\":[]}}}}\n\
{{\"ie\":21,\"const\":{{\"name\":11,\"us\":[]}}}}\n\
{{\"ie\":22,\"app\":{{\"arg\":20,\"fn\":13}}}}\n\
{{\"ie\":23,\"app\":{{\"arg\":21,\"fn\":22}}}}\n\
{{\"ie\":24,\"const\":{{\"name\":3,\"us\":[]}}}}\n\
{{\"ie\":25,\"app\":{{\"arg\":20,\"fn\":24}}}}\n\
{{\"ie\":26,\"app\":{{\"arg\":21,\"fn\":25}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":12,\"type\":23,\"value\":26}}}}\n"
    )
}

#[test]
fn cli_guard_nssa_passes_mem_fill_supports_stdin_and_fails_closed_on_invalid() {
    let root = repo_root();
    let mem_fill_path = root.join("fixtures/pilot/mem_fill.nssa");

    // In-process latency check (<5ms)
    let src = fs::read_to_string(&mem_fill_path).expect("read mem_fill.nssa");
    let t0 = Instant::now();
    let inproc = guard_nssa_source("fixtures/pilot/mem_fill.nssa", &src);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert!(inproc.ok);
    assert!(
        elapsed_ms < 5.0,
        "guard_nssa_source took {elapsed_ms:.3} ms (expected < 5 ms)"
    );

    // CLI file mode
    let out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&mem_fill_path)
        .arg("--json")
        .output()
        .expect("run noble guard-nssa");
    assert!(
        out.status.success(),
        "guard-nssa failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(doc["schema"], GUARD_NSSA_SCHEMA_V1);
    assert_eq!(doc["ok"], true);
    assert_eq!(doc["functions"][0]["name"], "noble_mem_fill");
    assert_eq!(doc["functions"][0]["has_precondition"], true);
    assert_eq!(doc["functions"][0]["param_count"], 4);
    let file_hash = doc["functions"][0]["canonical_fn_blake3"]
        .as_str()
        .expect("canonical_fn_blake3 string");
    assert!(validate_blake3_hex64(file_hash, "canonical_fn_blake3").is_ok());

    // CLI --stdin mode with renamed variables & function name produces identical canonical_fn_blake3
    let renamed = "\
@pre readable_const 0 8
fn renamed_fill(buf.u8 %a, buf.u8 %b, %n: i64, %v: i64) -> i64 {
  %m = const 255
  %masked = i64.and %v, %m
  for %k in 0..%n {
    buf.store.u8 %b, %k, %masked
  }
  ret %n
}
";
    let mut child = Command::new(noble_bin())
        .args(["guard-nssa", "--stdin", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noble guard-nssa --stdin");
    child
        .stdin
        .as_mut()
        .expect("stdin pipe")
        .write_all(renamed.as_bytes())
        .expect("write stdin");
    let stdin_out = child.wait_with_output().expect("wait stdin");
    assert!(stdin_out.status.success());
    let stdin_doc: Value = serde_json::from_slice(&stdin_out.stdout).expect("stdin JSON");
    assert_eq!(stdin_doc["ok"], true);
    assert_eq!(stdin_doc["file"], "<stdin>");
    assert_eq!(
        stdin_doc["functions"][0]["canonical_fn_blake3"].as_str(),
        Some(file_hash)
    );

    // Invalid .nssa exits 1 with structured JSON error diagnostic
    let tmp = TempDirGuard::create("invalid");
    let bad_path = tmp.path().join("bad.nssa");
    fs::write(
        &bad_path,
        "fn bad(%a: i64) -> i64 {\n  %x = i64.add %a, %missing\n  ret %x\n}\n",
    )
    .expect("write bad.nssa");
    let bad_out = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&bad_path)
        .arg("--json")
        .output()
        .expect("run guard-nssa on bad.nssa");
    assert_eq!(bad_out.status.code(), Some(1));
    let bad_doc: Value = serde_json::from_slice(&bad_out.stdout).expect("bad JSON");
    assert_eq!(bad_doc["schema"], GUARD_NSSA_SCHEMA_V1);
    assert_eq!(bad_doc["ok"], false);
    assert_eq!(bad_doc["diagnostics"][0]["severity"], "error");
}

#[test]
fn cli_valence_export_strict_tcb_unverified_npkg_v3_and_tamper_controls() {
    let root = repo_root();
    let mem_fill_path = root.join("fixtures/pilot/mem_fill.nssa");
    let tmp = TempDirGuard::create("valence-export");

    let spec_id = *blake3::hash(b"w47-valence-bridge-spec").as_bytes();
    let contract_id = *blake3::hash(b"w47-valence-bridge-contract").as_bytes();
    let spec_id_hex = encode_hex(&spec_id);
    let contract_id_hex = encode_hex(&contract_id);

    // 1. Export WITHOUT --npkg MUST emit `verdict: "unknown"`, NEVER `"verified"`.
    let unverified_out_file = tmp.path().join("unverified_cache.json");
    let exp_unverified = Command::new(noble_bin())
        .args(["valence-export", "--nssa"])
        .arg(&mem_fill_path)
        .args([
            "--spec-id",
            &spec_id_hex,
            "--contract-id",
            &contract_id_hex,
            "--repo",
            "OnixResearch/noble-lang",
            "--out",
        ])
        .arg(&unverified_out_file)
        .arg("--json")
        .output()
        .expect("run valence-export without npkg");
    assert!(
        exp_unverified.status.success(),
        "valence-export without npkg failed: {}",
        String::from_utf8_lossy(&exp_unverified.stderr)
    );
    let cache_unverified: ValenceVerificationCache =
        serde_json::from_slice(&exp_unverified.stdout).expect("parse unverified cache JSON");
    cache_unverified.validate().expect("cache validates");
    assert_eq!(cache_unverified.schema, VERIFICATION_CACHE_SCHEMA);
    assert_eq!(cache_unverified.entries.len(), 1);
    let (key_hash, receipt_u) = cache_unverified.entries.iter().next().expect("one entry");
    assert_eq!(receipt_u.schema, VERIFICATION_RECEIPT_SCHEMA);
    assert_eq!(receipt_u.verifier_kind, VERIFIER_KIND_NOBLE_NPKG);
    assert_eq!(receipt_u.verdict.as_str(), "unknown");
    assert_eq!(receipt_u.provenance_badge, BADGE_NOBLE_NPKG_UNKNOWN);
    assert!(receipt_u.proof_artifact_hash.is_none());
    assert!(receipt_u.observed_repos.contains("OnixResearch/noble-lang"));
    assert_eq!(
        key_hash,
        &compute_valence_key_hash(
            &receipt_u.canonical_fn_blake3,
            &contract_id_hex,
            &spec_id_hex,
            VERIFIER_KIND_NOBLE_NPKG,
        )
    );
    let written_disk: ValenceVerificationCache =
        serde_json::from_slice(&fs::read(&unverified_out_file).expect("read out file"))
            .expect("parse disk file");
    assert_eq!(written_disk, cache_unverified);

    // 2. Build a real .unpkg AND a real proof-carrying .npkg v3 container via `noble`.
    let exec_text = [0x48u8, 0x31, 0xc0, 0xc3];
    let exec_text_hex = encode_hex(blake3::hash(&exec_text).as_bytes());
    let legacy_bytes = build_legacy_v1_npkg(spec_id, contract_id, "noble_mem_fill", &exec_text);
    let legacy_path = tmp.path().join("legacy.npkg");
    fs::write(&legacy_path, &legacy_bytes).expect("write legacy.npkg");

    let unpkg_path = tmp.path().join("mem_fill.unpkg");
    let pack_u = Command::new(noble_bin())
        .args(["pack-unpkg", "--in"])
        .arg(&legacy_path)
        .args(["--out"])
        .arg(&unpkg_path)
        .output()
        .expect("pack-unpkg");
    assert!(pack_u.status.success());

    // 2a. Passing .unpkg to --npkg MUST emit `unknown`, NEVER `verified`.
    let exp_unpkg = Command::new(noble_bin())
        .args(["valence-export", "--nssa"])
        .arg(&mem_fill_path)
        .args([
            "--spec-id",
            &spec_id_hex,
            "--contract-id",
            &contract_id_hex,
            "--npkg",
        ])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("valence-export with unpkg");
    assert!(exp_unpkg.status.success());
    let cache_unpkg: ValenceVerificationCache =
        serde_json::from_slice(&exp_unpkg.stdout).expect("parse unpkg cache");
    assert_eq!(
        cache_unpkg
            .entries
            .values()
            .next()
            .expect("entry")
            .verdict
            .as_str(),
        "unknown"
    );

    // 2b. Passing legacy v1 .npkg (no embedded NLD1 proof table) MUST emit `unknown`, NEVER `verified`.
    let exp_legacy = Command::new(noble_bin())
        .args(["valence-export", "--nssa"])
        .arg(&mem_fill_path)
        .args([
            "--spec-id",
            &spec_id_hex,
            "--contract-id",
            &contract_id_hex,
            "--npkg",
        ])
        .arg(&legacy_path)
        .arg("--json")
        .output()
        .expect("valence-export with legacy npkg");
    assert!(exp_legacy.status.success());
    let cache_legacy: ValenceVerificationCache =
        serde_json::from_slice(&exp_legacy.stdout).expect("parse legacy cache");
    assert_eq!(
        cache_legacy
            .entries
            .values()
            .next()
            .expect("entry")
            .verdict
            .as_str(),
        "unknown"
    );

    // 3. Upgrade .unpkg + real NLD1 delta -> real .npkg v3 container.
    let base_path = tmp.path().join("base.ndjson");
    let full_path = tmp.path().join("full.ndjson");
    let nld1_dir = tmp.path().join("proofs");
    fs::create_dir_all(&nld1_dir).expect("mkdir proofs");
    let nld1_path = nld1_dir.join("noble_mem_fill.nld1");
    fs::write(&base_path, BOUND_SPEC_BASE_NDJSON).expect("write base");
    fs::write(
        &full_path,
        bound_spec_full_ndjson(&spec_id_hex, &exec_text_hex),
    )
    .expect("write full");
    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_path)
        .args(["--full"])
        .arg(&full_path)
        .args(["--out"])
        .arg(&nld1_path)
        .output()
        .expect("delta encode");
    assert!(enc.status.success());

    let proved_npkg = tmp.path().join("proved_v3.npkg");
    let pack_v3 = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&unpkg_path)
        .args(["--nld1-dir"])
        .arg(&nld1_dir)
        .args(["--out"])
        .arg(&proved_npkg)
        .output()
        .expect("pack .npkg v3");
    assert!(
        pack_v3.status.success(),
        "pack v3 failed: {}",
        String::from_utf8_lossy(&pack_v3.stderr)
    );

    let npkg_v3_bytes = fs::read(&proved_npkg).expect("read proved_v3.npkg");
    let expected_npkg_hash = encode_hex(blake3::hash(&npkg_v3_bytes).as_bytes());

    // 3a. Valid .npkg v3 matching spec_id + contract_id emits `verified` + exact badge & hash!
    let exp_v3 = Command::new(noble_bin())
        .args(["valence-export", "--nssa"])
        .arg(&mem_fill_path)
        .args([
            "--spec-id",
            &spec_id_hex,
            "--contract-id",
            &contract_id_hex,
            "--npkg",
        ])
        .arg(&proved_npkg)
        .args(["--repo", "OnixResearch/noble-lang", "--json"])
        .output()
        .expect("valence-export with proved .npkg v3");
    assert!(exp_v3.status.success());
    let cache_v3: ValenceVerificationCache =
        serde_json::from_slice(&exp_v3.stdout).expect("parse v3 cache");
    cache_v3.validate().expect("v3 cache validates");
    let receipt_v3 = cache_v3.entries.values().next().expect("v3 entry");
    assert_eq!(receipt_v3.verdict.as_str(), "verified");
    assert_eq!(receipt_v3.provenance_badge, BADGE_NOBLE_NPKG_VERIFIED);
    assert_eq!(
        receipt_v3.proof_artifact_hash.as_deref(),
        Some(expected_npkg_hash.as_str())
    );

    // 3b. 1-bit tampered .npkg v3 MUST emit `refuted`, NEVER `verified`!
    let mut tampered_bytes = npkg_v3_bytes;
    let last_idx = tampered_bytes.len() - 1;
    tampered_bytes[last_idx] ^= 0x01;
    let tampered_path = tmp.path().join("tampered_v3.npkg");
    fs::write(&tampered_path, &tampered_bytes).expect("write tampered_v3.npkg");

    let exp_tampered = Command::new(noble_bin())
        .args(["valence-export", "--nssa"])
        .arg(&mem_fill_path)
        .args([
            "--spec-id",
            &spec_id_hex,
            "--contract-id",
            &contract_id_hex,
            "--npkg",
        ])
        .arg(&tampered_path)
        .arg("--json")
        .output()
        .expect("valence-export with tampered .npkg v3");
    assert!(exp_tampered.status.success());
    let cache_tampered: ValenceVerificationCache =
        serde_json::from_slice(&exp_tampered.stdout).expect("parse tampered cache");
    let receipt_t = cache_tampered.entries.values().next().expect("entry");
    assert_eq!(receipt_t.verdict.as_str(), "refuted");
    assert_eq!(receipt_t.provenance_badge, BADGE_NOBLE_NPKG_REFUTED);
}

#[test]
fn mcp_noble_guard_nssa_enforces_path_confinement_and_symlink_escape_rejection() {
    let root = repo_root();
    let server = NobleMcpServer::new(&root).expect("mcp server");

    // 1. Valid confined fixture succeeds with exact schema & execution_admitted=false.
    let ok_resp = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": { "ssa": "fixtures/pilot/mem_fill.nssa" }
            }
        }))
        .expect("ok resp");
    assert!(ok_resp.get("error").is_none());
    let payload = &ok_resp["result"]["structuredContent"];
    assert_eq!(payload["ok"], true);
    assert_eq!(payload["execution_admitted"], false);
    assert_eq!(payload["proof_replayed"], false);
    assert_eq!(payload["report"]["schema"], GUARD_NSSA_SCHEMA_V1);
    assert_eq!(payload["report"]["functions"][0]["name"], "noble_mem_fill");

    // 2. Path traversal and outside-repo paths rejected fail-closed.
    for (raw_path, expected_code) in [
        ("../../../etc/passwd", "E_MCP_PATH_TRAVERSAL"),
        ("/etc/passwd", "E_MCP_PATH_OUTSIDE_REPO"),
        ("README.md", "E_MCP_INVALID_EXTENSION"),
        ("fixtures/nonexistent.nssa", "E_MCP_PATH_NOT_FOUND"),
    ] {
        let resp = server
            .handle_json_rpc_message(&json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "noble_guard_nssa",
                    "arguments": { "ssa": raw_path }
                }
            }))
            .expect("err resp");
        assert_eq!(resp["error"]["code"], -32602);
        assert_eq!(resp["error"]["data"]["error_code"], expected_code);
    }

    // 3. Symlink inside repo pointing outside repo MUST fail with E_MCP_SYMLINK_ESCAPE.
    #[cfg(unix)]
    {
        let sandbox_repo = TempDirGuard::create("mcp-repo");
        let outside_dir = TempDirGuard::create("mcp-outside");
        let outside_nssa = outside_dir.path().join("secret.nssa");
        fs::write(&outside_nssa, "fn s(%a: i64) -> i64 {\n  ret %a\n}\n")
            .expect("write outside nssa");
        let link_inside = sandbox_repo.path().join("escape.nssa");
        std::os::unix::fs::symlink(&outside_nssa, &link_inside).expect("create symlink");

        let sandbox_server = NobleMcpServer::new(sandbox_repo.path()).expect("sandbox server");
        let esc_resp = sandbox_server
            .handle_json_rpc_message(&json!({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "noble_guard_nssa",
                    "arguments": { "ssa": "escape.nssa" }
                }
            }))
            .expect("escape resp");
        assert_eq!(esc_resp["error"]["code"], -32602);
        assert_eq!(
            esc_resp["error"]["data"]["error_code"],
            "E_MCP_SYMLINK_ESCAPE"
        );
    }
}
