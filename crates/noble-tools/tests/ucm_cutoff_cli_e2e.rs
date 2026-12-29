#![forbid(unsafe_code)]
//! End-to-end CLI integration tests for `noble ucm cutoff-check`.
//!
//! Verifies:
//! 1. Valid term with frozen `spec_id`, callers, transitive downstream callers, and a committed
//!    `world_root.hex` Pareto frontier carrying a real `ProofAdmitted` `.npkg` v3 candidate
//!    (including stack-budget filtering via `--max-callee-stack`, `#hash` selector, and text output).
//! 2. Nonexistent `--store` fails closed with `E_NUCM_STORE` and NEVER `mkdir`s the typo directory.
//! 3. Missing `spec_id` produces an honest read-only diagnostic (`zero_reproof_ready: false`,
//!    `execution_admitted: false`, non-null `diagnostic`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, load_world_root, AdmittedParetoCandidate,
    ParetoCandidateMetrics, WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_tools::ucm_cli::{E_NUCM_STORE, E_NUCM_USAGE};
use noble_tools::ucm_cutoff_cli::UCM_CUTOFF_CHECK_SCHEMA_V1;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::Value;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-cutoff-cli-e2e-{label}-{}-{id}",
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

fn run_ucm(args: &[&str]) -> Output {
    Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .output()
        .expect("execute noble ucm")
}

fn run_ucm_json_ok(args: &[&str]) -> Value {
    let out = run_ucm(args);
    assert!(
        out.status.success(),
        "expected success for `noble ucm {:?}`\nstdout={}\nstderr={}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse ucm JSON stdout")
}

const NSSA_LEAF: &str = "\
fn leaf_fn(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_MID: &str = "\
fn mid_fn(%x: i64, %y: i64) -> i64 {
  %r = i64.mul %x, %y
  ret %r
}
";

const NSSA_APP: &str = "\
fn app_fn(%x: i64, %y: i64) -> i64 {
  %r = i64.sub %x, %y
  ret %r
}
";

const NSSA_SVC: &str = "\
fn svc_fn(%x: i64, %y: i64) -> i64 {
  %r = i64.xor %x, %y
  ret %r
}
";

const CLI_TARGET_ROOT: &str = "NobleCliCutoff.code_ok";
const CLI_CODE_DEF: &str = "NobleCliCutoffCode";
const CLI_SYMBOL_NAME: &str = "cli_cutoff_leaf";

const CLI_LEAN_BASE_SRC: &str = r#"
def cliCutoffSem (xs : List UInt8) : Prop := xs = xs
theorem cliCutoffSem_ok (xs : List UInt8) : cliCutoffSem xs := rfl
def cliCutoffAnchor : List UInt8 := [0x00, 0x01]
theorem cliCutoffAnchor_ok : cliCutoffSem cliCutoffAnchor := cliCutoffSem_ok cliCutoffAnchor
"#;

struct CliAdmitFixture {
    base_ndjson: String,
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
    next_in: u32,
    next_ie: u32,
    list_u8_ty_ie: u32,
    list_nil_u8_ie: u32,
    list_cons_u8_ie: u32,
    ofnat_u8_ie: u32,
    uint8_inst_ofnat_ie: u32,
    sem_ie: u32,
    sem_ok_ie: u32,
}

fn find_lean435_bin_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return p;
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for entry in std::env::split_paths(&path_var) {
            if entry.join("lean").is_file() && entry.join("leanexport").is_file() {
                return entry;
            }
        }
    }
    if let Ok(entries) = fs::read_dir(Path::new("/nix").join("store")) {
        let mut candidates: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("-noble-lean-release-4.35.0"))
            })
            .map(|p| p.join("bin"))
            .filter(|b| b.join("lean").is_file() && b.join("leanexport").is_file())
            .collect();
        candidates.sort();
        if let Some(found) = candidates.into_iter().next() {
            return found;
        }
    }
    panic!("Lean 4.35 (`lean` + `leanexport`) not found");
}

fn cli_expected_statement() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("cliCutoffSem".to_string()),
        OptionBNoStdExprAst::Const(CLI_CODE_DEF.to_string()),
    )
}

fn encode_cli_nld1(fix: &CliAdmitFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{CLI_CODE_DEF}\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleCliCutoff\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{thm_in},\"str\":{{\"pre\":{ns_in},\"str\":\"code_ok\"}}}}\n"
    ));
    let mut next_ie = fix.next_ie;
    let mut tail_ie = fix.list_nil_u8_ie;
    for &b in code.iter().rev() {
        let lit_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!("{{\"ie\":{lit_ie},\"natVal\":\"{b}\"}}\n"));
        let ofnat_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{ofnat_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.ofnat_u8_ie
        ));
        let inst_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{inst_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.uint8_inst_ofnat_ie
        ));
        let elem_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{elem_ie},\"app\":{{\"fn\":{ofnat_lit},\"arg\":{inst_lit}}}}}\n"
        ));
        let cons_elem = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_elem},\"app\":{{\"fn\":{},\"arg\":{elem_ie}}}}}\n",
            fix.list_cons_u8_ie
        ));
        let cons_full = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_elem},\"arg\":{tail_ie}}}}}\n"
        ));
        tail_ie = cons_full;
    }
    let code_const_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{code_const_ie},\"const\":{{\"name\":{code_in},\"us\":[]}}}}\n"
    ));
    let thm_ty_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{thm_ty_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.sem_ie
    ));
    let thm_val_ie = next_ie;
    full.push_str(&format!(
        "{{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.sem_ok_ie
    ));
    full.push_str(&format!(
        "{{\"def\":{{\"name\":{code_in},\"type\":{},\"value\":{tail_ie},\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
        fix.list_u8_ty_ie
    ));
    full.push_str(&format!(
        "{{\"thm\":{{\"name\":{thm_in},\"type\":{thm_ty_ie},\"value\":{thm_val_ie},\"levelParams\":[]}}}}\n"
    ));
    encode_delta_from_text_export(
        &full,
        fix.checkpoint.base_decl_names(),
        fix.checkpoint.closure_blake3(),
    )
    .expect("encode NLD1")
}

fn cli_fixture() -> &'static CliAdmitFixture {
    static FIX: OnceLock<CliAdmitFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-cli-cutoff-lean-base-{pid}"));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("create lean tmp dir");
        let lean_path = tmp_dir.join("CliCutoffBase.lean");
        let olean_path = tmp_dir.join("CliCutoffBase.olean");
        fs::write(&lean_path, CLI_LEAN_BASE_SRC).expect("write lean");
        let path_env = format!(
            "{}:{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let compile = Command::new(bin_dir.join("lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("run lean");
        assert!(compile.status.success(), "lean compile failed");
        let export = Command::new(bin_dir.join("leanexport"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("CliCutoffBase")
            .arg("--")
            .arg("cliCutoffAnchor_ok")
            .arg("cliCutoffSem_ok")
            .output()
            .expect("run leanexport");
        let _ = fs::remove_dir_all(&tmp_dir);
        assert!(export.status.success(), "leanexport failed");
        let mut base_ndjson = String::from_utf8(export.stdout).expect("utf8");
        if !base_ndjson.ends_with('\n') {
            base_ndjson.push('\n');
        }

        let mut max_in = 0u32;
        let mut max_ie = 0u32;
        let mut names: BTreeMap<u32, String> = BTreeMap::new();
        let mut apps: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let mut consts: BTreeMap<u32, u32> = BTreeMap::new();
        let mut anchor_def: Option<(u32, u32)> = None;
        let mut anchor_thm_val: Option<u32> = None;
        for line in base_ndjson.lines() {
            let v: Value = serde_json::from_str(line).expect("ndjson");
            if let Some(id) = v.get("in").and_then(Value::as_u64) {
                let id = id as u32;
                max_in = max_in.max(id);
                if let Some(s) = v.get("str") {
                    let pre = s["pre"].as_u64().expect("pre") as u32;
                    let seg = s["str"].as_str().expect("str");
                    let full_name = if pre == 0 {
                        seg.to_string()
                    } else {
                        format!("{}.{seg}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                } else if let Some(n) = v.get("num") {
                    let pre = n["pre"].as_u64().expect("pre") as u32;
                    let num = n["i"].as_u64().expect("num");
                    let full_name = if pre == 0 {
                        num.to_string()
                    } else {
                        format!("{}.{num}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                }
            } else if let Some(id) = v.get("ie").and_then(Value::as_u64) {
                let id = id as u32;
                max_ie = max_ie.max(id);
                if let Some(app) = v.get("app") {
                    apps.insert(
                        id,
                        (
                            app["fn"].as_u64().expect("fn") as u32,
                            app["arg"].as_u64().expect("arg") as u32,
                        ),
                    );
                } else if let Some(c) = v.get("const") {
                    consts.insert(id, c["name"].as_u64().expect("cname") as u32);
                }
            } else if let Some(def) = v.get("def") {
                let nm_id = def["name"].as_u64().expect("def name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("cliCutoffAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("thm name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("cliCutoffAnchor_ok") {
                    anchor_thm_val = Some(thm["value"].as_u64().expect("tval") as u32);
                }
            }
        }
        let (list_u8_ty_ie, anchor_val_ie) = anchor_def.expect("anchor def");
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        let (ofnat_lit0_ie, inst_lit0_ie) = apps[&elem0_ie];
        let (ofnat_u8_ie, _) = apps[&ofnat_lit0_ie];
        let (uint8_inst_ofnat_ie, _) = apps[&inst_lit0_ie];
        let (sem_ok_ie, _) = apps[&anchor_thm_val.expect("anchor thm")];
        let sem_ie = *consts
            .iter()
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("cliCutoffSem"))
            .expect("cliCutoffSem")
            .0;

        let limits = KernelCheckLimits {
            max_steps: 20_000_000,
            max_depth: 512,
            max_expr_nodes: 1_000_000,
            max_decls: 100_000,
        };
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint");
        let mut fix = CliAdmitFixture {
            base_ndjson,
            checkpoint,
            meaning_pin: [0u8; 32],
            limits,
            next_in: max_in + 1,
            next_ie: max_ie + 1,
            list_u8_ty_ie,
            list_nil_u8_ie,
            list_cons_u8_ie,
            ofnat_u8_ie,
            uint8_inst_ofnat_ie,
            sem_ie,
            sem_ok_ie,
        };
        let spec_nld1 = encode_cli_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &cli_expected_statement(),
            CLI_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("meaning closure");
        fix
    })
}

fn host_isa_profile() -> (NpkgCoreIsaProfile, u16) {
    #[cfg(target_arch = "aarch64")]
    {
        (NpkgCoreIsaProfile::Aarch64Neon, 183u16)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        (NpkgCoreIsaProfile::X86_64Baseline, 62u16)
    }
}

fn mock_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn seed_proof_admitted_pareto_in_store(
    store_dir: &Path,
    spec_id: &Blake3Hex32,
    stack_bound_bytes: u32,
    step_bound: u64,
) -> String {
    let fix = cli_fixture();
    let (isa_profile, e_machine) = host_isa_profile();
    let code = blake3::hash(b"cli-cutoff-admitted-code").as_bytes()[..8].to_vec();
    let nld1 = encode_cli_nld1(fix, &code);
    let elf_payload = mock_elf64(e_machine, &code);
    let sym = NpkgV3BuildSymbol {
        name: CLI_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: CLI_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *blake3::hash(b"cli-cutoff-contract").as_bytes(),
        abi_id: *blake3::hash(b"cli-cutoff-abi").as_bytes(),
        metadata_bytes: b"cli-cutoff",
        exec_text_bytes: &code,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build npkg v3");

    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural parse");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (isa_profile.as_str().to_string(), CLI_SYMBOL_NAME.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), cli_expected_statement());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: CLI_CODE_DEF.to_string(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: fix.meaning_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fix.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: fix.limits,
    };
    let admitted = verify_npkg_v3_and_admit(&npkg_bytes, &auth, &policy).expect("admit npkg");
    let cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("admitted pareto candidate");

    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    sharded
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    let proof_digest = Blake3Hex32::from_bytes(*view.proof_table_blake3());
    sharded
        .put_blob_verified(&proof_digest, view.proof_table_slice())
        .expect("put proof");

    let pareto_receipt =
        insert_pareto_candidate(&mut sharded, None, cand).expect("insert pareto candidate");
    let committed = commit_world_root(
        &mut sharded,
        WorldRootCommitInput::genesis(
            None,
            Some(pareto_receipt.new_pareto_root().clone()),
            None,
            None,
        ),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.to_path_buf()).expect("open world ref");
    world_ref
        .compare_and_swap(None, &committed)
        .expect("cas world root");
    isa_profile.as_str().to_string()
}

#[test]
fn cutoff_check_nonexistent_store_fails_closed_without_mkdir() {
    let tmp = TempDirGuard::create("no-mkdir");
    let missing_store = tmp.path().join("typo-nonexistent-store");
    assert!(!missing_store.exists());

    let out = run_ucm(&[
        "cutoff-check",
        "math.leaf",
        "--store",
        missing_store.to_str().expect("utf8"),
        "--json",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(E_NUCM_STORE), "stderr={stderr}");
    assert!(
        !missing_store.exists(),
        "read-only cutoff-check MUST NOT mkdir nonexistent --store directory"
    );
}

#[test]
fn cutoff_check_missing_spec_id_emits_honest_diagnostic() {
    let tmp = TempDirGuard::create("missing-spec");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("leaf.nssa");
    let mid_f = tmp.path().join("mid.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    fs::write(&mid_f, NSSA_MID).expect("write mid");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    let leaf_root = add_leaf["dag_root"].as_str().expect("leaf root");
    let _ = run_ucm_json_ok(&[
        "add",
        mid_f.to_str().expect("utf8"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--callee-root",
        leaf_root,
        "--json",
    ]);

    let report = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(report["schema"].as_str(), Some(UCM_CUTOFF_CHECK_SCHEMA_V1));
    assert_eq!(report["execution_admitted"].as_bool(), Some(false));
    assert!(report["spec_id"].is_null());
    assert_eq!(report["zero_reproof_ready"].as_bool(), Some(false));
    assert_eq!(report["direct_caller_count"].as_u64(), Some(1));
    assert_eq!(report["abstract_eligible_direct_callers"].as_u64(), Some(0));
    assert_eq!(report["concrete_reproof_direct_callers"].as_u64(), Some(1));
    assert_eq!(report["downstream_reproofs_saveable"].as_u64(), Some(0));
    assert!(
        report["diagnostic"]
            .as_str()
            .is_some_and(|d| d.contains("spec_id")),
        "expected missing spec_id diagnostic, got {:?}",
        report["diagnostic"]
    );
}

#[test]
fn cutoff_check_valid_term_with_proof_admitted_pareto_and_stack_budget() {
    let tmp = TempDirGuard::create("valid-pareto");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("leaf.nssa");
    let mid_f = tmp.path().join("mid.nssa");
    let app_f = tmp.path().join("app.nssa");
    let svc_f = tmp.path().join("svc.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    fs::write(&mid_f, NSSA_MID).expect("write mid");
    fs::write(&app_f, NSSA_APP).expect("write app");
    fs::write(&svc_f, NSSA_SVC).expect("write svc");

    let leaf_spec = Blake3Hex32::of_bytes(b"spec:cli_leaf_v1");
    let leaf_spec_hex = leaf_spec.to_hex();
    let mid_spec_hex = Blake3Hex32::of_bytes(b"spec:cli_mid_v1").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--spec-id",
        &leaf_spec_hex,
        "--json",
    ]);
    let leaf_root = add_leaf["dag_root"].as_str().expect("leaf root").to_string();

    let add_mid = run_ucm_json_ok(&[
        "add",
        mid_f.to_str().expect("utf8"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--spec-id",
        &mid_spec_hex,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let mid_root = add_mid["dag_root"].as_str().expect("mid root").to_string();

    let add_app = run_ucm_json_ok(&[
        "add",
        app_f.to_str().expect("utf8"),
        "--as",
        "app.pipeline",
        "--store",
        store_s,
        "--callee-root",
        &mid_root,
        "--json",
    ]);
    let app_root = add_app["dag_root"].as_str().expect("app root").to_string();

    let _ = run_ucm_json_ok(&[
        "add",
        svc_f.to_str().expect("utf8"),
        "--as",
        "app.service",
        "--store",
        store_s,
        "--callee-root",
        &app_root,
        "--json",
    ]);

    let host_isa = seed_proof_admitted_pareto_in_store(&store_dir, &leaf_spec, 96, 370);

    // 1. Budget 128 >= 96 -> zero_reproof_ready == true with host ISA listed!
    let ok_report = run_ucm_json_ok(&[
        "cutoff-check",
        "math.leaf",
        "--store",
        store_s,
        "--max-callee-stack",
        "128",
        "--json",
    ]);
    assert_eq!(ok_report["schema"].as_str(), Some(UCM_CUTOFF_CHECK_SCHEMA_V1));
    assert_eq!(ok_report["execution_admitted"].as_bool(), Some(false));
    assert_eq!(ok_report["spec_id"].as_str(), Some(leaf_spec_hex.as_str()));
    assert_eq!(ok_report["direct_caller_count"].as_u64(), Some(1));
    assert_eq!(ok_report["abstract_eligible_direct_callers"].as_u64(), Some(1));
    assert_eq!(ok_report["transitive_downstream_count"].as_u64(), Some(3));
    assert_eq!(ok_report["downstream_reproofs_saveable"].as_u64(), Some(3));
    assert_eq!(ok_report["proof_admitted_candidates_total"].as_u64(), Some(1));
    assert_eq!(ok_report["zero_reproof_ready"].as_bool(), Some(true));
    assert!(ok_report["diagnostic"].is_null());
    let isas: Vec<&str> = ok_report["proof_admitted_isas"]
        .as_array()
        .expect("proof_admitted_isas array")
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(isas, vec![host_isa.as_str()]);

    // 2. Hash selector with tighter stack budget (64 < 96) -> zero_reproof_ready == false!
    let hash_sel = format!("#{}", &leaf_root[..12]);
    let tight_report = run_ucm_json_ok(&[
        "cutoff-check",
        &hash_sel,
        "--store",
        store_s,
        "--max-callee-stack=64",
        "--json",
    ]);
    assert_eq!(tight_report["path"].as_str(), Some("math.leaf"));
    assert_eq!(tight_report["zero_reproof_ready"].as_bool(), Some(false));
    assert_eq!(
        tight_report["proof_admitted_isas"]
            .as_array()
            .expect("array")
            .len(),
        0
    );
    assert!(tight_report["diagnostic"].is_string());

    // 3. Text output mode and `--help` both succeed cleanly.
    let text_out = run_ucm(&["cutoff-check", "math.leaf", "--store", store_s]);
    assert!(text_out.status.success());
    let text_stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(text_stdout.contains("Noble UCM Cutoff Check"));
    assert!(text_stdout.contains("execution_admitted : false"));

    let help_out = run_ucm(&["cutoff-check", "--help"]);
    assert!(help_out.status.success());
}

#[test]
fn cutoff_check_zero_reproof_ready_requires_abstract_callers_and_zero_concrete_callers() {
    let tmp = TempDirGuard::create("p2-3-ready");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("leaf.nssa");
    let mid_f = tmp.path().join("mid.nssa");
    let raw_f = tmp.path().join("raw.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    fs::write(&mid_f, NSSA_MID).expect("write mid");
    fs::write(&raw_f, NSSA_APP).expect("write raw");

    let leaf_spec = Blake3Hex32::of_bytes(b"spec:cli_p23_leaf");
    let leaf_spec_hex = leaf_spec.to_hex();
    let mid_spec_hex = Blake3Hex32::of_bytes(b"spec:cli_p23_mid").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--spec-id",
        &leaf_spec_hex,
        "--json",
    ]);
    let leaf_root = add_leaf["dag_root"].as_str().expect("leaf root").to_string();
    let _host_isa = seed_proof_admitted_pareto_in_store(&store_dir, &leaf_spec, 96, 370);

    // 1. Zero direct callers -> zero_reproof_ready MUST be false with clear diagnostic!
    let zero_callers = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(zero_callers["abstract_eligible_direct_callers"].as_u64(), Some(0));
    assert_eq!(zero_callers["concrete_reproof_direct_callers"].as_u64(), Some(0));
    assert_eq!(zero_callers["zero_reproof_ready"].as_bool(), Some(false));
    assert!(
        zero_callers["diagnostic"]
            .as_str()
            .is_some_and(|d| d.contains("zero abstract-spec-eligible direct callers")),
        "expected zero-callers diagnostic, got {:?}",
        zero_callers["diagnostic"]
    );

    // 2. Add one abstract-eligible caller -> zero_reproof_ready becomes true!
    let _ = run_ucm_json_ok(&[
        "add",
        mid_f.to_str().expect("utf8"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--spec-id",
        &mid_spec_hex,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let ready = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(ready["zero_reproof_ready"].as_bool(), Some(true));
    assert!(ready["diagnostic"].is_null());

    // 3. Add a concrete caller without --spec-id -> zero_reproof_ready MUST flip back to false!
    let _ = run_ucm_json_ok(&[
        "add",
        raw_f.to_str().expect("utf8"),
        "--as",
        "math.raw",
        "--store",
        store_s,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let mixed = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(mixed["abstract_eligible_direct_callers"].as_u64(), Some(1));
    assert_eq!(mixed["concrete_reproof_direct_callers"].as_u64(), Some(1));
    assert_eq!(mixed["zero_reproof_ready"].as_bool(), Some(false));
    assert!(
        mixed["diagnostic"]
            .as_str()
            .is_some_and(|d| d.contains("concrete reproof")),
        "expected concrete-reproof diagnostic, got {:?}",
        mixed["diagnostic"]
    );
}

#[test]
fn cutoff_check_negative_controls_tamper_symlink_and_bad_flags() {
    let tmp = TempDirGuard::create("p3-2-neg");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("leaf.nssa");
    let mid_f = tmp.path().join("mid.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    fs::write(&mid_f, NSSA_MID).expect("write mid");

    let leaf_spec = Blake3Hex32::of_bytes(b"spec:cli_p32_leaf");
    let leaf_spec_hex = leaf_spec.to_hex();
    let mid_spec_hex = Blake3Hex32::of_bytes(b"spec:cli_p32_mid").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--spec-id",
        &leaf_spec_hex,
        "--json",
    ]);
    let leaf_root = add_leaf["dag_root"].as_str().expect("leaf root").to_string();
    let _ = run_ucm_json_ok(&[
        "add",
        mid_f.to_str().expect("utf8"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--spec-id",
        &mid_spec_hex,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let _host_isa = seed_proof_admitted_pareto_in_store(&store_dir, &leaf_spec, 96, 370);

    // 1. Unknown flag -> E_NUCM_USAGE
    let out = run_ucm(&["cutoff-check", "math.leaf", "--store", store_s, "--bogus"]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(E_NUCM_USAGE), "stderr={stderr}");

    // 2. Duplicate flags (--json, --store, --branch, --max-callee-stack) -> E_NUCM_USAGE
    for dup_args in [
        vec!["cutoff-check", "math.leaf", "--store", store_s, "--json", "--json"],
        vec!["cutoff-check", "math.leaf", "--store", store_s, "--store", store_s],
        vec!["cutoff-check", "math.leaf", "--store", store_s, "--branch", "main", "--branch", "main"],
        vec![
            "cutoff-check",
            "math.leaf",
            "--store",
            store_s,
            "--max-callee-stack",
            "64",
            "--max-callee-stack",
            "128",
        ],
    ] {
        let out = run_ucm(&dup_args);
        assert!(!out.status.success(), "duplicate args must fail: {dup_args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_USAGE), "args={dup_args:?} stderr={stderr}");
    }

    // 3. Symlink --store -> fail closed without following symlink
    #[cfg(unix)]
    {
        let symlink_store = tmp.path().join("store-symlink");
        std::os::unix::fs::symlink(&store_dir, &symlink_store).expect("create store symlink");
        let out = run_ucm(&[
            "cutoff-check",
            "math.leaf",
            "--store",
            symlink_store.to_str().expect("utf8"),
            "--json",
        ]);
        assert!(!out.status.success(), "symlink --store must fail closed");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_STORE), "stderr={stderr}");
    }

    // 4. Tampered Pareto root blob -> fail closed on BLAKE3 digest mismatch
    let world_root_path = store_dir.join("world_root.hex");
    let orig_world_root_hex = fs::read_to_string(&world_root_path).expect("read world_root.hex");
    let world_digest =
        Blake3Hex32::parse_hex(orig_world_root_hex.trim()).expect("parse world_root.hex");
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("sharded");
    let world_snap = load_world_root(&sharded, &world_digest).expect("load world root");
    let pareto_root = world_snap
        .pareto_egraph_root()
        .expect("pareto_egraph_root present");
    let phex = pareto_root.to_hex();
    let pareto_blob_path = store_dir
        .join("blobs")
        .join(&phex[0..2])
        .join(&phex[2..4])
        .join(format!("{phex}.blob"));
    let orig_blob = fs::read(&pareto_blob_path).expect("read pareto blob");
    let mut tampered_blob = orig_blob.clone();
    assert!(!tampered_blob.is_empty());
    tampered_blob[0] ^= 0xff;
    fs::write(&pareto_blob_path, &tampered_blob).expect("write tampered pareto blob");
    let out = run_ucm(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert!(
        !out.status.success(),
        "tampered Pareto blob MUST fail closed"
    );
    fs::write(&pareto_blob_path, &orig_blob).expect("restore pareto blob");

    // 5. Tampered world_root.hex (corrupt hex + missing digest) -> fail closed
    fs::write(&world_root_path, "not-valid-hex\n").expect("corrupt world_root.hex");
    let out = run_ucm(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert!(
        !out.status.success(),
        "corrupt world_root.hex MUST fail closed"
    );

    let fake_digest = Blake3Hex32::of_bytes(b"nonexistent-world-root").to_hex();
    fs::write(&world_root_path, format!("{fake_digest}\n")).expect("write missing world_root.hex");
    let out = run_ucm(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert!(
        !out.status.success(),
        "dangling world_root.hex MUST fail closed"
    );

    // Restore original world_root.hex and confirm clean pass.
    fs::write(&world_root_path, orig_world_root_hex).expect("restore world_root.hex");
    let ok = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(ok["zero_reproof_ready"].as_bool(), Some(true));
}

#[test]
fn cutoff_check_sibling_alias_spec_id_mismatch_fails_closed() {
    let tmp = TempDirGuard::create("sibling-spec-mismatch");
    let leaf_f = tmp.path().join("leaf.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    let leaf_s = leaf_f.to_str().expect("utf8");

    let spec_a = Blake3Hex32::of_bytes(b"spec:cli_sibling_a").to_hex();
    let spec_b = Blake3Hex32::of_bytes(b"spec:cli_sibling_b").to_hex();

    // Case 1: sibling alias with conflicting spec_id -> E_UCM_CUTOFF_SPEC_MISMATCH
    let store_conflict = tmp.path().join("store-conflict");
    let store_conflict_s = store_conflict.to_str().expect("utf8");
    let _ = run_ucm_json_ok(&["init", "--store", store_conflict_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        leaf_s,
        "--as",
        "math.leaf",
        "--store",
        store_conflict_s,
        "--spec-id",
        &spec_a,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        leaf_s,
        "--as",
        "math.leaf_conflict",
        "--store",
        store_conflict_s,
        "--spec-id",
        &spec_b,
        "--json",
    ]);
    let out_conflict = run_ucm(&[
        "cutoff-check",
        "math.leaf",
        "--store",
        store_conflict_s,
        "--json",
    ]);
    assert!(
        !out_conflict.status.success(),
        "conflicting sibling alias spec_id must fail closed"
    );
    let stderr_conflict = String::from_utf8_lossy(&out_conflict.stderr);
    assert!(
        stderr_conflict.contains("E_UCM_CUTOFF_SPEC_MISMATCH"),
        "expected E_UCM_CUTOFF_SPEC_MISMATCH, got stderr={stderr_conflict}"
    );

    // Case 2: sibling alias missing spec_id -> E_UCM_CUTOFF_SPEC_MISMATCH
    let store_missing = tmp.path().join("store-missing");
    let store_missing_s = store_missing.to_str().expect("utf8");
    let _ = run_ucm_json_ok(&["init", "--store", store_missing_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        leaf_s,
        "--as",
        "math.leaf",
        "--store",
        store_missing_s,
        "--spec-id",
        &spec_a,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        leaf_s,
        "--as",
        "math.leaf_unfrozen",
        "--store",
        store_missing_s,
        "--json",
    ]);
    let out_missing = run_ucm(&[
        "cutoff-check",
        "math.leaf",
        "--store",
        store_missing_s,
        "--json",
    ]);
    assert!(
        !out_missing.status.success(),
        "missing sibling alias spec_id must fail closed"
    );
    let stderr_missing = String::from_utf8_lossy(&out_missing.stderr);
    assert!(
        stderr_missing.contains("E_UCM_CUTOFF_SPEC_MISMATCH"),
        "expected E_UCM_CUTOFF_SPEC_MISMATCH, got stderr={stderr_missing}"
    );
}

#[test]
fn cutoff_check_diamond_transitively_invalidated_direct_caller_fails_closed() {
    let tmp = TempDirGuard::create("diamond-transitive-inv");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("leaf.nssa");
    let raw_f = tmp.path().join("raw.nssa");
    let top_f = tmp.path().join("top.nssa");
    fs::write(&leaf_f, NSSA_LEAF).expect("write leaf");
    fs::write(&raw_f, NSSA_MID).expect("write raw");
    fs::write(&top_f, NSSA_APP).expect("write top");

    let leaf_spec = Blake3Hex32::of_bytes(b"spec:cli_diamond_leaf");
    let leaf_spec_hex = leaf_spec.to_hex();
    let top_spec_hex = Blake3Hex32::of_bytes(b"spec:cli_diamond_top").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--spec-id",
        &leaf_spec_hex,
        "--json",
    ]);
    let leaf_root = add_leaf["dag_root"].as_str().expect("leaf root").to_string();

    // Unfrozen caller `math.raw` calls `math.leaf`
    let add_raw = run_ucm_json_ok(&[
        "add",
        raw_f.to_str().expect("utf8"),
        "--as",
        "math.raw",
        "--store",
        store_s,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let raw_root = add_raw["dag_root"].as_str().expect("raw root").to_string();

    // Frozen caller `math.top` calls BOTH `math.leaf` and unfrozen `math.raw` ->
    // `math.top` MUST be classified as `transitively_invalidated`!
    let _ = run_ucm_json_ok(&[
        "add",
        top_f.to_str().expect("utf8"),
        "--as",
        "math.top",
        "--store",
        store_s,
        "--spec-id",
        &top_spec_hex,
        "--callee-root",
        &leaf_root,
        "--callee-root",
        &raw_root,
        "--json",
    ]);
    let _ = seed_proof_admitted_pareto_in_store(&store_dir, &leaf_spec, 96, 370);

    let report = run_ucm_json_ok(&["cutoff-check", "math.leaf", "--store", store_s, "--json"]);
    assert_eq!(report["zero_reproof_ready"].as_bool(), Some(false));
    assert_eq!(report["abstract_eligible_direct_callers"].as_u64(), Some(0));
    assert_eq!(report["concrete_reproof_direct_callers"].as_u64(), Some(2));
    assert_eq!(report["downstream_reproofs_saveable"].as_u64(), Some(0));
    let callers = report["direct_callers"].as_array().expect("direct_callers");
    let top_entry = callers
        .iter()
        .find(|c| c["caller_path"].as_str() == Some("math.top"))
        .expect("math.top caller entry");
    assert_eq!(
        top_entry["eligibility"].as_str(),
        Some("transitively_invalidated")
    );
    assert_eq!(top_entry["abstract_eligible"].as_bool(), Some(false));
    assert!(
        report["diagnostic"]
            .as_str()
            .is_some_and(|d| d.contains("transitively invalidated")),
        "expected transitively invalidated diagnostic, got {:?}",
        report["diagnostic"]
    );
}
