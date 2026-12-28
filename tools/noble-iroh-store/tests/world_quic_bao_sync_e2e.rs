#![forbid(unsafe_code)]
//! Live End-to-End Iroh QUIC + 4 KiB Bao Subtree Sync tests against `noble_store_core::merkle_world`,
//! `ShardedDiskBlobStore`, and `AtomicWorldRootRef`.
//!
//! Proves:
//! 1. O(log N + delta) Merkle subtree reconciliation over real loopback Iroh QUIC with 4 KiB Bao
//!    streaming skips unchanged HAMT subtrees across 100 shared Pareto entries and syncs 3 new
//!    entries in far fewer than 40 wire fetches.
//! 2. Any 1-byte wire tamper (in Bao chunk data OR forged re-encoded Bao stream) fails closed
//!    BEFORE returning bytes or advancing Peer B's `AtomicWorldRootRef`.

use std::collections::BTreeMap;
use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use iroh::endpoint::presets;
use iroh::Endpoint;
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, E_BAO_ROOT_MISMATCH};
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    sync_world_over_quic_bao, sync_world_over_quic_bao_admitting, IrohPeerNode, IrohRemoteClient,
    IrohWorldSyncClient, IrohWorldSyncServer, WorldMerkleRequest, WorldMerkleResponse,
    NOBLE_WORLD_MERKLE_ALPN,
};
use noble_iroh_store::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use noble_iroh_store::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::merkle_world::{
    commit_world_root, encode_nmd1_node, hamt_insert, insert_pareto_candidate, load_world_root,
    pareto_frontier_key, resolve_pareto_optimal, AdmittedParetoCandidate, ParetoCandidateMetrics,
    WorldNodeKind, WorldRootCommitInput, E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
    E_MERKLE_WORLD_BLOB_NOT_FOUND, E_MERKLE_WORLD_INVALID_GENERATION, E_MERKLE_WORLD_INVALID_NPKG,
    E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
};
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

const WORLD_SYNC_LEAN_BASE_SRC: &str = r#"
def paretoSem (xs : List UInt8) : Prop := xs = xs
theorem paretoSem_ok (xs : List UInt8) : paretoSem xs := rfl
def paretoAnchor : List UInt8 := [0x00, 0x01]
theorem paretoAnchor_ok : paretoSem paretoAnchor := paretoSem_ok paretoAnchor
"#;

struct WorldSyncAdmitFixture {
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
    pareto_sem_ie: u32,
    pareto_sem_ok_ie: u32,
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
    if let Ok(entries) = fs::read_dir(std::path::Path::new("/nix").join("store")) {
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
    panic!(
        "Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR, PATH, or /nix/store"
    );
}

fn world_sync_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("paretoSem".to_string()),
        OptionBNoStdExprAst::Const("NobleCode".to_string()),
    )
}

fn encode_world_sync_nld1(fix: &WorldSyncAdmitFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"NobleCode\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NoblePareto\"}}}}\n"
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
        fix.pareto_sem_ie
    ));
    let thm_val_ie = next_ie;
    full.push_str(&format!(
        "{{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.pareto_sem_ok_ie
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
    .expect("encode code-bound NLD1 delta")
}

fn world_sync_fixture() -> &'static WorldSyncAdmitFixture {
    static FIX: OnceLock<WorldSyncAdmitFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-world-sync-lean-base-{pid}"));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("create lean tmp dir");
        let lean_path = tmp_dir.join("ParetoBase.lean");
        let olean_path = tmp_dir.join("ParetoBase.olean");
        fs::write(&lean_path, WORLD_SYNC_LEAN_BASE_SRC).expect("write ParetoBase.lean");
        let path_env = format!(
            "{}:{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let compile = std::process::Command::new(bin_dir.join("lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("run lean 4.35");
        assert!(
            compile.status.success(),
            "lean 4.35 failed:\n{}\n{}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );
        let export = std::process::Command::new(bin_dir.join("leanexport"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("ParetoBase")
            .arg("--")
            .arg("paretoAnchor_ok")
            .arg("paretoSem_ok")
            .output()
            .expect("run leanexport 4.35");
        let _ = fs::remove_dir_all(&tmp_dir);
        assert!(
            export.status.success(),
            "leanexport 4.35 failed:\n{}",
            String::from_utf8_lossy(&export.stderr)
        );
        let mut base_ndjson = String::from_utf8(export.stdout).expect("utf8 leanexport");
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
            let v: serde_json::Value = serde_json::from_str(line).expect("parse ndjson line");
            if let Some(id) = v.get("in").and_then(serde_json::Value::as_u64) {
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
            } else if let Some(id) = v.get("ie").and_then(serde_json::Value::as_u64) {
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
                if names.get(&nm_id).map(String::as_str) == Some("paretoAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("thm name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("paretoAnchor_ok") {
                    anchor_thm_val = Some(thm["value"].as_u64().expect("tval") as u32);
                }
            }
        }
        let (list_u8_ty_ie, anchor_val_ie) = anchor_def.expect("paretoAnchor def in base");
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        let (ofnat_lit0_ie, inst_lit0_ie) = apps[&elem0_ie];
        let (ofnat_u8_ie, _) = apps[&ofnat_lit0_ie];
        let (uint8_inst_ofnat_ie, _) = apps[&inst_lit0_ie];
        let (pareto_sem_ok_ie, _) = apps[&anchor_thm_val.expect("paretoAnchor_ok")];
        let pareto_sem_ie = *consts
            .iter()
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("paretoSem"))
            .expect("paretoSem const ie")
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
        .expect("checkpoint base env");
        let mut fix = WorldSyncAdmitFixture {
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
            pareto_sem_ie,
            pareto_sem_ok_ie,
        };
        let spec_nld1 = encode_world_sync_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &world_sync_stmt(),
            "NobleCode",
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("derive meaning pin");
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

fn mock_elf64_for_code(e_machine: u16, code: &[u8]) -> Vec<u8> {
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

static WORLD_SYNC_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

fn make_temp_store_dir(label: &str) -> PathBuf {
    let seq = WORLD_SYNC_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-world-quic-bao-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp store dir");
    dir
}

fn spec_digest_for(idx: u64) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(format!("noble-world-quic-spec-{idx:04}").as_bytes())
}

fn npkg_bytes_for(idx: u64) -> Vec<u8> {
    let fix = world_sync_fixture();
    let (isa_profile, e_machine) = host_isa_profile();
    let spec_id = spec_digest_for(idx);
    let code = (idx as u32).to_le_bytes();
    let nld1 = encode_world_sync_nld1(fix, &code);
    let elf_payload = mock_elf64_for_code(e_machine, &code);
    let sym = NpkgV3BuildSymbol {
        name: "world_sync_kernel",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: "NoblePareto.code_ok",
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *blake3::hash(format!("world-sync-contract-{idx:04}").as_bytes()).as_bytes(),
        abi_id: *blake3::hash(format!("world-sync-abi-{idx:04}").as_bytes()).as_bytes(),
        metadata_bytes: format!("world-sync-{idx:04}").as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build real .npkg v3 container")
}

fn try_admit_world_sync_npkg<'a>(
    npkg: &'a [u8],
) -> Result<noble_verify_core::npkg_v3_core::NpkgV3Admitted<'a>, StoreError> {
    let fix = world_sync_fixture();
    let view = verify_npkg_v3_structural_bytes(npkg)
        .map_err(|e| StoreError::Storage(format!("structural parse: {e}")))?;
    let isa_profile = view
        .proof_entries()
        .first()
        .ok_or_else(|| StoreError::Storage("zero proof entries".to_string()))?
        .isa_profile();
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (
        isa_profile.as_str().to_string(),
        "world_sync_kernel".to_string(),
    );
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), world_sync_stmt());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: "NobleCode".to_string(),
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
    verify_npkg_v3_and_admit(npkg, &auth, &policy)
        .map_err(|e| StoreError::Storage(format!("verify_npkg_v3_and_admit failed: {e}")))
}

fn make_pareto_candidate(idx: u64) -> (Vec<u8>, AdmittedParetoCandidate) {
    let npkg = npkg_bytes_for(idx);
    let admitted = try_admit_world_sync_npkg(&npkg).expect("admit npkg v3");
    let cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &npkg,
        ParetoCandidateMetrics {
            step_bound: 1000 + idx,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect("valid AdmittedParetoCandidate");
    (npkg, cand)
}

fn store_and_make_pareto_candidate<S: SlotStoragePort>(
    storage: &mut S,
    idx: u64,
) -> AdmittedParetoCandidate {
    let (npkg, cand) = make_pareto_candidate(idx);
    let view = verify_npkg_v3_structural_bytes(&npkg).expect("parse npkg v3");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg);
    storage
        .put_blob_verified(&npkg_digest, &npkg)
        .expect("store npkg v3");
    let proof_digest = Blake3Hex32::from_bytes(*view.proof_table_blake3());
    storage
        .put_blob_verified(&proof_digest, view.proof_table_slice())
        .expect("store embedded proof_table");
    cand
}

#[derive(Clone, Copy)]
enum TamperMode {
    FlipBaoChunkByte,
    ForgeReencodedBaoPayload,
}

async fn spawn_hostile_world_server(
    store: Arc<ShardedDiskBlobStore>,
    world_root: Blake3Hex32,
    mode: TamperMode,
) -> (iroh::EndpointAddr, Endpoint, tokio::task::JoinHandle<()>) {
    let endpoint = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind loopback addr")
        .alpns(vec![NOBLE_WORLD_MERKLE_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind hostile loopback endpoint");
    let addr = endpoint.addr();
    let ep_task = endpoint.clone();

    let handle = tokio::spawn(async move {
        while let Some(incoming) = ep_task.accept().await {
            let Ok(conn) = incoming.await else {
                continue;
            };
            let store_conn = Arc::clone(&store);
            let root_conn = world_root.clone();
            tokio::spawn(async move {
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let mut len_buf = [0u8; 4];
                    if recv.read_exact(&mut len_buf).await.is_err() {
                        break;
                    }
                    let req_len = u32::from_be_bytes(len_buf) as usize;
                    let mut req_buf = vec![0u8; req_len];
                    if recv.read_exact(&mut req_buf).await.is_err() {
                        break;
                    }
                    let Ok(req) = serde_json::from_slice::<WorldMerkleRequest>(&req_buf) else {
                        break;
                    };
                    let resp = match req {
                        WorldMerkleRequest::GetWorldRoot => WorldMerkleResponse::WorldRoot {
                            root_hex: Some(root_conn.to_hex()),
                        },
                        WorldMerkleRequest::GetBlobBao { hash_hex } => {
                            let digest = Blake3Hex32::parse_hex(&hash_hex).expect("valid hex");
                            match SlotStoragePort::get_blob(store_conn.as_ref(), &digest)
                                .expect("read peer A blob")
                            {
                                Some(mut bytes) => {
                                    let bao_stream = match mode {
                                        TamperMode::FlipBaoChunkByte => {
                                            let mut s = encode_bao_stream(&bytes)
                                                .expect("encode valid bao stream");
                                            s.packets[0].data[0] ^= 0x01;
                                            s
                                        }
                                        TamperMode::ForgeReencodedBaoPayload => {
                                            bytes[0] ^= 0x01;
                                            encode_bao_stream(&bytes)
                                                .expect("encode tampered payload")
                                        }
                                    };
                                    let bao_json = serde_json::to_string(&bao_stream)
                                        .expect("serialize tampered bao stream");
                                    WorldMerkleResponse::BlobBao { bao_json }
                                }
                                None => WorldMerkleResponse::NotFound,
                            }
                        }
                    };
                    let resp_bytes = serde_json::to_vec(&resp).expect("serialize hostile resp");
                    let len_u32 = u32::try_from(resp_bytes.len()).expect("len u32");
                    if send.write_all(&[0x00u8]).await.is_err()
                        || send.write_all(&len_u32.to_be_bytes()).await.is_err()
                        || send.write_all(&resp_bytes).await.is_err()
                    {
                        break;
                    }
                    let _ = send.finish();
                }
            });
        }
    });

    (addr, endpoint, handle)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_merkle_subtree_sync_skips_unchanged_subtrees() {
    let dir_a = make_temp_store_dir("peer-a");
    let dir_b = make_temp_store_dir("peer-b");

    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open peer A blobs");
    let ref_a = AtomicWorldRootRef::open(dir_a.clone()).expect("open peer A root ref");

    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open peer B blobs");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open peer B root ref");

    // Populate Peer A and Peer B with 100 identical shared Pareto frontier entries.
    let mut pareto_a: Option<Blake3Hex32> = None;
    let mut pareto_b: Option<Blake3Hex32> = None;
    for idx in 0u64..100u64 {
        let cand_a = store_and_make_pareto_candidate(&mut store_a, idx);
        let rec_a = insert_pareto_candidate(&mut store_a, pareto_a.as_ref(), cand_a)
            .expect("insert shared candidate into Peer A");
        pareto_a = Some(rec_a.new_pareto_root().clone());

        let cand_b = store_and_make_pareto_candidate(&mut store_b, idx);
        let rec_b = insert_pareto_candidate(&mut store_b, pareto_b.as_ref(), cand_b)
            .expect("insert shared candidate into Peer B");
        pareto_b = Some(rec_b.new_pareto_root().clone());
    }
    assert_eq!(
        pareto_a, pareto_b,
        "shared 100-entry HAMT root must be identical"
    );

    let shared_snap_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, pareto_a.clone(), None, None),
    )
    .expect("commit shared genesis on Peer A");
    ref_a
        .swap_atomic(&shared_snap_a)
        .expect("swap Peer A shared root");

    let shared_snap_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, pareto_b.clone(), None, None),
    )
    .expect("commit shared genesis on Peer B");
    ref_b
        .swap_atomic(&shared_snap_b)
        .expect("swap Peer B shared root");
    assert_eq!(
        shared_snap_a.world_root_blake3(),
        shared_snap_b.world_root_blake3()
    );

    // Add 3 new entries ONLY on Peer A and commit a new monotonic WorldRootSnapshot.
    for idx in 100u64..103u64 {
        let cand_a = store_and_make_pareto_candidate(&mut store_a, idx);
        let rec_a = insert_pareto_candidate(&mut store_a, pareto_a.as_ref(), cand_a)
            .expect("insert new candidate into Peer A");
        pareto_a = Some(rec_a.new_pareto_root().clone());
    }
    let next_snap_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&shared_snap_a, None, pareto_a.clone(), None, None)
            .expect("next_from input"),
    )
    .expect("commit delta snapshot on Peer A");
    let peer_a_root = next_snap_a.world_root_blake3().clone();
    ref_a
        .swap_atomic(&next_snap_a)
        .expect("swap Peer A delta root");
    assert_ne!(&peer_a_root, shared_snap_b.world_root_blake3());

    // Start real loopback IrohWorldSyncServer on Peer A and reconcile Peer B over QUIC + Bao.
    let server = IrohWorldSyncServer::bind_loopback(Arc::new(store_a), ref_a)
        .await
        .expect("bind Peer A world sync server");
    let peer_a_addr = server.endpoint_addr();
    let accept_handle = server.spawn_accept_loop();

    // Zero-verifier sync MUST refuse remote ProofAdmitted delta fail-closed (P0-1)!
    let err_no_policy = sync_world_over_quic_bao(&mut store_b, &ref_b, peer_a_addr.clone())
        .expect_err("sync_world_over_quic_bao must refuse remote ProofAdmitted without policy");
    assert!(
        err_no_policy.contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE),
        "expected {E_MERKLE_WORLD_UNADMITTED_CANDIDATE}, got: {err_no_policy}"
    );
    assert_eq!(
        ref_b.read_current().expect("read Peer B root"),
        Some(shared_snap_b.world_root_blake3().clone()),
        "Peer B root must stay untouched when zero-verifier sync rejects ProofAdmitted"
    );

    // Consumer-owned admitting sync re-verifies delta via live Lean 4.35 verify_npkg_v3_and_admit.
    let report = sync_world_over_quic_bao_admitting(
        &mut store_b,
        &ref_b,
        peer_a_addr,
        try_admit_world_sync_npkg,
    )
    .expect("live QUIC+Bao Merkle subtree admitting sync must succeed");

    eprintln!(
        "QUIC+Bao sync report (100 shared + 3 delta): wire_fetches={}, blobs_transferred={}, subtrees_skipped={}, nodes_visited={}",
        report.wire_fetches,
        report.blobs_transferred,
        report.subtrees_skipped,
        report.nodes_visited
    );

    assert_eq!(
        report.old_world_root.as_ref(),
        Some(shared_snap_b.world_root_blake3())
    );
    assert_eq!(report.new_world_root, peer_a_root);
    assert!(
        report.subtrees_skipped > 0,
        "expected unchanged HAMT subtrees to be skipped"
    );
    assert!(
        report.wire_fetches > 0 && report.wire_fetches < 40,
        "expected O(log N + delta) wire fetches < 40, got {}",
        report.wire_fetches
    );
    assert!(report.bao_verified);
    assert_eq!(
        ref_b.read_current().expect("read Peer B root"),
        Some(peer_a_root.clone())
    );

    // Verify all 3 new entries AND sampled shared entries resolve on Peer B.
    let (host_isa, _) = host_isa_profile();
    let synced_snap_b = load_world_root(&store_b, &peer_a_root).expect("load synced Peer B root");
    for idx in [0u64, 50, 99, 100, 101, 102] {
        let resolved = resolve_pareto_optimal(
            &store_b,
            synced_snap_b.pareto_egraph_root(),
            &spec_digest_for(idx),
            host_isa.as_str(),
            u64::MAX,
            0,
        )
        .expect("resolve Pareto candidate on Peer B")
        .expect("expected Pareto candidate to be present on Peer B");
        let (_, expected) = make_pareto_candidate(idx);
        assert_eq!(resolved.step_bound(), expected.step_bound());
        assert_eq!(resolved.npkg_blob_blake3(), expected.npkg_blob_blake3());
        assert!(
            SlotStoragePort::get_blob(&store_b, resolved.npkg_blob_blake3())
                .expect("read synced npkg v3")
                .is_some(),
            "transitive .npkg v3 blob for idx {idx} must be present on Peer B"
        );
        assert!(
            SlotStoragePort::get_blob(&store_b, resolved.proof_blob_blake3())
                .expect("read synced proof")
                .is_some(),
            "transitive proof blob for idx {idx} must be present on Peer B"
        );
    }

    accept_handle.abort();
    server.close().await;
    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_rejects_one_byte_wire_tamper_fail_closed() {
    let dir_a = make_temp_store_dir("tamper-a");
    let dir_b = make_temp_store_dir("tamper-b");

    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open Peer A blobs");
    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open Peer B blobs");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open Peer B root ref");

    let cand0_a = store_and_make_pareto_candidate(&mut store_a, 0);
    let rec0_a = insert_pareto_candidate(&mut store_a, None, cand0_a)
        .expect("insert genesis candidate Peer A");
    let cand0_b = store_and_make_pareto_candidate(&mut store_b, 0);
    let rec0_b = insert_pareto_candidate(&mut store_b, None, cand0_b)
        .expect("insert genesis candidate Peer B");

    let snap0_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(rec0_a.new_pareto_root().clone()), None, None),
    )
    .expect("commit genesis Peer A");
    let snap0_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, Some(rec0_b.new_pareto_root().clone()), None, None),
    )
    .expect("commit genesis Peer B");
    let initial_b_root = snap0_b.world_root_blake3().clone();
    ref_b
        .swap_atomic(&snap0_b)
        .expect("set Peer B initial root");

    let cand1_a = store_and_make_pareto_candidate(&mut store_a, 1);
    let rec1_a = insert_pareto_candidate(&mut store_a, Some(rec0_a.new_pareto_root()), cand1_a)
        .expect("insert new candidate on Peer A");
    let snap1_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &snap0_a,
            None,
            Some(rec1_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("next_from Peer A"),
    )
    .expect("commit Peer A delta");
    let peer_a_root = snap1_a.world_root_blake3().clone();
    let store_a_arc = Arc::new(store_a);

    // Attack 1: Hostile peer flips 1 byte in a Bao chunk packet payload -> E_BAO_ROOT_MISMATCH.
    let (hostile_addr_1, ep_1, h_1) = spawn_hostile_world_server(
        Arc::clone(&store_a_arc),
        peer_a_root.clone(),
        TamperMode::FlipBaoChunkByte,
    )
    .await;
    let err_1 = sync_world_over_quic_bao_admitting(
        &mut store_b,
        &ref_b,
        hostile_addr_1,
        try_admit_world_sync_npkg,
    )
    .expect_err("1-byte Bao chunk tamper MUST fail closed");
    assert!(
        err_1.contains(E_BAO_ROOT_MISMATCH),
        "expected {E_BAO_ROOT_MISMATCH}, got: {err_1}"
    );
    assert_eq!(
        ref_b
            .read_current()
            .expect("read Peer B root after attack 1"),
        Some(initial_b_root.clone()),
        "Peer B AtomicWorldRootRef must remain untouched after Bao tamper"
    );
    assert!(
        SlotStoragePort::get_blob(&store_b, &peer_a_root)
            .expect("query Peer B blobs")
            .is_none(),
        "tampered world root blob must never be persisted to Peer B"
    );
    h_1.abort();
    ep_1.close().await;

    // Attack 2: Hostile peer flips 1 byte AND re-encodes a self-consistent Bao root -> BLAKE3 mismatch.
    let (hostile_addr_2, ep_2, h_2) = spawn_hostile_world_server(
        Arc::clone(&store_a_arc),
        peer_a_root.clone(),
        TamperMode::ForgeReencodedBaoPayload,
    )
    .await;
    let err_2 = sync_world_over_quic_bao_admitting(
        &mut store_b,
        &ref_b,
        hostile_addr_2,
        try_admit_world_sync_npkg,
    )
    .expect_err("re-encoded forged Bao payload MUST fail closed on BLAKE3 digest mismatch");
    assert!(
        err_2.contains("digest mismatch"),
        "expected BLAKE3 digest mismatch error, got: {err_2}"
    );
    assert_eq!(
        ref_b
            .read_current()
            .expect("read Peer B root after attack 2"),
        Some(initial_b_root),
        "Peer B AtomicWorldRootRef must remain untouched after forged Bao payload"
    );
    assert!(
        SlotStoragePort::get_blob(&store_b, &peer_a_root)
            .expect("query Peer B blobs")
            .is_none(),
        "forged world root blob must never be persisted to Peer B"
    );
    h_2.abort();
    ep_2.close().await;

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn p1_1_bind_loopback_binds_strictly_loopback_ips_only() {
    let dir = make_temp_store_dir("loopback-only");
    let store = Arc::new(ShardedDiskBlobStore::open(dir.join("blobs")).expect("open blobs"));
    let root_ref = AtomicWorldRootRef::open(dir.clone()).expect("open ref");

    let peer_node = IrohPeerNode::bind_loopback().await.expect("peer bind");
    let peer_ips: Vec<SocketAddr> = peer_node.endpoint_addr().ip_addrs().copied().collect();
    assert!(!peer_ips.is_empty());
    assert!(
        peer_ips.iter().all(|sa| sa.ip().is_loopback()),
        "IrohPeerNode bound non-loopback IP: {peer_ips:?}"
    );

    let world_server = IrohWorldSyncServer::bind_loopback(store, root_ref)
        .await
        .expect("world server bind");
    let srv_ips: Vec<SocketAddr> = world_server.endpoint_addr().ip_addrs().copied().collect();
    assert!(!srv_ips.is_empty());
    assert!(
        srv_ips.iter().all(|sa| sa.ip().is_loopback()),
        "IrohWorldSyncServer bound non-loopback IP: {srv_ips:?}"
    );

    let remote_client = IrohRemoteClient::bind_loopback(vec![peer_node.endpoint_addr()])
        .await
        .expect("remote client bind");
    let world_client = IrohWorldSyncClient::bind_loopback(world_server.endpoint_addr())
        .await
        .expect("world client bind");

    world_client.close().await;
    remote_client.close().await;
    world_server.close().await;
    peer_node.close().await;
    let _ = fs::remove_dir_all(&dir);
}

async fn spawn_raw_world_root_server(
    store: Arc<ShardedDiskBlobStore>,
    advertised_root: Blake3Hex32,
) -> (iroh::EndpointAddr, Endpoint, tokio::task::JoinHandle<()>) {
    let endpoint = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind loopback addr")
        .alpns(vec![NOBLE_WORLD_MERKLE_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind raw world server");
    let addr = endpoint.addr();
    let ep_task = endpoint.clone();

    let handle = tokio::spawn(async move {
        while let Some(incoming) = ep_task.accept().await {
            let Ok(conn) = incoming.await else {
                continue;
            };
            let store_conn = Arc::clone(&store);
            let root_conn = advertised_root.clone();
            tokio::spawn(async move {
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let mut len_buf = [0u8; 4];
                    if recv.read_exact(&mut len_buf).await.is_err() {
                        break;
                    }
                    let req_len = u32::from_be_bytes(len_buf) as usize;
                    let mut req_buf = vec![0u8; req_len];
                    if recv.read_exact(&mut req_buf).await.is_err() {
                        break;
                    }
                    let Ok(req) = serde_json::from_slice::<WorldMerkleRequest>(&req_buf) else {
                        break;
                    };
                    let resp = match req {
                        WorldMerkleRequest::GetWorldRoot => WorldMerkleResponse::WorldRoot {
                            root_hex: Some(root_conn.to_hex()),
                        },
                        WorldMerkleRequest::GetBlobBao { hash_hex } => {
                            let digest = Blake3Hex32::parse_hex(&hash_hex).expect("valid hex");
                            match SlotStoragePort::get_blob(store_conn.as_ref(), &digest)
                                .expect("read blob")
                            {
                                Some(bytes) => {
                                    let bao = encode_bao_stream(&bytes).expect("encode bao");
                                    let bao_json = serde_json::to_string(&bao).expect("json");
                                    WorldMerkleResponse::BlobBao { bao_json }
                                }
                                None => WorldMerkleResponse::NotFound,
                            }
                        }
                    };
                    let resp_bytes = serde_json::to_vec(&resp).expect("ser");
                    let len_u32 = u32::try_from(resp_bytes.len()).expect("len u32");
                    if send.write_all(&[0x00u8]).await.is_err()
                        || send.write_all(&len_u32.to_be_bytes()).await.is_err()
                        || send.write_all(&resp_bytes).await.is_err()
                    {
                        break;
                    }
                    let _ = send.finish();
                }
            });
        }
    });

    (addr, endpoint, handle)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_rejects_u64_max_downgrade_diverged_and_missing_npkg() {
    let dir_a = make_temp_store_dir("byz-a");
    let dir_b = make_temp_store_dir("byz-b");
    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open A");
    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open B");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open ref B");

    // Set Peer B to legitimate Gen-2 (parent Gen-1).
    let c0_b = store_and_make_pareto_candidate(&mut store_b, 0);
    let r0_b = insert_pareto_candidate(&mut store_b, None, c0_b).expect("r0_b");
    let g1_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, Some(r0_b.new_pareto_root().clone()), None, None),
    )
    .expect("g1_b");
    let c1_b = store_and_make_pareto_candidate(&mut store_b, 1);
    let r1_b =
        insert_pareto_candidate(&mut store_b, Some(r0_b.new_pareto_root()), c1_b).expect("r1_b");
    let g2_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::next_from(
            &g1_b,
            None,
            Some(r1_b.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("next g2_b"),
    )
    .expect("g2_b");
    ref_b.swap_atomic(&g2_b).expect("set B gen2");

    // Populate Peer A with:
    // (1) u64::MAX lockout root
    let mut max_payload = Vec::new();
    max_payload.extend_from_slice(&u64::MAX.to_le_bytes());
    max_payload.extend_from_slice(&[0u8; 5]);
    let max_wire = encode_nmd1_node(WorldNodeKind::WorldRoot, &max_payload).expect("encode max");
    let max_root = Blake3Hex32::of_bytes(&max_wire);
    store_a
        .put_blob_verified(&max_root, &max_wire)
        .expect("put max");

    // (2) Gen-1 downgrade root (identical to g1_b)
    let c0_a = store_and_make_pareto_candidate(&mut store_a, 0);
    let r0_a = insert_pareto_candidate(&mut store_a, None, c0_a).expect("r0_a");
    let g1_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(r0_a.new_pareto_root().clone()), None, None),
    )
    .expect("g1_a");

    // (3) Divergent Gen-3 branch
    let alt_c = store_and_make_pareto_candidate(&mut store_a, 999);
    let alt_r = insert_pareto_candidate(&mut store_a, None, alt_c).expect("alt_r");
    let alt_g1 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(alt_r.new_pareto_root().clone()), None, None),
    )
    .expect("alt_g1");
    let alt_g2 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&alt_g1, None, None, None, None).expect("alt_g2"),
    )
    .expect("alt_g2");
    let alt_g3 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&alt_g2, None, None, None, None).expect("alt_g3"),
    )
    .expect("alt_g3");

    // (4) Valid Gen-3 descending from g2_b, then delete its new .npkg blob on Peer A!
    let c1_a = store_and_make_pareto_candidate(&mut store_a, 1);
    let r1_a =
        insert_pareto_candidate(&mut store_a, Some(r0_a.new_pareto_root()), c1_a).expect("r1_a");
    let g2_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &g1_a,
            None,
            Some(r1_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("g2_a"),
    )
    .expect("g2_a");
    assert_eq!(g2_a.world_root_blake3(), g2_b.world_root_blake3());
    let c2_a = store_and_make_pareto_candidate(&mut store_a, 2);
    let missing_npkg = c2_a.npkg_blob_blake3().clone();
    let r2_a =
        insert_pareto_candidate(&mut store_a, Some(r1_a.new_pareto_root()), c2_a).expect("r2_a");
    let g3_missing_npkg = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &g2_a,
            None,
            Some(r2_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("g3_missing"),
    )
    .expect("g3_missing");
    let missing_npkg_path = store_a.sharded_blob_path(
        &noble_iroh_store::core::BundleHash::from_digest(missing_npkg),
    );
    fs::remove_file(&missing_npkg_path).expect("delete npkg on hostile peer");

    let store_a_arc = Arc::new(store_a);
    let cases = [
        (max_root, E_MERKLE_WORLD_INVALID_GENERATION),
        (
            g1_a.world_root_blake3().clone(),
            E_MERKLE_WORLD_MVCC_DOWNGRADE,
        ),
        (
            alt_g3.world_root_blake3().clone(),
            E_MERKLE_WORLD_MVCC_DIVERGED,
        ),
        (
            g3_missing_npkg.world_root_blake3().clone(),
            E_MERKLE_WORLD_BLOB_NOT_FOUND,
        ),
    ];

    for (adv_root, expected_code) in cases {
        let (addr, ep, h) = spawn_raw_world_root_server(Arc::clone(&store_a_arc), adv_root).await;
        let err = sync_world_over_quic_bao_admitting(
            &mut store_b,
            &ref_b,
            addr,
            try_admit_world_sync_npkg,
        )
        .expect_err("byzantine sync must fail closed");
        assert!(
            err.contains(expected_code),
            "expected error `{expected_code}`, got: {err}"
        );
        assert_eq!(
            ref_b.read_current().expect("read ref_b"),
            Some(g2_b.world_root_blake3().clone()),
            "Peer B root must stay untouched after {expected_code}"
        );
        h.abort();
        ep.close().await;
    }

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_rejects_byzantine_forged_proof_admitted_and_cross_spec_fail_closed() {
    let dir_a = make_temp_store_dir("forged-tier-a");
    let dir_b = make_temp_store_dir("forged-tier-b");
    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open A");
    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open B");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open ref B");

    // Establish shared Gen-1 on Peer A and Peer B.
    let c0_a = store_and_make_pareto_candidate(&mut store_a, 0);
    let r0_a = insert_pareto_candidate(&mut store_a, None, c0_a).expect("r0_a");
    let g1_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(r0_a.new_pareto_root().clone()), None, None),
    )
    .expect("g1_a");

    let c0_b = store_and_make_pareto_candidate(&mut store_b, 0);
    let r0_b = insert_pareto_candidate(&mut store_b, None, c0_b).expect("r0_b");
    let g1_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, Some(r0_b.new_pareto_root().clone()), None, None),
    )
    .expect("g1_b");
    assert_eq!(g1_a.world_root_blake3(), g1_b.world_root_blake3());
    ref_b.swap_atomic(&g1_b).expect("set B gen1");

    let fix = world_sync_fixture();
    let (host_isa, e_machine) = host_isa_profile();
    let isa_str = host_isa.as_str();

    // Attack 1: Byzantine Peer A forges tier_byte = 1 on an .npkg whose NLD1 proof proves a
    // DIFFERENT code sequence (passes Verus structural parse, fails Lean code-binding).
    let attack1_spec = spec_digest_for(777);
    let exec_code = [0x90u8, 0x90, 0x90, 0xC3];
    let wrong_code = [0xCCu8, 0xCC, 0xCC, 0xCC];
    let wrong_nld1 = encode_world_sync_nld1(fix, &wrong_code);
    let elf_payload = mock_elf64_for_code(e_machine, &exec_code);
    let sym = NpkgV3BuildSymbol {
        name: "world_sync_kernel",
        exec_offset: 0,
        size_bytes: exec_code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: host_isa,
        spec_id: *attack1_spec.as_bytes(),
        target_root: "NoblePareto.code_ok",
        nld1_bytes: &wrong_nld1,
    };
    let forged_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *attack1_spec.as_bytes(),
        contract_id: *blake3::hash(b"forged-quic-contract").as_bytes(),
        abi_id: *blake3::hash(b"forged-quic-abi").as_bytes(),
        metadata_bytes: b"forged-quic",
        exec_text_bytes: &exec_code,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build forged npkg");
    let forged_view = verify_npkg_v3_structural_bytes(&forged_npkg).expect("parse forged npkg");
    let forged_npkg_digest = Blake3Hex32::of_bytes(&forged_npkg);
    store_a
        .put_blob_verified(&forged_npkg_digest, &forged_npkg)
        .expect("store forged npkg");
    let forged_proof_digest = Blake3Hex32::from_bytes(*forged_view.proof_table_blake3());
    store_a
        .put_blob_verified(&forged_proof_digest, forged_view.proof_table_slice())
        .expect("store forged proof");

    let build_forged_gen2 = |store: &mut ShardedDiskBlobStore,
                             frontier_spec: &Blake3Hex32,
                             npkg_d: &Blake3Hex32,
                             proof_d: &Blake3Hex32,
                             tier: u8| {
        let mut p = Vec::new();
        p.extend_from_slice(frontier_spec.as_bytes());
        p.extend_from_slice(&(isa_str.len() as u32).to_le_bytes());
        p.extend_from_slice(isa_str.as_bytes());
        p.extend_from_slice(&1u32.to_le_bytes());
        p.extend_from_slice(npkg_d.as_bytes());
        p.extend_from_slice(proof_d.as_bytes());
        p.extend_from_slice(&10u64.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&4u64.to_le_bytes());
        p.push(2u8);
        p.extend_from_slice(&0u64.to_le_bytes());
        p.push(tier);
        let f_wire = encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &p).expect("encode frontier");
        let f_digest = Blake3Hex32::of_bytes(&f_wire);
        store
            .put_blob_verified(&f_digest, &f_wire)
            .expect("store frontier");
        let key = pareto_frontier_key(frontier_spec, isa_str);
        let p_root =
            hamt_insert(store, Some(r0_a.new_pareto_root()), &key, &f_digest).expect("hamt insert");
        commit_world_root(
            store,
            WorldRootCommitInput::next_from(&g1_a, None, Some(p_root), None, None)
                .expect("next_from"),
        )
        .expect("commit forged gen2")
    };

    let forged_tier_gen2 = build_forged_gen2(
        &mut store_a,
        &attack1_spec,
        &forged_npkg_digest,
        &forged_proof_digest,
        1,
    );

    // Attack 2: Cross-spec smuggling on wire (frontier claims spec 888, npkg is valid for spec 999).
    let valid_999 = npkg_bytes_for(999);
    let view_999 = verify_npkg_v3_structural_bytes(&valid_999).expect("parse 999");
    let npkg_999_digest = Blake3Hex32::of_bytes(&valid_999);
    let proof_999_digest = Blake3Hex32::from_bytes(*view_999.proof_table_blake3());
    store_a
        .put_blob_verified(&npkg_999_digest, &valid_999)
        .expect("store 999 npkg");
    store_a
        .put_blob_verified(&proof_999_digest, view_999.proof_table_slice())
        .expect("store 999 proof");
    let cross_spec_gen2 = build_forged_gen2(
        &mut store_a,
        &spec_digest_for(888),
        &npkg_999_digest,
        &proof_999_digest,
        1,
    );

    // Attack 2b: Cross-spec smuggling with tier_byte = 0 (standalone genesis) so even
    // zero-verifier sync reaches the cross-spec binding check directly!
    let cross_spec_unadm_gen1 = {
        let mut p = Vec::new();
        p.extend_from_slice(spec_digest_for(889).as_bytes());
        p.extend_from_slice(&(isa_str.len() as u32).to_le_bytes());
        p.extend_from_slice(isa_str.as_bytes());
        p.extend_from_slice(&1u32.to_le_bytes());
        p.extend_from_slice(npkg_999_digest.as_bytes());
        p.extend_from_slice(proof_999_digest.as_bytes());
        p.extend_from_slice(&10u64.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&4u64.to_le_bytes());
        p.push(2u8);
        p.extend_from_slice(&0u64.to_le_bytes());
        p.push(0u8);
        let f_wire = encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &p).expect("encode frontier");
        let f_digest = Blake3Hex32::of_bytes(&f_wire);
        store_a
            .put_blob_verified(&f_digest, &f_wire)
            .expect("store frontier");
        let key = pareto_frontier_key(&spec_digest_for(889), isa_str);
        let p_root = hamt_insert(&mut store_a, None, &key, &f_digest).expect("hamt insert");
        commit_world_root(
            &mut store_a,
            WorldRootCommitInput::genesis(None, Some(p_root), None, None),
        )
        .expect("commit cross-spec unadm gen1")
    };

    let store_a_arc = Arc::new(store_a);

    // Verify Attack 1 is rejected fail-closed by BOTH default and admitting sync!
    let (addr1, ep1, h1) = spawn_raw_world_root_server(
        Arc::clone(&store_a_arc),
        forged_tier_gen2.world_root_blake3().clone(),
    )
    .await;
    let err_default_1 = sync_world_over_quic_bao(&mut store_b, &ref_b, addr1.clone())
        .expect_err("default QUIC sync must reject forged tier_byte=1");
    assert!(
        err_default_1.contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE),
        "unexpected err_default_1: {err_default_1}"
    );
    assert_eq!(
        ref_b.read_current().expect("read ref_b"),
        Some(g1_b.world_root_blake3().clone())
    );
    let err_admit_1 =
        sync_world_over_quic_bao_admitting(&mut store_b, &ref_b, addr1, try_admit_world_sync_npkg)
            .expect_err("admitting QUIC sync must reject forged tier_byte=1 with code mismatch");
    assert!(
        err_admit_1.contains("verify_npkg_v3_and_admit failed"),
        "unexpected err_admit_1: {err_admit_1}"
    );
    assert_eq!(
        ref_b.read_current().expect("read ref_b"),
        Some(g1_b.world_root_blake3().clone())
    );
    h1.abort();
    ep1.close().await;

    // Verify Attack 2a (cross-spec smuggling with tier_byte=1) is rejected fail-closed by BOTH!
    let (addr2, ep2, h2) = spawn_raw_world_root_server(
        Arc::clone(&store_a_arc),
        cross_spec_gen2.world_root_blake3().clone(),
    )
    .await;
    let err_default_2 = sync_world_over_quic_bao(&mut store_b, &ref_b, addr2.clone())
        .expect_err("default QUIC sync must reject cross-spec smuggling");
    assert!(
        err_default_2.contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH)
            || err_default_2.contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE),
        "unexpected err_default_2: {err_default_2}"
    );
    assert_eq!(
        ref_b.read_current().expect("read ref_b"),
        Some(g1_b.world_root_blake3().clone())
    );
    let err_admit_2 =
        sync_world_over_quic_bao_admitting(&mut store_b, &ref_b, addr2, try_admit_world_sync_npkg)
            .expect_err("admitting QUIC sync must reject cross-spec smuggling");
    assert!(
        err_admit_2.contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH),
        "unexpected err_admit_2: {err_admit_2}"
    );
    assert_eq!(
        ref_b.read_current().expect("read ref_b"),
        Some(g1_b.world_root_blake3().clone())
    );
    h2.abort();
    ep2.close().await;

    // Verify Attack 2b (cross-spec smuggling with tier_byte=0 on empty Peer C) fails specifically
    // with E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH on BOTH default and admitting sync!
    let dir_c = make_temp_store_dir("forged-tier-c");
    let mut store_c = ShardedDiskBlobStore::open(dir_c.join("blobs")).expect("open C");
    let ref_c = AtomicWorldRootRef::open(dir_c.clone()).expect("open ref C");
    let (addr3, ep3, h3) = spawn_raw_world_root_server(
        Arc::clone(&store_a_arc),
        cross_spec_unadm_gen1.world_root_blake3().clone(),
    )
    .await;
    let err_default_3 = sync_world_over_quic_bao(&mut store_c, &ref_c, addr3.clone())
        .expect_err("default QUIC sync must reject cross-spec tier_byte=0");
    assert!(
        err_default_3.contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH),
        "unexpected err_default_3: {err_default_3}"
    );
    assert_eq!(ref_c.read_current().expect("read ref_c"), None);
    let err_admit_3 =
        sync_world_over_quic_bao_admitting(&mut store_c, &ref_c, addr3, try_admit_world_sync_npkg)
            .expect_err("admitting QUIC sync must reject cross-spec tier_byte=0");
    assert!(
        err_admit_3.contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH),
        "unexpected err_admit_3: {err_admit_3}"
    );
    assert_eq!(ref_c.read_current().expect("read ref_c"), None);
    h3.abort();
    ep3.close().await;

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
    let _ = fs::remove_dir_all(&dir_c);
}

fn count_blob_files(dir: &std::path::Path) -> usize {
    let mut total = 0usize;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("blob") {
                total += 1;
            }
        }
    }
    total
}

#[test]
fn redteam_p3_1_p1_1_cli_world_pareto_defers_cas_writes_and_derives_attrs() {
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let work_dir = make_temp_store_dir("cli-world-pareto");
    let store_dir = work_dir.join("store");
    let blobs_dir = store_dir.join("blobs");

    let valid_spec = spec_digest_for(42);
    let wrong_spec = spec_digest_for(43);
    let valid_npkg = npkg_bytes_for(42);
    let valid_npkg_path = work_dir.join("valid.npkg");
    let garbage_npkg_path = work_dir.join("garbage.npkg");
    fs::write(&valid_npkg_path, &valid_npkg).expect("write valid.npkg");
    fs::write(&garbage_npkg_path, b"NOT_AN_NPKG_V3").expect("write garbage.npkg");

    // 1. Corrupt .npkg file MUST fail closed and write ZERO blobs to disk CAS (P3-1)!
    let out_garbage = std::process::Command::new(bin)
        .args([
            "world-pareto",
            "--store-dir",
            store_dir.to_str().expect("utf8"),
            "--spec-id",
            &valid_spec.to_hex(),
            "--npkg-file",
            garbage_npkg_path.to_str().expect("utf8"),
            "--step-bound",
            "100",
        ])
        .output()
        .expect("run world-pareto garbage");
    assert!(!out_garbage.status.success());
    assert!(
        String::from_utf8_lossy(&out_garbage.stderr).contains(E_MERKLE_WORLD_INVALID_NPKG),
        "stderr: {}",
        String::from_utf8_lossy(&out_garbage.stderr)
    );
    assert_eq!(
        count_blob_files(&blobs_dir),
        0,
        "garbage must write 0 blobs"
    );

    // 2. Wrong --spec-id MUST fail closed and write ZERO blobs to disk CAS (P3-1)!
    let out_wrong_spec = std::process::Command::new(bin)
        .args([
            "world-pareto",
            "--store-dir",
            store_dir.to_str().expect("utf8"),
            "--spec-id",
            &wrong_spec.to_hex(),
            "--npkg-file",
            valid_npkg_path.to_str().expect("utf8"),
            "--step-bound",
            "100",
        ])
        .output()
        .expect("run world-pareto wrong spec");
    assert!(!out_wrong_spec.status.success());
    assert!(
        String::from_utf8_lossy(&out_wrong_spec.stderr)
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH),
        "stderr: {}",
        String::from_utf8_lossy(&out_wrong_spec.stderr)
    );
    assert_eq!(
        count_blob_files(&blobs_dir),
        0,
        "wrong spec-id must write 0 blobs"
    );

    // 3. Mismatched optional --code-bytes cross-check MUST fail closed and write ZERO blobs!
    let out_bad_code = std::process::Command::new(bin)
        .args([
            "world-pareto",
            "--store-dir",
            store_dir.to_str().expect("utf8"),
            "--spec-id",
            &valid_spec.to_hex(),
            "--npkg-file",
            valid_npkg_path.to_str().expect("utf8"),
            "--step-bound",
            "100",
            "--code-bytes",
            "99999",
        ])
        .output()
        .expect("run world-pareto bad code-bytes");
    assert!(!out_bad_code.status.success());
    assert!(
        String::from_utf8_lossy(&out_bad_code.stderr)
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH),
        "stderr: {}",
        String::from_utf8_lossy(&out_bad_code.stderr)
    );
    assert_eq!(
        count_blob_files(&blobs_dir),
        0,
        "mismatched --code-bytes must write 0 blobs"
    );

    // 4. Valid invocation without --isa/--code-bytes/--stack-bytes derives all three from .npkg v3!
    let out_ok = std::process::Command::new(bin)
        .args([
            "world-pareto",
            "--store-dir",
            store_dir.to_str().expect("utf8"),
            "--spec-id",
            &valid_spec.to_hex(),
            "--npkg-file",
            valid_npkg_path.to_str().expect("utf8"),
            "--step-bound",
            "100",
        ])
        .output()
        .expect("run world-pareto valid");
    assert!(
        out_ok.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out_ok.stdout).expect("parse world-pareto json");
    let (host_isa, _) = host_isa_profile();
    assert_eq!(parsed["isa_tag"], host_isa.as_str());
    assert_eq!(parsed["code_bytes"], 4);
    assert_eq!(parsed["stack_bytes"], 0);
    assert_eq!(parsed["admission_tier"], "structural_unadmitted");
    assert!(count_blob_files(&blobs_dir) >= 4);

    let _ = fs::remove_dir_all(&work_dir);
}
