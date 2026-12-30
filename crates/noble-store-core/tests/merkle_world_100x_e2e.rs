//! Comprehensive E2E tests for all 3 tiers of Noble's 100x CA Store Noble DAG
//! (`crates/noble-store-core/src/merkle_world.rs` + `local_disk::ShardedDiskBlobStore`
//! + `local_disk::AtomicWorldRootRef`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::{
    check_dep_cut_unaffected, commit_world_root, decode_nmd1_any, decode_nmd1_node,
    diff_hamt_roots, encode_nmd1_node, hamt_collect_reachable, hamt_get, hamt_insert, hamt_remove,
    index_flat_dag_subgraphs, insert_pareto_candidate, insert_pareto_candidate_unadmitted,
    load_world_root, lookup_equiv_edge, lookup_subgraph_proof, pareto_dominates,
    pareto_frontier_key, reconcile_world_from_peer, reconcile_world_from_peer_admitting,
    record_equiv_edge, resolve_pareto_optimal, world_collect_reachable, world_node_identity,
    AdmittedParetoCandidate, MerkleHamtIndex, ParetoAdmissionTier, ParetoCandidate,
    ParetoCandidateMetrics, ParetoFrontierTable, WorldNodeKind, WorldRootCommitInput,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH, E_MERKLE_WORLD_BLOB_NOT_FOUND,
    E_MERKLE_WORLD_CORRUPT_PARETO, E_MERKLE_WORLD_EQUIV_CONFLICT, E_MERKLE_WORLD_INVALID_BITMAP,
    E_MERKLE_WORLD_INVALID_CANDIDATE, E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH, E_MERKLE_WORLD_KIND,
    E_MERKLE_WORLD_MAGIC, E_MERKLE_WORLD_MAX_DEPTH, E_MERKLE_WORLD_MVCC_DIVERGED,
    E_MERKLE_WORLD_MVCC_DOWNGRADE, E_MERKLE_WORLD_TRAILING_BYTES, E_MERKLE_WORLD_TRUNCATED,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE, MAX_HAMT_DEPTH, MAX_PARETO_FRONTIER_ENTRIES, NMD1_MAGIC,
    NPKG_V3_MAGIC,
};
use noble_store_core::storage_port::{
    ContractStoreEntry, InMemorySlotStorage, SlotStoragePort, StoreError,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::store_linked::StoreCasNode;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::noble_ssa_ast::ast::{ScalarBinOp, StoreWorldStmt};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

const PARETO_TARGET_ROOT: &str = "NoblePareto.code_ok";
const PARETO_CODE_DEF: &str = "NobleCode";
const PARETO_SYMBOL_NAME: &str = "pareto_kernel";

const PARETO_LEAN_BASE_SRC: &str = r#"
def paretoSem (xs : List UInt8) : Prop := xs = xs
theorem paretoSem_ok (xs : List UInt8) : paretoSem xs := rfl
def paretoAnchor : List UInt8 := [0x00, 0x01]
theorem paretoAnchor_ok : paretoSem paretoAnchor := paretoSem_ok paretoAnchor
"#;

struct ParetoAdmitFixture {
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

fn find_lean435_bin_dir() -> std::path::PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = std::path::PathBuf::from(dir);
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
    if let Ok(entries) = std::fs::read_dir(std::path::Path::new("/nix").join("store")) {
        let mut candidates: Vec<std::path::PathBuf> = entries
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

fn pareto_expected_statement() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("paretoSem".to_string()),
        OptionBNoStdExprAst::Const(PARETO_CODE_DEF.to_string()),
    )
}

fn encode_code_bound_nld1(fix: &ParetoAdmitFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{PARETO_CODE_DEF}\"}}}}\n"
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

fn pareto_fixture() -> &'static ParetoAdmitFixture {
    static FIX: OnceLock<ParetoAdmitFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-merkle-world-lean-base-{pid}"));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create lean tmp dir");
        let lean_path = tmp_dir.join("ParetoBase.lean");
        let olean_path = tmp_dir.join("ParetoBase.olean");
        std::fs::write(&lean_path, PARETO_LEAN_BASE_SRC).expect("write ParetoBase.lean");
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
        let _ = std::fs::remove_dir_all(&tmp_dir);
        assert!(
            export.status.success(),
            "leanexport 4.35 failed:\n{}",
            String::from_utf8_lossy(&export.stderr)
        );
        let mut base_ndjson = String::from_utf8(export.stdout).expect("utf8 leanexport");
        if !base_ndjson.ends_with('\n') {
            base_ndjson.push('\n');
        }

        // Extract exact `in` / `ie` anchor IDs from real Lean 4.35 export!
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
        // anchor_val_ie = ((List.cons UInt8) elem0) tail1
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        // tail1_ie = ((List.cons UInt8) elem1) (List.nil UInt8)
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        // elem0_ie = ((OfNat.ofNat UInt8) lit0) (UInt8.instOfNat lit0)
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
        .expect("checkpoint real Lean 4.35 base env");
        let mut fix = ParetoAdmitFixture {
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
        let spec_nld1 = encode_code_bound_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &pareto_expected_statement(),
            PARETO_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("derive consumer meaning closure");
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

fn e_machine_for_isa(isa_profile: NpkgCoreIsaProfile) -> u16 {
    match isa_profile {
        NpkgCoreIsaProfile::Aarch64Neon => 183u16,
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::Wasm32
        | NpkgCoreIsaProfile::Riscv64 => 62u16,
    }
}

fn build_real_npkg_v3_with_params(
    spec_id: &Blake3Hex32,
    tag: &str,
    isa_profile: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bound_bytes: u32,
) -> Vec<u8> {
    let fix = pareto_fixture();
    let e_machine = e_machine_for_isa(isa_profile);
    let mut code = Vec::with_capacity(code_len);
    let mut block_idx = 0u32;
    while code.len() < code_len {
        let h = blake3::hash(format!("{tag}:{block_idx}").as_bytes());
        let rem = code_len - code.len();
        code.extend_from_slice(&h.as_bytes()[..rem.min(32)]);
        block_idx += 1;
    }
    let nld1 = encode_code_bound_nld1(fix, &code);
    let elf_payload = mock_elf64_for_code(e_machine, &code);
    let sym = NpkgV3BuildSymbol {
        name: PARETO_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: PARETO_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *blake3::hash(format!("contract:{tag}").as_bytes()).as_bytes(),
        abi_id: *blake3::hash(format!("abi:{tag}").as_bytes()).as_bytes(),
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build real .npkg v3 container")
}

fn build_real_npkg_v3_bytes(spec_id: &Blake3Hex32, tag: &str) -> Vec<u8> {
    let (isa_profile, _) = host_isa_profile();
    build_real_npkg_v3_with_params(spec_id, tag, isa_profile, 4, 0)
}

fn try_admit_real_npkg_v3<'a>(
    npkg_bytes: &'a [u8],
) -> Result<noble_verify_core::npkg_v3_core::NpkgV3Admitted<'a>, StoreError> {
    let fix = pareto_fixture();
    let view = verify_npkg_v3_structural_bytes(npkg_bytes)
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
        PARETO_SYMBOL_NAME.to_string(),
    );
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), pareto_expected_statement());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: PARETO_CODE_DEF.to_string(),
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
    verify_npkg_v3_and_admit(npkg_bytes, &auth, &policy)
        .map_err(|e| StoreError::Storage(format!("verify_npkg_v3_and_admit failed: {e}")))
}

fn admit_real_npkg_v3<'a>(
    npkg_bytes: &'a [u8],
) -> noble_verify_core::npkg_v3_core::NpkgV3Admitted<'a> {
    try_admit_real_npkg_v3(npkg_bytes).expect("verify_npkg_v3_and_admit")
}

fn digest_of_label(label: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(label.as_bytes())
}

fn store_blob<S: SlotStoragePort>(storage: &mut S, bytes: &[u8]) -> Blake3Hex32 {
    let digest = Blake3Hex32::of_bytes(bytes);
    storage
        .put_blob_verified(&digest, bytes)
        .expect("store verified blob");
    digest
}

fn store_proof_blob<S: SlotStoragePort>(storage: &mut S, tag: &str) -> Blake3Hex32 {
    store_blob(storage, format!("lean-proof-payload:{tag}").as_bytes())
}

fn store_real_npkg_and_proof_with_params<S: SlotStoragePort>(
    storage: &mut S,
    spec_id: &Blake3Hex32,
    tag: &str,
    isa_profile: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bound_bytes: u32,
) -> (Vec<u8>, Blake3Hex32, Blake3Hex32) {
    let npkg_bytes =
        build_real_npkg_v3_with_params(spec_id, tag, isa_profile, code_len, stack_bound_bytes);
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("parse real npkg v3");
    let npkg_digest = store_blob(storage, &npkg_bytes);
    let proof_digest = store_blob(storage, view.proof_table_slice());
    assert_eq!(
        proof_digest.as_bytes(),
        view.proof_table_blake3(),
        "stored proof table digest must match container header"
    );
    (npkg_bytes, npkg_digest, proof_digest)
}

fn store_real_npkg_and_proof<S: SlotStoragePort>(
    storage: &mut S,
    spec_id: &Blake3Hex32,
    tag: &str,
) -> (Vec<u8>, Blake3Hex32, Blake3Hex32) {
    let (isa_profile, _) = host_isa_profile();
    store_real_npkg_and_proof_with_params(storage, spec_id, tag, isa_profile, 4, 0)
}

fn make_cand_in_storage<S: SlotStoragePort>(
    storage: &mut S,
    spec_id: &Blake3Hex32,
    isa_profile: NpkgCoreIsaProfile,
    npkg_tag: &str,
    step_bound: u64,
    stack_bytes: u32,
    code_bytes: usize,
    ct_level: u8,
    dep_cut_mask: u64,
) -> AdmittedParetoCandidate {
    let (npkg_bytes, _npkg_digest, _proof_digest) = store_real_npkg_and_proof_with_params(
        storage,
        spec_id,
        npkg_tag,
        isa_profile,
        code_bytes,
        stack_bytes,
    );
    let admitted = admit_real_npkg_v3(&npkg_bytes);
    AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask,
        },
    )
    .expect("valid admitted pareto candidate")
}

// ---------------------------------------------------------------------------
// Tier 1: NMD1 Wire Codec, Persistent 16-way Merkle-HAMT, MVCC WorldRootSnapshot
// ---------------------------------------------------------------------------

#[test]
fn tier1_nmd1_wire_codec_roundtrip_and_fail_closed() {
    let all_kinds = [
        WorldNodeKind::SpecNfd1,
        WorldNodeKind::ProofNld1,
        WorldNodeKind::CodeNpkgV3,
        WorldNodeKind::EquivEdge,
        WorldNodeKind::HamtInternal,
        WorldNodeKind::HamtLeaf,
        WorldNodeKind::WorldRoot,
    ];
    let payload = b"noble-nmd1-deterministic-payload";
    for kind in all_kinds {
        let wire = encode_nmd1_node(kind, payload).expect("encode NMD1");
        assert_eq!(&wire[..8], &NMD1_MAGIC);
        let (dec_kind, dec_payload) = decode_nmd1_any(&wire).expect("decode any");
        assert_eq!(dec_kind, kind);
        assert_eq!(dec_payload, payload);
        let exact = decode_nmd1_node(&wire, kind).expect("decode exact kind");
        assert_eq!(exact, payload);
    }

    // Domain separation across kinds with identical payload.
    assert_ne!(
        world_node_identity(WorldNodeKind::SpecNfd1, payload),
        world_node_identity(WorldNodeKind::ProofNld1, payload)
    );

    // Fail-closed: wrong magic.
    let mut bad_magic = encode_nmd1_node(WorldNodeKind::WorldRoot, payload).expect("encode");
    bad_magic[0] = b'X';
    let err = decode_nmd1_any(&bad_magic).expect_err("bad magic must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_MAGIC));

    // Fail-closed: unknown kind tag.
    let mut bad_kind = encode_nmd1_node(WorldNodeKind::WorldRoot, payload).expect("encode");
    bad_kind[8] = 0xFE;
    let err = decode_nmd1_any(&bad_kind).expect_err("bad kind must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_KIND));

    // Fail-closed: mismatched expected kind.
    let leaf_wire = encode_nmd1_node(WorldNodeKind::HamtLeaf, payload).expect("encode");
    let err = decode_nmd1_node(&leaf_wire, WorldNodeKind::WorldRoot).expect_err("wrong kind");
    assert!(err.to_string().contains(E_MERKLE_WORLD_KIND));

    // Fail-closed: truncated payload.
    let truncated = &leaf_wire[..leaf_wire.len() - 1];
    let err = decode_nmd1_any(truncated).expect_err("truncated must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_TRUNCATED));

    // Fail-closed: trailing bytes.
    let mut trailing = leaf_wire.clone();
    trailing.push(0x00);
    let err = decode_nmd1_any(&trailing).expect_err("trailing must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_TRAILING_BYTES));
}

#[test]
fn tier1_merkle_hamt_insert_get_remove_canonical_and_reachable() {
    let mut storage = InMemorySlotStorage::new();
    let mut hamt = MerkleHamtIndex::empty();

    // Insert 256 distinct keys.
    for i in 0u32..256u32 {
        let k = digest_of_label(&format!("hamt-key-{i}"));
        let v = digest_of_label(&format!("hamt-val-{i}"));
        let _ = hamt.insert(&mut storage, &k, &v).expect("hamt insert");
    }
    let root_256 = hamt.root().expect("non-empty root").clone();

    // Every inserted key resolves accurately; missing keys return None.
    for i in 0u32..256u32 {
        let k = digest_of_label(&format!("hamt-key-{i}"));
        let expected_v = digest_of_label(&format!("hamt-val-{i}"));
        let got = hamt_get(&storage, Some(&root_256), &k).expect("hamt get");
        assert_eq!(got, Some(expected_v));
    }
    assert_eq!(
        hamt_get(&storage, Some(&root_256), &digest_of_label("absent-key")).expect("absent get"),
        None
    );

    // Immutability / MVCC: updating key 7 creates a new root while old root preserves old value.
    let k7 = digest_of_label("hamt-key-7");
    let v7_old = digest_of_label("hamt-val-7");
    let v7_new = digest_of_label("hamt-val-7-v2");
    let root_updated = hamt_insert(&mut storage, Some(&root_256), &k7, &v7_new).expect("update");
    assert_ne!(root_updated, root_256);
    assert_eq!(
        hamt_get(&storage, Some(&root_256), &k7).expect("old root"),
        Some(v7_old)
    );
    assert_eq!(
        hamt_get(&storage, Some(&root_updated), &k7).expect("new root"),
        Some(v7_new)
    );

    // History-independent canonical deletion: insert {a, b, c} then remove b == insert {a, c}.
    let ka = digest_of_label("canon-a");
    let va = digest_of_label("val-a");
    let kb = digest_of_label("canon-b");
    let vb = digest_of_label("val-b");
    let kc = digest_of_label("canon-c");
    let vc = digest_of_label("val-c");

    let r_ac = hamt_insert(&mut storage, None, &ka, &va).expect("ins a");
    let r_ac = hamt_insert(&mut storage, Some(&r_ac), &kc, &vc).expect("ins c");

    let r_abc = hamt_insert(&mut storage, None, &ka, &va).expect("ins a");
    let r_abc = hamt_insert(&mut storage, Some(&r_abc), &kb, &vb).expect("ins b");
    let r_abc = hamt_insert(&mut storage, Some(&r_abc), &kc, &vc).expect("ins c");
    let r_after_del = hamt_remove(&mut storage, Some(&r_abc), &kb)
        .expect("remove b")
        .expect("non-empty");
    assert_eq!(
        r_after_del, r_ac,
        "HAMT root must be canonical and history-independent after deletion"
    );

    // Removing remaining keys collapses cleanly to None.
    let r_only_c = hamt_remove(&mut storage, Some(&r_after_del), &ka)
        .expect("remove a")
        .expect("c remains");
    let r_empty = hamt_remove(&mut storage, Some(&r_only_c), &kc).expect("remove c");
    assert_eq!(r_empty, None);

    // Pure Merkle reachability marks live nodes + leaf values without directory scans.
    let mut reachable = BTreeSet::new();
    hamt_collect_reachable(&storage, &r_ac, &mut reachable).expect("collect reachable");
    assert!(reachable.contains(&r_ac));
    assert!(reachable.contains(&va));
    assert!(reachable.contains(&vc));
    assert!(!reachable.contains(&vb));
}

#[test]
fn tier1_world_root_snapshot_monotonic_mvcc_and_fail_closed() {
    let mut storage = InMemorySlotStorage::new();

    // Genesis generation must be 1.
    let bad_gen0 = commit_world_root(
        &mut storage,
        WorldRootCommitInput {
            generation: 0,
            parent_world_root: None,
            spec_subgraph_root: None,
            pareto_egraph_root: None,
            equiv_edges_root: None,
            vein_promotions_blob: None,
        },
    )
    .expect_err("gen 0 forbidden");
    assert!(bad_gen0
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // Dangling subtree root must fail closed.
    let dangling = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(Some(digest_of_label("missing-subtree")), None, None, None),
    )
    .expect_err("dangling root forbidden");
    assert!(dangling.to_string().contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));

    // Valid Gen-1 -> Gen-2 chain using real NFD1 subgraph indexing.
    let stmt1 = StoreWorldStmt::SetConst { dst: 0, imm: 11 };
    let arena1 = FlatDagArena::from_store_world_stmt(&stmt1).expect("arena1");
    let proof1 = store_proof_blob(&mut storage, "mvcc-proof-1");
    let idx1 = index_flat_dag_subgraphs(&mut storage, None, &arena1, &proof1).expect("idx1");
    let h1 = idx1.new_hamt_root().clone();
    let gen1 = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(Some(h1.clone()), None, None, None),
    )
    .expect("commit gen1");
    assert_eq!(gen1.generation(), 1);
    assert_eq!(gen1.parent_world_root(), None);

    // Non-monotonic generation jump (1 -> 3) must fail closed.
    let bad_jump = commit_world_root(
        &mut storage,
        WorldRootCommitInput {
            generation: 3,
            parent_world_root: Some(gen1.world_root_blake3().clone()),
            spec_subgraph_root: Some(h1.clone()),
            pareto_egraph_root: None,
            equiv_edges_root: None,
            vein_promotions_blob: None,
        },
    )
    .expect_err("non-monotonic generation must fail");
    assert!(bad_jump
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    let stmt2 = StoreWorldStmt::SetConst { dst: 1, imm: 22 };
    let arena2 = FlatDagArena::from_store_world_stmt(&stmt2).expect("arena2");
    let proof2 = store_proof_blob(&mut storage, "mvcc-proof-2");
    let idx2 = index_flat_dag_subgraphs(&mut storage, Some(&h1), &arena2, &proof2).expect("idx2");
    let h2 = idx2.new_hamt_root().clone();
    let gen2_input =
        WorldRootCommitInput::next_from(&gen1, Some(h2), None, None, None).expect("next_from gen1");
    let gen2 = commit_world_root(&mut storage, gen2_input).expect("commit gen2");
    assert_eq!(gen2.generation(), 2);
    assert_eq!(gen2.parent_world_root(), Some(gen1.world_root_blake3()));

    // Instant MVCC snapshot read / rollback by loading Gen-1 root hash directly.
    let loaded_gen1 = load_world_root(&storage, gen1.world_root_blake3()).expect("load gen1");
    assert_eq!(loaded_gen1, gen1);
    assert_eq!(
        lookup_subgraph_proof(
            &storage,
            loaded_gen1.spec_subgraph_root(),
            arena2.root_digest()
        )
        .expect("gen1 has no arena2"),
        None
    );

    let mut reach_gen1 = BTreeSet::new();
    world_collect_reachable(&storage, gen1.world_root_blake3(), &mut reach_gen1)
        .expect("reachable gen1");
    assert!(reach_gen1.contains(gen1.world_root_blake3()));
    assert!(reach_gen1.contains(&proof1));
    assert!(reach_gen1.contains(idx1.nfd1_blob_blake3()));
    assert!(reach_gen1.contains(idx1.spec_node_blob_blake3()));
    assert!(!reach_gen1.contains(&proof2));
}

// ---------------------------------------------------------------------------
// Tier 2A: Store-Wide NFD1 Subgraph Memoization
// ---------------------------------------------------------------------------

#[test]
fn tier2_nfd1_subgraph_memoization_reuses_shared_subgraphs_across_modules() {
    let mut storage = InMemorySlotStorage::new();

    // Shared sub-computation used by both Module A and Module B.
    let shared_block = StoreWorldStmt::Pair(
        Box::new(StoreWorldStmt::SetConst { dst: 1, imm: 42 }),
        Box::new(StoreWorldStmt::BinOp {
            op: ScalarBinOp::Add,
            dst: 2,
            lhs: 0,
            rhs: 1,
        }),
    );
    let mod_a_stmt = StoreWorldStmt::Pair(
        Box::new(shared_block.clone()),
        Box::new(StoreWorldStmt::SetConst { dst: 3, imm: 7 }),
    );
    let mod_b_stmt = StoreWorldStmt::Pair(
        Box::new(shared_block),
        Box::new(StoreWorldStmt::SetConst { dst: 3, imm: 99 }),
    );

    let arena_a = FlatDagArena::from_store_world_stmt(&mod_a_stmt).expect("arena a");
    let arena_b = FlatDagArena::from_store_world_stmt(&mod_b_stmt).expect("arena b");
    let proof_a = store_proof_blob(&mut storage, "lean-proof-module-a");
    let proof_b = store_proof_blob(&mut storage, "lean-proof-module-b");

    // First module: all subgraphs newly indexed.
    let rec_a =
        index_flat_dag_subgraphs(&mut storage, None, &arena_a, &proof_a).expect("index arena a");
    assert_eq!(rec_a.total_subgraphs(), arena_a.node_count());
    assert_eq!(rec_a.reused_subgraphs(), 0);
    assert_eq!(rec_a.newly_indexed_subgraphs(), arena_a.node_count());

    // Second module shares `shared_block` (SetConst 42, BinOp Add, Pair) -> O(1) memoization hits!
    let rec_b = index_flat_dag_subgraphs(
        &mut storage,
        Some(rec_a.new_hamt_root()),
        &arena_b,
        &proof_b,
    )
    .expect("index arena b");
    assert_eq!(rec_b.total_subgraphs(), arena_b.node_count());
    assert!(
        rec_b.reused_subgraphs() >= 3,
        "expected >= 3 reused shared subgraphs, got {}",
        rec_b.reused_subgraphs()
    );
    assert_eq!(
        rec_b.reused_subgraphs() + rec_b.newly_indexed_subgraphs(),
        rec_b.total_subgraphs()
    );

    // Re-indexing Module A hits 100% cache reuse.
    let rec_a2 = index_flat_dag_subgraphs(
        &mut storage,
        Some(rec_b.new_hamt_root()),
        &arena_a,
        &proof_a,
    )
    .expect("reindex a");
    assert_eq!(rec_a2.reused_subgraphs(), arena_a.node_count());
    assert_eq!(rec_a2.newly_indexed_subgraphs(), 0);
    assert_eq!(rec_a2.new_hamt_root(), rec_b.new_hamt_root());

    // O(1) lookup by DagDigest returns the memoized proof blob.
    assert_eq!(
        lookup_subgraph_proof(&storage, Some(rec_b.new_hamt_root()), arena_a.root_digest())
            .expect("lookup a"),
        Some(proof_a)
    );
    assert_eq!(
        lookup_subgraph_proof(&storage, Some(rec_b.new_hamt_root()), arena_b.root_digest())
            .expect("lookup b"),
        Some(proof_b)
    );
}

// ---------------------------------------------------------------------------
// Tier 2B & 2C: Proof-Carrying Pareto Frontier + E-Graph Equiv + Early Cutoff
// ---------------------------------------------------------------------------

#[test]
fn tier2_pareto_frontier_dominance_pruning_resolution_and_order_independence() {
    let mut storage = InMemorySlotStorage::new();
    let spec = digest_of_label("spec:blake3_compress");
    let isa_profile = NpkgCoreIsaProfile::X86_64Avx512Vl;
    let isa = isa_profile.as_str();

    // Invalid candidate validation checks (fail-closed): ISA/code/stack are derived strictly
    // from the .npkg v3 container; zero step_bound and invalid lookup ISA fail closed.
    let sample_npkg =
        build_real_npkg_v3_with_params(&spec, "npkg-validation-sample", isa_profile, 16, 64);
    let sample_admitted = admit_real_npkg_v3(&sample_npkg);
    let bad_steps = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &sample_admitted,
        &sample_npkg,
        ParetoCandidateMetrics {
            step_bound: 0,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect_err("zero step_bound must fail");
    assert!(bad_steps
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    let bad_lookup_isa = resolve_pareto_optimal(&storage, None, &spec, "bad isa!", 1024, 0)
        .expect_err("invalid lookup isa must fail");
    assert!(bad_lookup_isa
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    // Non-dominated tradeoff candidates (backed by real .npkg v3 + proof blobs with
    // container-derived isa_tag, code_bytes, and stack_bytes):
    let fast_heavy_stack = make_cand_in_storage(
        &mut storage,
        &spec,
        isa_profile,
        "npkg-fast-heavy",
        120,
        256,
        32,
        1,
        0b0011,
    );
    let compact_low_stack = make_cand_in_storage(
        &mut storage,
        &spec,
        isa_profile,
        "npkg-compact",
        210,
        64,
        12,
        1,
        0b0011,
    );
    let ct_hardened = make_cand_in_storage(
        &mut storage,
        &spec,
        isa_profile,
        "npkg-ct2",
        240,
        64,
        16,
        2,
        0b0101,
    );
    let dominated = make_cand_in_storage(
        &mut storage,
        &spec,
        isa_profile,
        "npkg-dominated",
        300,
        128,
        20,
        1,
        0b0011,
    );
    let superopt_winner = make_cand_in_storage(
        &mut storage,
        &spec,
        isa_profile,
        "npkg-superopt",
        100,
        64,
        12,
        1,
        0b0011,
    );
    assert_eq!(fast_heavy_stack.isa_tag(), isa);
    assert_eq!(fast_heavy_stack.code_bytes(), 32);
    assert_eq!(fast_heavy_stack.stack_bytes(), 256);

    assert!(pareto_dominates(
        compact_low_stack.candidate(),
        dominated.candidate()
    ));
    assert!(!pareto_dominates(
        fast_heavy_stack.candidate(),
        compact_low_stack.candidate()
    ));
    assert!(pareto_dominates(
        superopt_winner.candidate(),
        fast_heavy_stack.candidate()
    ));
    assert!(pareto_dominates(
        superopt_winner.candidate(),
        compact_low_stack.candidate()
    ));
    assert!(!pareto_dominates(
        superopt_winner.candidate(),
        ct_hardened.candidate()
    ));

    let mut table = ParetoFrontierTable::empty();
    let r1 = table
        .insert_candidate(&mut storage, fast_heavy_stack.clone())
        .expect("ins 1");
    assert!(r1.admitted_to_frontier());
    assert!(r1.is_proof_admitted());
    assert_eq!(r1.frontier_len(), 1);

    let r2 = table
        .insert_candidate(&mut storage, compact_low_stack.clone())
        .expect("ins 2");
    assert!(r2.admitted_to_frontier());
    assert_eq!(r2.frontier_len(), 2);

    let r3 = table
        .insert_candidate(&mut storage, ct_hardened.clone())
        .expect("ins 3");
    assert!(r3.admitted_to_frontier());
    assert_eq!(r3.frontier_len(), 3);

    // Strictly dominated candidate is NOT admitted and does not change the HAMT root.
    let r4 = table
        .insert_candidate(&mut storage, dominated)
        .expect("ins dominated");
    assert!(!r4.admitted_to_frontier());
    assert_eq!(r4.evicted_dominated_count(), 0);
    assert_eq!(r4.frontier_len(), 3);
    assert_eq!(r4.new_pareto_root(), r3.new_pareto_root());

    // Budget-aware O(1) resolution before superopt:
    // Tight stack (<= 64 B), ct >= 1 -> picks `compact_low_stack` (210 steps).
    let best_tight = table
        .resolve_optimal(&storage, &spec, isa, 64, 1)
        .expect("resolve tight")
        .expect("found tight");
    assert_eq!(&best_tight, compact_low_stack.candidate());

    // Generous stack (<= 512 B), ct >= 1 -> picks `fast_heavy_stack` (120 steps).
    let best_fast = table
        .resolve_optimal(&storage, &spec, isa, 512, 1)
        .expect("resolve fast")
        .expect("found fast");
    assert_eq!(&best_fast, fast_heavy_stack.candidate());

    // Strict CT >= 2 -> picks `ct_hardened`.
    let best_ct2 = table
        .resolve_optimal(&storage, &spec, isa, 512, 2)
        .expect("resolve ct2")
        .expect("found ct2");
    assert_eq!(&best_ct2, ct_hardened.candidate());

    // Superopt winner strictly dominates BOTH `fast_heavy_stack` and `compact_low_stack`,
    // evicting 2 incumbents while preserving `ct_hardened` (frontier_len: 3 -> 2)!
    let r5 = table
        .insert_candidate(&mut storage, superopt_winner.clone())
        .expect("ins superopt");
    assert!(r5.admitted_to_frontier());
    assert_eq!(r5.evicted_dominated_count(), 2);
    assert_eq!(r5.frontier_len(), 2);

    let best_after = resolve_pareto_optimal(&storage, table.root(), &spec, isa, 64, 1)
        .expect("resolve after")
        .expect("found");
    assert_eq!(&best_after, superopt_winner.candidate());

    // Order independence: inserting {ct_hardened, superopt_winner} in reverse order yields the
    // exact same frontier blob & HAMT root.
    let mut storage_rev = InMemorySlotStorage::new();
    let _ = store_real_npkg_and_proof_with_params(
        &mut storage_rev,
        &spec,
        "npkg-superopt",
        isa_profile,
        12,
        64,
    );
    let _ = store_real_npkg_and_proof_with_params(
        &mut storage_rev,
        &spec,
        "npkg-ct2",
        isa_profile,
        16,
        64,
    );
    let r_a =
        insert_pareto_candidate(&mut storage_rev, None, superopt_winner.clone()).expect("rev 1");
    let r_b = insert_pareto_candidate(
        &mut storage_rev,
        Some(r_a.new_pareto_root()),
        ct_hardened.clone(),
    )
    .expect("rev 2");
    assert_eq!(r_b.frontier_blob_blake3(), r5.frontier_blob_blake3());
    assert_eq!(r_b.new_pareto_root(), r5.new_pareto_root());
    assert_eq!(pareto_frontier_key(&spec, isa), *r5.frontier_key());
}

#[test]
fn tier2_equiv_edges_and_early_cutoff_dep_mask() {
    let mut storage = InMemorySlotStorage::new();
    let spec_lhs = digest_of_label("spec:sha256_ref");
    let spec_rhs = digest_of_label("spec:sha256_unrolled_4x");
    let proof = store_proof_blob(&mut storage, "lean-equiv-proof-sha256");
    let dep_cut_mask = 0b0000_1010u64;

    let rec = record_equiv_edge(
        &mut storage,
        None,
        &spec_lhs,
        &spec_rhs,
        &proof,
        dep_cut_mask,
    )
    .expect("record equiv");
    // Symmetric O(1) lookup: (lhs, rhs) and (rhs, lhs) both find the exact same record.
    let fwd = lookup_equiv_edge(&storage, Some(rec.new_equiv_root()), &spec_lhs, &spec_rhs)
        .expect("fwd lookup")
        .expect("found");
    let rev = lookup_equiv_edge(&storage, Some(rec.new_equiv_root()), &spec_rhs, &spec_lhs)
        .expect("rev lookup")
        .expect("found");
    assert_eq!(fwd, rev);
    assert_eq!(fwd.proof_blob(), &proof);
    assert_eq!(fwd.dep_cut_mask(), dep_cut_mask);

    // Zero-reproof early-cutoff predicate: W1|_{D(f)} = W2|_{D(f)} => f(W1) = f(W2).
    assert!(check_dep_cut_unaffected(0b0000_0101, dep_cut_mask));
    assert!(check_dep_cut_unaffected(0, dep_cut_mask));
    assert!(!check_dep_cut_unaffected(0b0000_0010, dep_cut_mask));
    assert!(!check_dep_cut_unaffected(0b0000_1000, dep_cut_mask));
}

// ---------------------------------------------------------------------------
// Tier 3: Merkle Subtree Set-Reconciliation + Hostile Tamper Fail-Closed Control
// ---------------------------------------------------------------------------

struct TamperingPeerStorage {
    inner: InMemorySlotStorage,
    tamper_digest: Blake3Hex32,
}

impl SlotStoragePort for TamperingPeerStorage {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.inner.put_contract(entry)
    }

    fn get_contract(
        &self,
        contract_id: &noble_store_core::core::ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.inner.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.inner.put_blob_verified(expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(mut bytes) = self.inner.get_blob(digest)? else {
            return Ok(None);
        };
        if digest == &self.tamper_digest {
            if let Some(last) = bytes.last_mut() {
                *last ^= 0xFF;
            }
        }
        Ok(Some(bytes))
    }

    fn read_active_slot(
        &self,
        abi_id: &noble_store_core::core::AbiId,
    ) -> Result<Option<noble_store_core::core::VerifiedImplSlot>, StoreError> {
        self.inner.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(
        &mut self,
        slot: noble_store_core::core::VerifiedImplSlot,
    ) -> Result<(), StoreError> {
        self.inner.commit_slot_atomic(slot)
    }
}

#[test]
fn tier3_merkle_subtree_reconciliation_skips_unchanged_subtrees_and_rejects_tamper() {
    let mut remote = InMemorySlotStorage::new();
    let mut local = InMemorySlotStorage::new();

    // Populate 200 distinct Pareto frontiers on Remote (Gen-1).
    let isa_profile = NpkgCoreIsaProfile::X86_64Avx2;
    let mut pareto = ParetoFrontierTable::empty();
    for i in 0u32..200u32 {
        let spec = digest_of_label(&format!("fleet-spec-{i}"));
        let cand = make_cand_in_storage(
            &mut remote,
            &spec,
            isa_profile,
            &format!("npkg-{i}-v1"),
            500 + u64::from(i),
            64,
            8,
            1,
            0x01,
        );
        let _ = pareto
            .insert_candidate(&mut remote, cand)
            .expect("insert remote");
    }
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, pareto.root().cloned(), None, None),
    )
    .expect("commit remote gen1");

    // Zero-verifier reconcile MUST refuse remote ProofAdmitted candidates fail-closed (P0-1)!
    let refuse_unadmitted =
        reconcile_world_from_peer(&mut local, None, &remote, gen1.world_root_blake3())
            .expect_err("zero-verifier reconcile must refuse remote ProofAdmitted");
    assert!(refuse_unadmitted
        .to_string()
        .contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE));
    assert_eq!(local.blob_count(), 0);

    // Initial full sync into empty Local with live consumer-owned NpkgV3Admitted re-admission.
    let sync1 = reconcile_world_from_peer_admitting(
        &mut local,
        None,
        &remote,
        gen1.world_root_blake3(),
        try_admit_real_npkg_v3,
    )
    .expect("initial admitting sync");
    assert_eq!(sync1.new_world_root(), gen1.world_root_blake3());
    assert_eq!(sync1.new_world_snapshot(), &gen1);
    assert_eq!(sync1.new_generation(), 1);
    assert!(sync1.blobs_transferred() > 600);

    // Idempotent re-sync transfers ZERO blobs and skips the root immediately.
    let sync_noop = reconcile_world_from_peer(
        &mut local,
        Some(gen1.world_root_blake3()),
        &remote,
        gen1.world_root_blake3(),
    )
    .expect("noop sync");
    assert_eq!(sync_noop.blobs_transferred(), 0);
    assert_eq!(sync_noop.subtrees_skipped(), 1);

    // Remote advances to Gen-2 by updating ONLY 1 spec out of 200 + adding 1 equiv edge!
    let hot_spec = digest_of_label("fleet-spec-42");
    let hot_cand_v2 = make_cand_in_storage(
        &mut remote,
        &hot_spec,
        isa_profile,
        "npkg-42-v2",
        180,
        32,
        4,
        1,
        0x01,
    );
    let _ = pareto
        .insert_candidate(&mut remote, hot_cand_v2.clone())
        .expect("upgrade spec 42");
    let equiv_proof = store_proof_blob(&mut remote, "proof-equiv-42");
    let equiv = record_equiv_edge(
        &mut remote,
        None,
        &hot_spec,
        &digest_of_label("fleet-spec-42-alt"),
        &equiv_proof,
        0b1000,
    )
    .expect("equiv 42");
    let gen2_input = WorldRootCommitInput::next_from(
        &gen1,
        None,
        pareto.root().cloned(),
        Some(equiv.new_equiv_root().clone()),
        None,
    )
    .expect("gen2 input");
    let gen2 = commit_world_root(&mut remote, gen2_input).expect("commit remote gen2");

    // Verify diff_hamt_roots descends ONLY the modified path and skips > 10 unchanged subtrees!
    let diff = diff_hamt_roots(
        &local,
        gen1.pareto_egraph_root(),
        &remote,
        gen2.pareto_egraph_root(),
    )
    .expect("diff hamt");
    assert!(
        diff.subtrees_skipped >= 15,
        "expected >= 15 unchanged subtrees skipped, got {}",
        diff.subtrees_skipped
    );
    assert!(
        diff.missing_blobs.len() <= 16,
        "expected O(log_16 N) missing blobs (<= 16), got {}",
        diff.missing_blobs.len()
    );

    // Incremental reconcile transfers ONLY the tiny delta + its transitive .npkg/proof payloads!
    let sync2 = reconcile_world_from_peer_admitting(
        &mut local,
        Some(gen1.world_root_blake3()),
        &remote,
        gen2.world_root_blake3(),
        try_admit_real_npkg_v3,
    )
    .expect("incremental admitting sync");
    assert_eq!(sync2.new_world_root(), gen2.world_root_blake3());
    assert_eq!(sync2.new_world_snapshot(), &gen2);
    assert_eq!(sync2.new_generation(), 2);
    assert!(sync2.subtrees_skipped() >= 15);
    assert!(
        sync2.blobs_transferred() <= 24,
        "expected <= 24 delta blobs, got {}",
        sync2.blobs_transferred()
    );
    // Transitive .npkg v3 + proof blobs for hot_cand_v2 and equiv edge MUST be present locally!
    assert!(local
        .get_blob(hot_cand_v2.npkg_blob_blake3())
        .expect("read npkg")
        .is_some());
    assert!(local
        .get_blob(hot_cand_v2.proof_blob_blake3())
        .expect("read proof")
        .is_some());
    assert!(local
        .get_blob(&equiv_proof)
        .expect("read equiv proof")
        .is_some());

    // Local resolves the upgraded Gen-2 candidate identically to Remote!
    let local_gen2 = load_world_root(&local, sync2.new_world_root()).expect("load local gen2");
    let resolved = resolve_pareto_optimal(
        &local,
        local_gen2.pareto_egraph_root(),
        &hot_spec,
        isa_profile.as_str(),
        64,
        1,
    )
    .expect("resolve local")
    .expect("found");
    assert_eq!(&resolved, hot_cand_v2.candidate());

    // Hostile peer tamper control: flipping 1 bit in a remote blob MUST fail closed!
    let mut fresh_local = InMemorySlotStorage::new();
    let tampered_peer = TamperingPeerStorage {
        inner: remote,
        tamper_digest: equiv.edge_blob_blake3().clone(),
    };
    let tamper_err = reconcile_world_from_peer_admitting(
        &mut fresh_local,
        None,
        &tampered_peer,
        gen2.world_root_blake3(),
        try_admit_real_npkg_v3,
    )
    .expect_err("tampered peer blob must fail closed");
    assert!(
        matches!(tamper_err, StoreError::BlobDigestMismatch { .. }),
        "expected BlobDigestMismatch, got {tamper_err:?}"
    );
    // Tampered blob must NEVER have been written into fresh_local.
    assert_eq!(
        fresh_local
            .get_blob(equiv.edge_blob_blake3())
            .expect("check absent"),
        None
    );
}

// ---------------------------------------------------------------------------
// Std On-Disk E2E: ShardedDiskBlobStore + AtomicWorldRootRef + Flat Fallback + GC
// ---------------------------------------------------------------------------

#[cfg(feature = "std")]
mod sharded_disk_e2e {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use noble_store_core::core::{BlobStorePort, BundleHash};
    use noble_store_core::local_disk::{AtomicWorldRootRef, DiskBlobStore, ShardedDiskBlobStore};

    static DIR_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_test_dir(label: &str) -> PathBuf {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble_merkle_world_100x_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn sharded_disk_store_layout_flat_fallback_mvcc_rollback_and_tamper() {
        let root = temp_test_dir("sharded_mvcc");
        let blobs_dir = root.join("blobs");

        // Write a legacy flat blob via DiskBlobStore to prove backward-compatible fallback read.
        let flat_store = DiskBlobStore::open(blobs_dir.clone()).expect("open flat");
        let legacy_bytes = b"legacy-flat-cas-blob-payload".to_vec();
        let legacy_hash = flat_store.put_blob(&legacy_bytes).expect("put flat");
        assert!(flat_store.blob_path(&legacy_hash).is_file());

        // Open ShardedDiskBlobStore over the exact same blobs_dir.
        let mut sharded = ShardedDiskBlobStore::open(blobs_dir.clone()).expect("open sharded");
        let read_legacy = SlotStoragePort::get_blob(&sharded, legacy_hash.as_digest())
            .expect("fallback read")
            .expect("legacy present");
        assert_eq!(read_legacy, legacy_bytes);

        // Commit Gen-1 and Gen-2 MVCC world roots into ShardedDiskBlobStore + AtomicWorldRootRef.
        let root_ref = AtomicWorldRootRef::open(root.clone()).expect("open world_root ref");
        assert_eq!(root_ref.read_current().expect("empty ref"), None);

        let spec1 = digest_of_label("disk-spec-1");
        let (host_isa, _) = host_isa_profile();
        let c1 = make_cand_in_storage(
            &mut sharded,
            &spec1,
            host_isa,
            "disk-npkg-1",
            400,
            64,
            16,
            1,
            0x01,
        );
        let p1 = insert_pareto_candidate(&mut sharded, None, c1.clone()).expect("insert c1");
        let gen1 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(None, Some(p1.new_pareto_root().clone()), None, None),
        )
        .expect("commit disk gen1");

        // Verify exact 2-level sharded path `<root>/blobs/<ab>/<cd>/<64-hex>.blob` exists!
        let gen1_bundle_hash = BundleHash::from_digest(gen1.world_root_blake3().clone());
        let expected_sharded_path = sharded.sharded_blob_path(&gen1_bundle_hash);
        let hex = gen1.world_root_blake3().to_hex();
        assert_eq!(
            expected_sharded_path,
            blobs_dir
                .join(&hex[0..2])
                .join(&hex[2..4])
                .join(format!("{hex}.blob"))
        );
        assert!(expected_sharded_path.is_file());

        // CAS update on AtomicWorldRootRef succeeds on None -> Gen-1, rejects stale None -> Gen-2.
        root_ref.compare_and_swap(None, &gen1).expect("cas gen1");
        assert_eq!(
            root_ref.read_current().expect("read gen1"),
            Some(gen1.world_root_blake3().clone())
        );

        let c2 = make_cand_in_storage(
            &mut sharded,
            &spec1,
            host_isa,
            "disk-npkg-2",
            200,
            32,
            12,
            1,
            0x01,
        );
        let p2 = insert_pareto_candidate(&mut sharded, Some(p1.new_pareto_root()), c2.clone())
            .expect("insert c2");
        let gen2 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                None,
                Some(p2.new_pareto_root().clone()),
                None,
                None,
            )
            .expect("next_from"),
        )
        .expect("commit disk gen2");

        // Stale CAS must fail closed without changing world_root.hex.
        let stale_err = root_ref
            .compare_and_swap(None, &gen2)
            .expect_err("stale cas must fail closed");
        assert!(stale_err.to_string().contains("E_WORLD_ROOT_CAS_MISMATCH"));
        root_ref
            .compare_and_swap(Some(gen1.world_root_blake3()), &gen2)
            .expect("valid cas gen2");
        assert_eq!(
            root_ref.read_current().expect("read gen2"),
            Some(gen2.world_root_blake3().clone())
        );

        // Instant MVCC rollback back to Gen-1, then Merkle mark-and-sweep GC sweeps Gen-2 + legacy!
        root_ref.rollback_to(&gen1).expect("rollback to gen1");
        assert_eq!(
            root_ref.read_current().expect("after rollback"),
            Some(gen1.world_root_blake3().clone())
        );

        let mut reachable_gen1 = BTreeSet::new();
        world_collect_reachable(&sharded, gen1.world_root_blake3(), &mut reachable_gen1)
            .expect("collect gen1 reachable");
        assert!(reachable_gen1.contains(c1.npkg_blob_blake3()));
        assert!(reachable_gen1.contains(c1.proof_blob_blake3()));
        assert!(!reachable_gen1.contains(c2.npkg_blob_blake3()));
        let gc = sharded
            .gc_unreachable_blobs(&reachable_gen1)
            .expect("gc unreachable");
        assert!(
            gc.deleted_blobs >= 4,
            "expected Gen-2 + payloads + legacy swept"
        );
        assert!(
            gc.retained_blobs >= 5,
            "expected Gen-1 world + HAMT + frontier + npkg + proof retained"
        );

        // Gen-1 and its transitive .npkg v3 + proof payloads remain 100% readable after GC.
        assert!(SlotStoragePort::get_blob(&sharded, c1.npkg_blob_blake3())
            .expect("npkg retained")
            .is_some());
        assert!(SlotStoragePort::get_blob(&sharded, c1.proof_blob_blake3())
            .expect("proof retained")
            .is_some());
        let reloaded = load_world_root(&sharded, gen1.world_root_blake3()).expect("reload gen1");
        let resolved = resolve_pareto_optimal(
            &sharded,
            reloaded.pareto_egraph_root(),
            &spec1,
            host_isa.as_str(),
            64,
            1,
        )
        .expect("resolve gen1")
        .expect("found c1");
        assert_eq!(&resolved, c1.candidate());

        // On-disk tamper control: corrupt 1 byte in Gen-1 sharded blob -> fail-closed!
        let mut raw = fs::read(&expected_sharded_path).expect("read sharded file");
        raw[0] ^= 0xFF;
        fs::write(&expected_sharded_path, &raw).expect("corrupt sharded file");
        let err = load_world_root(&sharded, gen1.world_root_blake3())
            .expect_err("corrupted on-disk blob must fail closed");
        assert!(
            matches!(err, StoreError::BlobDigestMismatch { .. }),
            "expected BlobDigestMismatch, got {err:?}"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn sharded_disk_rejects_symlink_world_root_ref() {
        use std::os::unix::fs::symlink;

        let root = temp_test_dir("symlink_reject");
        let decoy = root.join("decoy.hex");
        fs::write(&decoy, format!("{}\n", digest_of_label("decoy").to_hex())).expect("write decoy");
        symlink(&decoy, root.join("world_root.hex")).expect("create symlink");

        let err = AtomicWorldRootRef::open(root.clone())
            .expect_err("symlink world_root.hex must fail closed");
        assert!(err.to_string().contains("symlink"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn gc_preserves_all_transitive_payloads_and_cas_rejects_concurrent_race() {
        let root = temp_test_dir("gc_transitive_and_cas");
        let blobs_dir = root.join("blobs");
        let mut sharded = ShardedDiskBlobStore::open(blobs_dir).expect("open sharded");
        let root_ref = AtomicWorldRootRef::open(root.clone()).expect("open world_root ref");

        // Build full Gen-1 world containing SpecNfd1+NFD1+proof, Pareto+.npkg+proof, EquivEdge+proof,
        // and vein_promotions_blob, plus an unreferenced orphan blob.
        let stmt = StoreWorldStmt::SetConst { dst: 0, imm: 77 };
        let arena = FlatDagArena::from_store_world_stmt(&stmt).expect("arena");
        let nfd1_proof = store_proof_blob(&mut sharded, "nfd1-gc-proof");
        let spec_idx =
            index_flat_dag_subgraphs(&mut sharded, None, &arena, &nfd1_proof).expect("index nfd1");

        let spec_a = digest_of_label("gc-spec-a");
        let spec_b = digest_of_label("gc-spec-b");
        let cand = make_cand_in_storage(
            &mut sharded,
            &spec_a,
            NpkgCoreIsaProfile::X86_64Avx2,
            "gc-npkg-a",
            150,
            32,
            16,
            2,
            0x01,
        );
        let p_rec = insert_pareto_candidate(&mut sharded, None, cand.clone()).expect("pareto");
        let equiv_proof = store_proof_blob(&mut sharded, "equiv-gc-proof");
        let e_rec = record_equiv_edge(&mut sharded, None, &spec_a, &spec_b, &equiv_proof, 0x04)
            .expect("equiv");
        let vein_blob = store_blob(&mut sharded, b"vein-promotions-payload");
        let orphan_blob = store_blob(&mut sharded, b"truly-unreachable-orphan-blob");

        let gen1 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_blob.clone()),
            ),
        )
        .expect("commit gen1");
        root_ref.compare_and_swap(None, &gen1).expect("cas gen1");

        let mut reachable = BTreeSet::new();
        world_collect_reachable(&sharded, gen1.world_root_blake3(), &mut reachable)
            .expect("collect reachable");
        let gc = sharded.gc_unreachable_blobs(&reachable).expect("gc");
        assert_eq!(
            gc.deleted_blobs, 1,
            "only the 1 orphan blob should be swept"
        );
        assert!(SlotStoragePort::get_blob(&sharded, &orphan_blob)
            .expect("check orphan")
            .is_none());
        for live in [
            spec_idx.nfd1_blob_blake3(),
            spec_idx.spec_node_blob_blake3(),
            &nfd1_proof,
            cand.npkg_blob_blake3(),
            cand.proof_blob_blake3(),
            &equiv_proof,
            &vein_blob,
        ] {
            assert!(
                SlotStoragePort::get_blob(&sharded, live)
                    .expect("check live")
                    .is_some(),
                "live transitive payload {} must survive GC",
                live.to_hex()
            );
        }

        // Concurrent CAS race: two threads try to swap from Gen-1 -> Gen-2a / Gen-2b;
        // strictly ONE succeeds and the other fails closed with E_WORLD_ROOT_CAS_MISMATCH!
        let gen2a = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_blob.clone()),
            )
            .expect("next 2a"),
        )
        .expect("commit 2a");
        let vein_b = store_blob(&mut sharded, b"vein-promotions-payload-b");
        let gen2b = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_b),
            )
            .expect("next 2b"),
        )
        .expect("commit 2b");

        let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
        let ref_t1 = root_ref.clone();
        let ref_t2 = root_ref.clone();
        let exp1 = gen1.world_root_blake3().clone();
        let exp2 = gen1.world_root_blake3().clone();
        let b1 = std::sync::Arc::clone(&barrier);
        let b2 = std::sync::Arc::clone(&barrier);
        let g2a = gen2a.clone();
        let g2b = gen2b.clone();
        let t1 = std::thread::spawn(move || {
            b1.wait();
            ref_t1.compare_and_swap(Some(&exp1), &g2a)
        });
        let t2 = std::thread::spawn(move || {
            b2.wait();
            ref_t2.compare_and_swap(Some(&exp2), &g2b)
        });
        let r1 = t1.join().expect("t1 join");
        let r2 = t2.join().expect("t2 join");
        assert!(
            r1.is_ok() ^ r2.is_ok(),
            "exactly one concurrent CAS must succeed: r1={r1:?}, r2={r2:?}"
        );
        let err = if let Err(e) = r1 { e } else { r2.unwrap_err() };
        assert!(err.to_string().contains("E_WORLD_ROOT_CAS_MISMATCH"));

        let _ = fs::remove_dir_all(&root);
    }
}

// ---------------------------------------------------------------------------
// Security Audit Closure Regression Tests (P0-1..P0-4, P1-6..P1-8, P2-A)
// ---------------------------------------------------------------------------

fn encode_raw_world_root_blob<S: SlotStoragePort>(
    storage: &mut S,
    generation: u64,
    parent: Option<&Blake3Hex32>,
    spec_root: Option<&Blake3Hex32>,
    pareto_root: Option<&Blake3Hex32>,
    equiv_root: Option<&Blake3Hex32>,
    vein_blob: Option<&Blake3Hex32>,
) -> Blake3Hex32 {
    let mut payload = Vec::new();
    payload.extend_from_slice(&generation.to_le_bytes());
    for opt in [parent, spec_root, pareto_root, equiv_root, vein_blob] {
        match opt {
            None => payload.push(0u8),
            Some(d) => {
                payload.push(1u8);
                payload.extend_from_slice(d.as_bytes());
            }
        }
    }
    let wire = encode_nmd1_node(WorldNodeKind::WorldRoot, &payload).expect("encode world root");
    store_blob(storage, &wire)
}

#[test]
fn p0_4_hamt_17_blob_diamond_dag_bomb_rejected_instantaneously() {
    // Variant A: 17-blob diamond DAG where each internal node lists the same child 16 times.
    let mut storage_a = InMemorySlotStorage::new();
    let leaf_key = digest_of_label("diamond-leaf-key");
    let leaf_val = store_blob(&mut storage_a, b"diamond-val");
    let mut leaf_payload = Vec::with_capacity(64);
    leaf_payload.extend_from_slice(leaf_key.as_bytes());
    leaf_payload.extend_from_slice(leaf_val.as_bytes());
    let mut cur = store_blob(
        &mut storage_a,
        &encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_payload).expect("encode leaf"),
    );
    for _ in 0..MAX_HAMT_DEPTH {
        let mut payload = Vec::with_capacity(2 + 16 * 32);
        payload.extend_from_slice(&0xFFFFu16.to_le_bytes());
        for _ in 0..16 {
            payload.extend_from_slice(cur.as_bytes());
        }
        cur = store_blob(
            &mut storage_a,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &payload).expect("encode internal"),
        );
    }
    let local = InMemorySlotStorage::new();
    let err_diff_a = diff_hamt_roots(&local, None, &storage_a, Some(&cur))
        .expect_err("17-blob duplicate-child diamond bomb must fail instantaneously");
    assert!(err_diff_a
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_BITMAP));
    let mut reach_a = BTreeSet::new();
    let err_reach_a = hamt_collect_reachable(&storage_a, &cur, &mut reach_a)
        .expect_err("reachable walk must reject duplicate-child bomb");
    assert!(err_reach_a
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_BITMAP));

    // Variant B: 2-distinct-nodes-per-level diamond DAG (no duplicate children within a single node,
    // yet 2^16 paths!). Rejected immediately on first shared node!
    let mut storage_b = InMemorySlotStorage::new();
    let val_b = store_blob(&mut storage_b, b"diamond-val-b");
    let k0 = [0u8; 32];
    let mut k1 = [0u8; 32];
    k1[31] = 1;
    let leaf0 = {
        let mut p = Vec::with_capacity(64);
        p.extend_from_slice(&k0);
        p.extend_from_slice(val_b.as_bytes());
        store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtLeaf, &p).expect("leaf0"),
        )
    };
    let leaf1 = {
        let mut p = Vec::with_capacity(64);
        p.extend_from_slice(&k1);
        p.extend_from_slice(val_b.as_bytes());
        store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtLeaf, &p).expect("leaf1"),
        )
    };
    let (mut left, mut right) = (leaf0, leaf1);
    for _ in 0..(MAX_HAMT_DEPTH - 1) {
        let mut p_left = Vec::with_capacity(66);
        p_left.extend_from_slice(&0b0011u16.to_le_bytes());
        p_left.extend_from_slice(left.as_bytes());
        p_left.extend_from_slice(right.as_bytes());
        let next_left = store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_left).expect("left"),
        );
        let mut p_right = Vec::with_capacity(66);
        p_right.extend_from_slice(&0b1100u16.to_le_bytes());
        p_right.extend_from_slice(left.as_bytes());
        p_right.extend_from_slice(right.as_bytes());
        let next_right = store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_right).expect("right"),
        );
        left = next_left;
        right = next_right;
    }
    let mut p_root = Vec::with_capacity(66);
    p_root.extend_from_slice(&0b0011u16.to_le_bytes());
    p_root.extend_from_slice(left.as_bytes());
    p_root.extend_from_slice(right.as_bytes());
    let root_b = store_blob(
        &mut storage_b,
        &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_root).expect("root_b"),
    );

    let err_diff_b = diff_hamt_roots(&local, None, &storage_b, Some(&root_b))
        .expect_err("2-node-per-level diamond DAG must fail closed instantaneously");
    assert!(err_diff_b.to_string().contains(E_MERKLE_WORLD_INVALID_PATH));
    let mut reach_b = BTreeSet::new();
    let err_reach_b = hamt_collect_reachable(&storage_b, &root_b, &mut reach_b)
        .expect_err("reachable walk must reject 2-node diamond DAG");
    assert!(err_reach_b
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
}

#[test]
fn p0_1_mvcc_u64_max_lockout_downgrade_and_diverged_rejected() {
    let mut remote = InMemorySlotStorage::new();
    let mut local = InMemorySlotStorage::new();

    // 1. u64::MAX commit-lockout world root rejected by load_world_root & reconcile.
    let bad_max = encode_raw_world_root_blob(&mut remote, u64::MAX, None, None, None, None, None);
    let err_max = load_world_root(&remote, &bad_max).expect_err("u64::MAX forbidden");
    assert!(err_max
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));
    let err_rec_max = reconcile_world_from_peer(&mut local, None, &remote, &bad_max)
        .expect_err("reconcile u64::MAX forbidden");
    assert!(err_rec_max
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // 2. Non-genesis parent=None (gen=2) and parent=Some (gen=1) rejected.
    let bad_gen2_no_parent =
        encode_raw_world_root_blob(&mut remote, 2, None, None, None, None, None);
    assert!(load_world_root(&remote, &bad_gen2_no_parent)
        .expect_err("gen 2 parent None forbidden")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));
    let dummy_parent = digest_of_label("dummy-parent");
    let bad_gen1_with_parent =
        encode_raw_world_root_blob(&mut remote, 1, Some(&dummy_parent), None, None, None, None);
    assert!(load_world_root(&remote, &bad_gen1_with_parent)
        .expect_err("gen 1 parent Some forbidden")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // 3. Valid Gen-1 -> Gen-2 chain on remote, synced to local.
    let v1 = store_blob(&mut remote, b"v1");
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, None, None, Some(v1)),
    )
    .expect("gen1");
    let v2 = store_blob(&mut remote, b"v2");
    let gen2 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&gen1, None, None, None, Some(v2)).expect("next gen2"),
    )
    .expect("gen2");
    let _ = reconcile_world_from_peer(&mut local, None, &remote, gen2.world_root_blake3())
        .expect("sync gen2");

    // 4. Byzantine downgrade (Gen-2 -> Gen-1) MUST fail closed with E_MERKLE_WORLD_MVCC_DOWNGRADE.
    let err_down = reconcile_world_from_peer(
        &mut local,
        Some(gen2.world_root_blake3()),
        &remote,
        gen1.world_root_blake3(),
    )
    .expect_err("downgrade must fail closed");
    assert!(err_down.to_string().contains(E_MERKLE_WORLD_MVCC_DOWNGRADE));

    // 5. Divergent Gen-3 branch (rooted at a different Gen-1) MUST fail closed with DIVERGED.
    let v_alt = store_blob(&mut remote, b"alt-branch-v1");
    let alt_gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, None, None, Some(v_alt)),
    )
    .expect("alt gen1");
    let alt_gen2 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&alt_gen1, None, None, None, None).expect("alt gen2"),
    )
    .expect("alt gen2");
    let alt_gen3 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&alt_gen2, None, None, None, None).expect("alt gen3"),
    )
    .expect("alt gen3");
    let err_div = reconcile_world_from_peer(
        &mut local,
        Some(gen2.world_root_blake3()),
        &remote,
        alt_gen3.world_root_blake3(),
    )
    .expect_err("diverged branch must fail closed");
    assert!(err_div.to_string().contains(E_MERKLE_WORLD_MVCC_DIVERGED));
}

struct OmittingPeerStorage {
    inner: InMemorySlotStorage,
    omit_digest: Blake3Hex32,
}

impl SlotStoragePort for OmittingPeerStorage {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.inner.put_contract(entry)
    }

    fn get_contract(
        &self,
        contract_id: &noble_store_core::core::ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.inner.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.inner.put_blob_verified(expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        if digest == &self.omit_digest {
            return Ok(None);
        }
        self.inner.get_blob(digest)
    }

    fn read_active_slot(
        &self,
        abi_id: &noble_store_core::core::AbiId,
    ) -> Result<Option<noble_store_core::core::VerifiedImplSlot>, StoreError> {
        self.inner.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(
        &mut self,
        slot: noble_store_core::core::VerifiedImplSlot,
    ) -> Result<(), StoreError> {
        self.inner.commit_slot_atomic(slot)
    }
}

#[test]
fn p0_2_p0_3_missing_leaf_or_transitive_payload_fails_closed() {
    let mut remote = InMemorySlotStorage::new();
    let spec = digest_of_label("omit-spec");
    let (host_isa, _) = host_isa_profile();
    let cand = make_cand_in_storage(&mut remote, &spec, host_isa, "omit-npkg", 100, 32, 8, 1, 0);
    let p_rec = insert_pareto_candidate(&mut remote, None, cand.clone()).expect("insert cand");
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, Some(p_rec.new_pareto_root().clone()), None, None),
    )
    .expect("commit");

    // 1. Missing frontier leaf value fails closed in both reconcile and world_collect_reachable.
    let omit_frontier = OmittingPeerStorage {
        inner: remote.clone(),
        omit_digest: p_rec.frontier_blob_blake3().clone(),
    };
    let mut local1 = InMemorySlotStorage::new();
    let err_rec_leaf =
        reconcile_world_from_peer(&mut local1, None, &omit_frontier, gen1.world_root_blake3())
            .expect_err("missing frontier leaf must fail closed");
    assert!(err_rec_leaf
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
    let mut reach1 = BTreeSet::new();
    let err_reach_leaf =
        world_collect_reachable(&omit_frontier, gen1.world_root_blake3(), &mut reach1)
            .expect_err("world_collect_reachable must fail closed on missing leaf");
    assert!(err_reach_leaf
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));

    // 2. Missing transitive .npkg v3 blob fails closed in both reconcile and world_collect_reachable.
    let omit_npkg = OmittingPeerStorage {
        inner: remote,
        omit_digest: cand.npkg_blob_blake3().clone(),
    };
    let mut local2 = InMemorySlotStorage::new();
    let err_rec_npkg =
        reconcile_world_from_peer(&mut local2, None, &omit_npkg, gen1.world_root_blake3())
            .expect_err("missing transitive npkg must fail closed");
    assert!(err_rec_npkg
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
    let mut reach2 = BTreeSet::new();
    let err_reach_npkg = world_collect_reachable(&omit_npkg, gen1.world_root_blake3(), &mut reach2)
        .expect_err("world_collect_reachable must fail closed on missing npkg");
    assert!(err_reach_npkg
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
}

#[test]
fn p1_6_hamt_depth_16_update_succeeds_and_collision_fails_closed() {
    let mut storage = InMemorySlotStorage::new();
    // Construct two keys sharing first 15 nibbles (depth 0..14) and differing at depth 15 (16th nibble).
    let k_a = Blake3Hex32::from_bytes([0u8; 32]);
    let mut bytes_b = [0u8; 32];
    bytes_b[7] = 0x01; // depth 15 nibble differs -> leaves live at depth == 16 (MAX_HAMT_DEPTH)!
    let k_b = Blake3Hex32::from_bytes(bytes_b);
    let mut bytes_c = [0u8; 32];
    bytes_c[8] = 0x01; // shares ALL 16 prefix nibbles with k_a -> depth-16 collision!
    let k_c = Blake3Hex32::from_bytes(bytes_c);

    let v1 = digest_of_label("depth16-v1");
    let v2 = digest_of_label("depth16-v2");
    let v3 = digest_of_label("depth16-v3");

    let r1 = hamt_insert(&mut storage, None, &k_a, &v1).expect("ins a");
    let r2 = hamt_insert(&mut storage, Some(&r1), &k_b, &v2).expect("ins b at depth 16");
    // Updating existing key k_a at depth == 16 MUST succeed!
    let r3 = hamt_insert(&mut storage, Some(&r2), &k_a, &v3).expect("update a at depth 16");
    assert_eq!(
        hamt_get(&storage, Some(&r3), &k_a).expect("get a"),
        Some(v3)
    );
    assert_eq!(
        hamt_get(&storage, Some(&r3), &k_b).expect("get b"),
        Some(v2)
    );

    // Inserting a colliding distinct key k_c at depth == 16 MUST fail closed!
    let err = hamt_insert(&mut storage, Some(&r3), &k_c, &v1)
        .expect_err("depth-16 collision must fail closed");
    assert!(err.to_string().contains(E_MERKLE_WORLD_MAX_DEPTH));
}

#[test]
fn p1_7_corrupt_pareto_frontiers_rejected_and_tiebreak_is_total() {
    let mut storage = InMemorySlotStorage::new();
    let spec = digest_of_label("pareto-corrupt-spec");
    let (host_isa, _) = host_isa_profile();
    let isa = host_isa.as_str();
    let key = pareto_frontier_key(&spec, isa);

    let encode_raw_frontier =
        |entries: &[(Blake3Hex32, Blake3Hex32, u64, u64, u64, u8, u64, u8)]| {
            let mut p = Vec::new();
            p.extend_from_slice(spec.as_bytes());
            p.extend_from_slice(&(isa.len() as u32).to_le_bytes());
            p.extend_from_slice(isa.as_bytes());
            p.extend_from_slice(&(entries.len() as u32).to_le_bytes());
            for (npkg, proof, steps, stack, code, ct, mask, tier) in entries {
                p.extend_from_slice(npkg.as_bytes());
                p.extend_from_slice(proof.as_bytes());
                p.extend_from_slice(&steps.to_le_bytes());
                p.extend_from_slice(&stack.to_le_bytes());
                p.extend_from_slice(&code.to_le_bytes());
                p.push(*ct);
                p.extend_from_slice(&mask.to_le_bytes());
                p.push(*tier);
            }
            encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &p).expect("encode frontier")
        };

    let (npkg1_bytes, n1, pr1) = store_real_npkg_and_proof(&mut storage, &spec, "p17-n1");
    let (npkg2_bytes, n2, pr2) = store_real_npkg_and_proof(&mut storage, &spec, "p17-n2");

    // 1. Empty frontier (count == 0) rejected.
    let empty_blob = store_blob(&mut storage, &encode_raw_frontier(&[]));
    let r_empty = hamt_insert(&mut storage, None, &key, &empty_blob).expect("ins empty");
    let err = resolve_pareto_optimal(&storage, Some(&r_empty), &spec, isa, 1024, 0)
        .expect_err("empty frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 2. Unsorted frontier rejected.
    let unsorted_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 200, 32, 100, 1, 0, 1),
            (n2.clone(), pr2.clone(), 100, 64, 200, 1, 0, 1),
        ]),
    );
    let r_unsorted = hamt_insert(&mut storage, None, &key, &unsorted_blob).expect("ins unsorted");
    let err = resolve_pareto_optimal(&storage, Some(&r_unsorted), &spec, isa, 1024, 0)
        .expect_err("unsorted frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 3. Duplicate frontier entries rejected.
    let dup_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 100, 64, 200, 1, 0, 1),
            (n1.clone(), pr1.clone(), 100, 64, 200, 1, 0, 1),
        ]),
    );
    let r_dup = hamt_insert(&mut storage, None, &key, &dup_blob).expect("ins dup");
    let err = resolve_pareto_optimal(&storage, Some(&r_dup), &spec, isa, 1024, 0)
        .expect_err("duplicate frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 4. Strictly dominated entry inside frontier blob rejected.
    let dom_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 100, 32, 100, 2, 0, 1),
            (n2.clone(), pr2.clone(), 200, 64, 200, 1, 0, 1),
        ]),
    );
    let r_dom = hamt_insert(&mut storage, None, &key, &dom_blob).expect("ins dom");
    let err = resolve_pareto_optimal(&storage, Some(&r_dom), &spec, isa, 1024, 0)
        .expect_err("dominated frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 4b. Invalid admission_tier tag (0x02) on wire rejected fail-closed.
    let bad_tier_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[(n1.clone(), pr1, 100, 32, 100, 1, 0, 2)]),
    );
    let r_bad_tier = hamt_insert(&mut storage, None, &key, &bad_tier_blob).expect("ins bad tier");
    let err = resolve_pareto_optimal(&storage, Some(&r_bad_tier), &spec, isa, 1024, 0)
        .expect_err("invalid admission_tier byte forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 5. Total tie-break determinism on equal (step, code, stack, ct, tier): smaller npkg digest wins.
    let ((lo_bytes, lo_n), (hi_bytes, _hi_n)) = if n1 < n2 {
        ((npkg1_bytes, n1), (npkg2_bytes, n2))
    } else {
        ((npkg2_bytes, n2), (npkg1_bytes, n1))
    };
    let adm_hi = admit_real_npkg_v3(&hi_bytes);
    let adm_lo = admit_real_npkg_v3(&lo_bytes);
    let cand_hi = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &adm_hi,
        &hi_bytes,
        ParetoCandidateMetrics {
            step_bound: 100,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("cand hi");
    let cand_lo = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &adm_lo,
        &lo_bytes,
        ParetoCandidateMetrics {
            step_bound: 100,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("cand lo");
    let mut tbl = ParetoFrontierTable::empty();
    let _ = tbl.insert_candidate(&mut storage, cand_hi).expect("ins hi");
    let _ = tbl.insert_candidate(&mut storage, cand_lo).expect("ins lo");
    let best = tbl
        .resolve_optimal(&storage, &spec, isa, 64, 1)
        .expect("resolve")
        .expect("found");
    assert_eq!(best.npkg_blob_blake3(), &lo_n);
}

#[test]
fn p1_8_pareto_npkg_magic_ct_bounds_and_equiv_anti_poisoning() {
    let mut storage = InMemorySlotStorage::new();
    let spec_a = digest_of_label("p18-spec-a");
    let spec_b = digest_of_label("p18-spec-b");
    let good_npkg_bytes = build_real_npkg_v3_bytes(&spec_a, "p18-good");
    let other_npkg_bytes = build_real_npkg_v3_bytes(&spec_a, "p18-other");
    let good_admitted = admit_real_npkg_v3(&good_npkg_bytes);
    let good_proof = store_proof_blob(&mut storage, "p18-proof-1");
    let good_proof_2 = store_proof_blob(&mut storage, "p18-proof-2");
    let missing_blob = digest_of_label("p18-never-stored");

    // 1. Out-of-range ct_level > 2 rejected.
    let (host_isa, _) = host_isa_profile();
    let host_isa_str = host_isa.as_str();
    let err_ct = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &good_admitted,
        &good_npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 10,
            ct_level: 3,
            dep_cut_mask: 0,
        },
    )
    .expect_err("ct_level 3 must fail");
    assert!(err_ct
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    // 2. Swapped/mismatched .npkg bytes against NpkgV3Admitted fails closed!
    let err_swap = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &good_admitted,
        &other_npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 10,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect_err("mismatched npkg bytes must fail");
    assert!(err_swap
        .to_string()
        .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));

    // 3. Missing .npkg blob in storage rejected on insert.
    let cand_missing_npkg = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &good_admitted,
        &good_npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: 10,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("valid admitted candidate");
    assert!(
        insert_pareto_candidate(&mut storage, None, cand_missing_npkg.clone())
            .expect_err("missing npkg in storage must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );

    // 4. Missing proof_table blob in storage rejected on insert (even when npkg is stored).
    let _ = store_blob(&mut storage, &good_npkg_bytes);
    assert!(
        insert_pareto_candidate(&mut storage, None, cand_missing_npkg.clone())
            .expect_err("missing proof_table in storage must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );

    // 5. Garbage blob starting with NPKG v3 magic fails Verus structural check during reachable walk!
    let mut magic_garbage = Vec::from(NPKG_V3_MAGIC);
    magic_garbage.extend_from_slice(b"FORGED_NON_STRUCTURAL_NPKG");
    let bad_npkg_hash = store_blob(&mut storage, &magic_garbage);
    let mut bad_frontier_payload = Vec::new();
    bad_frontier_payload.extend_from_slice(spec_a.as_bytes());
    bad_frontier_payload.extend_from_slice(&(host_isa_str.len() as u32).to_le_bytes());
    bad_frontier_payload.extend_from_slice(host_isa_str.as_bytes());
    bad_frontier_payload.extend_from_slice(&1u32.to_le_bytes());
    bad_frontier_payload.extend_from_slice(bad_npkg_hash.as_bytes());
    bad_frontier_payload.extend_from_slice(good_proof.as_bytes());
    bad_frontier_payload.extend_from_slice(&10u64.to_le_bytes());
    bad_frontier_payload.extend_from_slice(&0u64.to_le_bytes());
    bad_frontier_payload.extend_from_slice(&4u64.to_le_bytes());
    bad_frontier_payload.push(1u8);
    bad_frontier_payload.extend_from_slice(&0u64.to_le_bytes());
    bad_frontier_payload.push(1u8);
    let bad_frontier_wire =
        encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &bad_frontier_payload).expect("encode");
    let bad_frontier_hash = store_blob(&mut storage, &bad_frontier_wire);
    let bad_pareto_root = hamt_insert(
        &mut storage,
        None,
        &pareto_frontier_key(&spec_a, host_isa_str),
        &bad_frontier_hash,
    )
    .expect("hamt insert");
    let bad_world = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(None, Some(bad_pareto_root), None, None),
    )
    .expect("commit bad world");
    let mut reach = BTreeSet::new();
    assert!(
        world_collect_reachable(&storage, bad_world.world_root_blake3(), &mut reach)
            .expect_err("magic-only garbage npkg must fail structural check")
            .to_string()
            .contains(E_MERKLE_WORLD_INVALID_NPKG)
    );

    // 6. Structural-unadmitted candidates:
    //    - NEVER returned by resolve_pareto_optimal
    //    - NEVER dominate or evict ProofAdmitted incumbents (even with fake 1-step metrics)
    //    - Rejected by insert_pareto_candidate_unadmitted if ProofAdmitted
    let mut s_tier = InMemorySlotStorage::new();
    let (unadm_bytes, _, _) = store_real_npkg_and_proof(&mut s_tier, &spec_a, "p18-unadm");
    let (adm_bytes, _, _) =
        store_real_npkg_and_proof_with_params(&mut s_tier, &spec_a, "p18-adm", host_isa, 8, 64);
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&unadm_bytes, Vec::new(), &[])
        .expect("structural StoreCasNode");
    // Swapped bytes against StoreCasNode must fail closed.
    assert!(ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &adm_bytes,
        ParetoCandidateMetrics {
            step_bound: 1,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect_err("mismatched StoreCasNode bytes must fail")
    .to_string()
    .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));

    let unadm_cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &unadm_bytes,
        ParetoCandidateMetrics {
            step_bound: 1,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect("structural unadmitted candidate");
    assert_eq!(unadm_cand.isa_tag(), host_isa_str);
    assert_eq!(unadm_cand.code_bytes(), 4);
    assert_eq!(unadm_cand.stack_bytes(), 0);
    assert_eq!(
        unadm_cand.admission_tier(),
        ParetoAdmissionTier::StructuralUnadmitted
    );
    assert!(!unadm_cand.is_proof_admitted());

    let mut tier_tbl = ParetoFrontierTable::empty();
    let rec_unadm = tier_tbl
        .insert_candidate_unadmitted(&mut s_tier, unadm_cand.clone())
        .expect("insert unadmitted");
    assert!(!rec_unadm.is_proof_admitted());
    assert_eq!(
        tier_tbl
            .resolve_optimal(&s_tier, &spec_a, host_isa_str, u64::MAX, 0)
            .expect("resolve with only unadmitted"),
        None,
        "resolve_pareto_optimal MUST NEVER return a StructuralUnadmitted candidate"
    );

    let real_adm = admit_real_npkg_v3(&adm_bytes);
    let adm_cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &real_adm,
        &adm_bytes,
        ParetoCandidateMetrics {
            step_bound: 500,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("admitted candidate");
    assert_eq!(adm_cand.isa_tag(), host_isa_str);
    assert_eq!(adm_cand.code_bytes(), 8);
    assert_eq!(adm_cand.stack_bytes(), 64);
    assert!(!pareto_dominates(&unadm_cand, adm_cand.candidate()));

    let rec_adm = tier_tbl
        .insert_candidate(&mut s_tier, adm_cand.clone())
        .expect("insert admitted alongside fake 1-step unadmitted");
    assert!(rec_adm.admitted_to_frontier());
    assert!(rec_adm.is_proof_admitted());
    let resolved_adm = tier_tbl
        .resolve_optimal(&s_tier, &spec_a, host_isa_str, 64, 1)
        .expect("resolve")
        .expect("proof-admitted candidate must resolve");
    assert_eq!(&resolved_adm, adm_cand.candidate());

    // insert_pareto_candidate_unadmitted refuses ProofAdmitted candidates fail-closed.
    assert!(
        insert_pareto_candidate_unadmitted(&mut s_tier, None, adm_cand.into_candidate())
            .expect_err("unadmitted funnel must refuse ProofAdmitted")
            .to_string()
            .contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE)
    );

    // 7. EquivEdge rejects self-loop, missing proof, and conflicting overwrite (allows idempotent).
    assert!(
        record_equiv_edge(&mut storage, None, &spec_a, &spec_a, &good_proof, 0)
            .expect_err("self-loop must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_INVALID_CANDIDATE)
    );
    assert!(
        record_equiv_edge(&mut storage, None, &spec_a, &spec_b, &missing_blob, 0)
            .expect_err("missing equiv proof must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );
    let rec = record_equiv_edge(&mut storage, None, &spec_a, &spec_b, &good_proof, 0x05)
        .expect("record valid equiv");
    let rec_idem = record_equiv_edge(
        &mut storage,
        Some(rec.new_equiv_root()),
        &spec_b,
        &spec_a,
        &good_proof,
        0x05,
    )
    .expect("idempotent re-record must succeed");
    assert_eq!(rec_idem.new_equiv_root(), rec.new_equiv_root());
    let err_conflict = record_equiv_edge(
        &mut storage,
        Some(rec.new_equiv_root()),
        &spec_a,
        &spec_b,
        &good_proof_2,
        0x05,
    )
    .expect_err("conflicting equiv overwrite must fail closed");
    assert!(err_conflict
        .to_string()
        .contains(E_MERKLE_WORLD_EQUIV_CONFLICT));
}

#[test]
fn p2_a_hamt_leaf_path_prefix_mismatch_fails_closed() {
    let mut storage = InMemorySlotStorage::new();
    // Leaf key starts with nibble 0x0, but we place it under internal slot nibble 0x1!
    let leaf_key = Blake3Hex32::from_bytes([0x00u8; 32]);
    let leaf_val = store_blob(&mut storage, b"misplaced-val");
    let mut leaf_p = Vec::with_capacity(64);
    leaf_p.extend_from_slice(leaf_key.as_bytes());
    leaf_p.extend_from_slice(leaf_val.as_bytes());
    let leaf_hash = store_blob(
        &mut storage,
        &encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_p).expect("leaf"),
    );
    let mut root_p = Vec::with_capacity(34);
    root_p.extend_from_slice(&(1u16 << 1).to_le_bytes()); // nibble 1
    root_p.extend_from_slice(leaf_hash.as_bytes());
    let bad_root = store_blob(
        &mut storage,
        &encode_nmd1_node(WorldNodeKind::HamtInternal, &root_p).expect("internal"),
    );

    let probe_key = Blake3Hex32::from_bytes([0x10u8; 32]); // starts with nibble 1
    assert!(hamt_get(&storage, Some(&bad_root), &probe_key)
        .expect_err("hamt_get must reject misplaced leaf")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
    let mut reach = BTreeSet::new();
    assert!(hamt_collect_reachable(&storage, &bad_root, &mut reach)
        .expect_err("reachable must reject misplaced leaf")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
    let empty_local = InMemorySlotStorage::new();
    assert!(
        diff_hamt_roots(&empty_local, None, &storage, Some(&bad_root))
            .expect_err("diff must reject misplaced leaf")
            .to_string()
            .contains(E_MERKLE_WORLD_INVALID_PATH)
    );
}

#[test]
fn redteam_p0_1_wire_forgery_cross_spec_unbound_proof_and_attr_spoof_rejected() {
    let (host_isa, _) = host_isa_profile();
    let isa = host_isa.as_str();
    let spec_a = digest_of_label("redteam-spec-a");
    let spec_b = digest_of_label("redteam-spec-b");

    let build_raw_frontier_world = |storage: &mut InMemorySlotStorage,
                                    frontier_spec: &Blake3Hex32,
                                    frontier_isa: &str,
                                    npkg_digest: &Blake3Hex32,
                                    proof_digest: &Blake3Hex32,
                                    stack_bytes: u64,
                                    code_bytes: u64,
                                    tier: u8| {
        let mut p = Vec::new();
        p.extend_from_slice(frontier_spec.as_bytes());
        p.extend_from_slice(&(frontier_isa.len() as u32).to_le_bytes());
        p.extend_from_slice(frontier_isa.as_bytes());
        p.extend_from_slice(&1u32.to_le_bytes());
        p.extend_from_slice(npkg_digest.as_bytes());
        p.extend_from_slice(proof_digest.as_bytes());
        p.extend_from_slice(&100u64.to_le_bytes());
        p.extend_from_slice(&stack_bytes.to_le_bytes());
        p.extend_from_slice(&code_bytes.to_le_bytes());
        p.push(1u8);
        p.extend_from_slice(&0u64.to_le_bytes());
        p.push(tier);
        let wire = encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &p).expect("encode frontier");
        let frontier_blob = store_blob(storage, &wire);
        let key = pareto_frontier_key(frontier_spec, frontier_isa);
        let pareto_root = hamt_insert(storage, None, &key, &frontier_blob).expect("hamt insert");
        commit_world_root(
            storage,
            WorldRootCommitInput::genesis(None, Some(pareto_root), None, None),
        )
        .expect("commit world")
    };

    // Attack 1: Byzantine peer forges tier_byte = 1 on an .npkg whose NLD1 proof is bound to
    // DIFFERENT code bytes (passes structural parse, fails real Lean 4.35 code-binding!).
    {
        let fix = pareto_fixture();
        let e_machine = e_machine_for_isa(host_isa);
        let real_code = [0x90u8, 0x90, 0x90, 0xC3];
        let wrong_code = [0xCCu8, 0xCC, 0xCC, 0xCC];
        let bad_nld1 = encode_code_bound_nld1(fix, &wrong_code);
        let elf_payload = mock_elf64_for_code(e_machine, &real_code);
        let sym = NpkgV3BuildSymbol {
            name: PARETO_SYMBOL_NAME,
            exec_offset: 0,
            size_bytes: real_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: host_isa,
            spec_id: *spec_a.as_bytes(),
            target_root: PARETO_TARGET_ROOT,
            nld1_bytes: &bad_nld1,
        };
        let forged_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: *spec_a.as_bytes(),
            contract_id: *blake3::hash(b"forged-contract").as_bytes(),
            abi_id: *blake3::hash(b"forged-abi").as_bytes(),
            metadata_bytes: b"forged",
            exec_text_bytes: &real_code,
            payload_bytes: &elf_payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[sym],
        })
        .expect("build forged structural npkg");
        let parsed = verify_npkg_v3_structural_bytes(&forged_npkg).expect("structurally valid");
        let mut remote = InMemorySlotStorage::new();
        let npkg_digest = store_blob(&mut remote, &forged_npkg);
        let proof_digest = store_blob(&mut remote, parsed.proof_table_slice());
        let world = build_raw_frontier_world(
            &mut remote,
            &spec_a,
            isa,
            &npkg_digest,
            &proof_digest,
            0,
            4,
            1, // forged ProofAdmitted!
        );

        let mut local_a = InMemorySlotStorage::new();
        let err_default =
            reconcile_world_from_peer(&mut local_a, None, &remote, world.world_root_blake3())
                .expect_err("zero-verifier reconcile must reject forged ProofAdmitted");
        assert!(err_default
            .to_string()
            .contains(E_MERKLE_WORLD_UNADMITTED_CANDIDATE));
        assert_eq!(local_a.blob_count(), 0);

        let mut local_b = InMemorySlotStorage::new();
        let err_admit = reconcile_world_from_peer_admitting(
            &mut local_b,
            None,
            &remote,
            world.world_root_blake3(),
            try_admit_real_npkg_v3,
        )
        .expect_err("admitting reconcile must reject code-swapped forged ProofAdmitted");
        assert!(
            err_admit
                .to_string()
                .contains("E_NPKG_V3_CODE_BINDING_MISMATCH")
                || err_admit
                    .to_string()
                    .contains("verify_npkg_v3_and_admit failed"),
            "unexpected error: {err_admit}"
        );
        assert_eq!(local_b.blob_count(), 0);
    }

    // Attack 2: Cross-spec smuggling (frontier claims spec_a, .npkg v3 belongs to spec_b).
    {
        let mut remote = InMemorySlotStorage::new();
        let (_npkg, npkg_digest, proof_digest) =
            store_real_npkg_and_proof(&mut remote, &spec_b, "cross-spec-npkg");
        let world = build_raw_frontier_world(
            &mut remote,
            &spec_a,
            isa,
            &npkg_digest,
            &proof_digest,
            0,
            4,
            0,
        );
        let mut local = InMemorySlotStorage::new();
        let err_rec =
            reconcile_world_from_peer(&mut local, None, &remote, world.world_root_blake3())
                .expect_err("cross-spec smuggling must fail reconcile");
        assert!(err_rec
            .to_string()
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
        assert_eq!(local.blob_count(), 0);

        let mut reach = BTreeSet::new();
        let err_gc = world_collect_reachable(&remote, world.world_root_blake3(), &mut reach)
            .expect_err("cross-spec smuggling must fail GC reachability");
        assert!(err_gc
            .to_string()
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
    }

    // Attack 3: Unbound proof blob smuggling (proof_blob_blake3 != npkg.proof_table_blake3).
    {
        let mut remote = InMemorySlotStorage::new();
        let (_npkg, npkg_digest, _real_proof) =
            store_real_npkg_and_proof(&mut remote, &spec_a, "unbound-proof-npkg");
        let decoy_proof = store_proof_blob(&mut remote, "unrelated-decoy-proof");
        let world = build_raw_frontier_world(
            &mut remote,
            &spec_a,
            isa,
            &npkg_digest,
            &decoy_proof,
            0,
            4,
            0,
        );
        let mut local = InMemorySlotStorage::new();
        let err_rec =
            reconcile_world_from_peer(&mut local, None, &remote, world.world_root_blake3())
                .expect_err("unbound proof must fail reconcile");
        assert!(err_rec
            .to_string()
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
        let mut reach = BTreeSet::new();
        let err_gc = world_collect_reachable(&remote, world.world_root_blake3(), &mut reach)
            .expect_err("unbound proof must fail GC reachability");
        assert!(err_gc
            .to_string()
            .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
    }

    // Attack 4: Spoofed ISA / code_bytes / stack_bytes on wire disagreeing with .npkg v3.
    {
        let mut remote = InMemorySlotStorage::new();
        let (_npkg, npkg_digest, proof_digest) = store_real_npkg_and_proof_with_params(
            &mut remote,
            &spec_a,
            "spoof-attr",
            host_isa,
            8,
            64,
        );
        for (bad_isa, bad_stack, bad_code, label) in [
            ("x86_64-avx512vl", 64u64, 8u64, "spoofed isa"),
            (isa, 0u64, 8u64, "spoofed stack_bytes"),
            (isa, 64u64, 1u64, "spoofed code_bytes"),
        ] {
            let world = build_raw_frontier_world(
                &mut remote,
                &spec_a,
                bad_isa,
                &npkg_digest,
                &proof_digest,
                bad_stack,
                bad_code,
                0,
            );
            let mut local = InMemorySlotStorage::new();
            let err_rec =
                reconcile_world_from_peer(&mut local, None, &remote, world.world_root_blake3())
                    .expect_err(&format!("{label} must fail reconcile"));
            assert!(err_rec
                .to_string()
                .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
            let mut reach = BTreeSet::new();
            let err_gc = world_collect_reachable(&remote, world.world_root_blake3(), &mut reach)
                .expect_err(&format!("{label} must fail GC reachability"));
            assert!(err_gc
                .to_string()
                .contains(E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH));
        }
    }

    // Positive control: StructuralUnadmitted remote world syncs cleanly via reconcile_world_from_peer
    // while resolve_pareto_optimal still refuses to return StructuralUnadmitted.
    {
        let mut remote = InMemorySlotStorage::new();
        let (npkg_bytes, _, _) = store_real_npkg_and_proof_with_params(
            &mut remote,
            &spec_a,
            "unadm-sync",
            host_isa,
            8,
            32,
        );
        let cas_node =
            StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, Vec::new(), &[])
                .expect("cas node");
        let cand = ParetoCandidate::from_store_cas_node_unadmitted(
            &cas_node,
            &npkg_bytes,
            ParetoCandidateMetrics {
                step_bound: 77,
                ct_level: 1,
                dep_cut_mask: 0,
            },
        )
        .expect("unadm cand");
        let p_rec = insert_pareto_candidate_unadmitted(&mut remote, None, cand).expect("insert");
        let world = commit_world_root(
            &mut remote,
            WorldRootCommitInput::genesis(None, Some(p_rec.new_pareto_root().clone()), None, None),
        )
        .expect("commit");
        let mut local = InMemorySlotStorage::new();
        let sync = reconcile_world_from_peer(&mut local, None, &remote, world.world_root_blake3())
            .expect("StructuralUnadmitted world must reconcile cleanly");
        assert_eq!(sync.new_world_root(), world.world_root_blake3());
        assert_eq!(
            resolve_pareto_optimal(
                &local,
                sync.new_world_snapshot().pareto_egraph_root(),
                &spec_a,
                isa,
                u64::MAX,
                0,
            )
            .expect("resolve"),
            None
        );
    }
}

#[test]
fn redteam_p2_1_structural_unadmitted_cannot_exhaust_frontier_against_proof_admitted() {
    let mut storage = InMemorySlotStorage::new();
    let (host_isa, _) = host_isa_profile();
    let spec = digest_of_label("p2-1-capacity-dos-spec");
    let mut table = ParetoFrontierTable::empty();

    // Fill the frontier to MAX_PARETO_FRONTIER_ENTRIES (256) with mutually non-dominated
    // StructuralUnadmitted entries: step_bound increases (1..=256) while stack_bytes decreases!
    for i in 0..MAX_PARETO_FRONTIER_ENTRIES {
        let step_bound = (i as u64) + 1;
        let stack_bytes = ((MAX_PARETO_FRONTIER_ENTRIES - i) as u32) * 8;
        let (npkg_bytes, _, _) = store_real_npkg_and_proof_with_params(
            &mut storage,
            &spec,
            &format!("dos-unadm-{i}"),
            host_isa,
            4,
            stack_bytes,
        );
        let cas_node =
            StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, Vec::new(), &[])
                .expect("cas node");
        let cand = ParetoCandidate::from_store_cas_node_unadmitted(
            &cas_node,
            &npkg_bytes,
            ParetoCandidateMetrics {
                step_bound,
                ct_level: 1,
                dep_cut_mask: 0,
            },
        )
        .expect("unadmitted candidate");
        let rec = table
            .insert_candidate_unadmitted(&mut storage, cand)
            .expect("insert unadmitted into frontier");
        assert!(rec.admitted_to_frontier());
        assert_eq!(rec.frontier_len(), i + 1);
    }

    // A 257th StructuralUnadmitted candidate MUST fail with CapacityExceeded.
    let (extra_unadm_bytes, _, _) =
        store_real_npkg_and_proof_with_params(&mut storage, &spec, "dos-unadm-257", host_isa, 4, 0);
    let extra_cas =
        StoreCasNode::from_npkg_v3_structural_unadmitted(&extra_unadm_bytes, Vec::new(), &[])
            .expect("extra cas");
    let extra_unadm = ParetoCandidate::from_store_cas_node_unadmitted(
        &extra_cas,
        &extra_unadm_bytes,
        ParetoCandidateMetrics {
            step_bound: 999,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("extra unadm");
    let err_cap = table
        .insert_candidate_unadmitted(&mut storage, extra_unadm)
        .expect_err("257th unadmitted entry must hit capacity cap");
    assert!(matches!(
        err_cap,
        StoreError::CapacityExceeded {
            kind: "pareto_frontier",
            max: MAX_PARETO_FRONTIER_ENTRIES
        }
    ));

    // Now insert a genuine ProofAdmitted candidate with worse step/stack than ALL 256
    // StructuralUnadmitted entries (so it does NOT dominate any of them): it MUST evict a
    // StructuralUnadmitted entry deterministically, enter the frontier, and win resolution!
    let admitted_incumbent = make_cand_in_storage(
        &mut storage,
        &spec,
        host_isa,
        "legit-proof-admitted",
        10_000,
        4096,
        16,
        1,
        0,
    );
    let rec_adm = table
        .insert_candidate(&mut storage, admitted_incumbent.clone())
        .expect("ProofAdmitted candidate must evict StructuralUnadmitted and succeed");
    assert!(rec_adm.admitted_to_frontier());
    assert!(rec_adm.is_proof_admitted());
    assert_eq!(rec_adm.frontier_len(), MAX_PARETO_FRONTIER_ENTRIES);

    let resolved = table
        .resolve_optimal(&storage, &spec, host_isa.as_str(), 4096, 1)
        .expect("resolve optimal")
        .expect("ProofAdmitted candidate must win resolution");
    assert_eq!(&resolved, admitted_incumbent.candidate());
}

fn build_nfat_payload_for_pareto(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

#[test]
fn p2_3_from_npkg_v3_entry_unadmitted_supports_heterogeneous_multi_symbol_and_fat_non_host_isa() {
    let fix = pareto_fixture();
    let mut storage = InMemorySlotStorage::new();

    // 1. Multi-symbol SingleIsa container with heterogeneous stack bounds (64 vs 128) and sizes (4 vs 8).
    let sym0_code = [0x90u8, 0x90, 0x90, 0xc3];
    let sym1_code = [0x90u8, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xc3];
    let mut multi_exec = Vec::with_capacity(sym0_code.len() + sym1_code.len());
    multi_exec.extend_from_slice(&sym0_code);
    multi_exec.extend_from_slice(&sym1_code);
    let multi_elf = mock_elf64_for_code(62, &multi_exec);
    let multi_spec = Blake3Hex32::of_bytes(b"p2_3:multi:spec");
    let multi_contract = Blake3Hex32::of_bytes(b"p2_3:multi:contract");
    let multi_abi = Blake3Hex32::of_bytes(b"p2_3:multi:abi");
    let nld1_s0 = encode_code_bound_nld1(fix, &sym0_code);
    let nld1_s1 = encode_code_bound_nld1(fix, &sym1_code);
    let nld1_s0_digest = Blake3Hex32::of_bytes(&nld1_s0);
    let nld1_s1_digest = Blake3Hex32::of_bytes(&nld1_s1);
    assert_ne!(nld1_s0_digest, nld1_s1_digest);

    let multi_syms = [
        NpkgV3BuildSymbol {
            name: "sym_small",
            exec_offset: 0,
            size_bytes: sym0_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *multi_spec.as_bytes(),
            target_root: PARETO_TARGET_ROOT,
            nld1_bytes: &nld1_s0,
        },
        NpkgV3BuildSymbol {
            name: "sym_large",
            exec_offset: sym0_code.len() as u32,
            size_bytes: sym1_code.len() as u32,
            stack_bound_bytes: 128,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *multi_spec.as_bytes(),
            target_root: PARETO_TARGET_ROOT,
            nld1_bytes: &nld1_s1,
        },
    ];
    let multi_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *multi_spec.as_bytes(),
        contract_id: *multi_contract.as_bytes(),
        abi_id: *multi_abi.as_bytes(),
        metadata_bytes: b"p2-3-multi",
        exec_text_bytes: &multi_exec,
        payload_bytes: &multi_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &multi_syms,
    })
    .expect("build multi-symbol .npkg v3");
    let multi_npkg_digest = Blake3Hex32::of_bytes(&multi_npkg);
    storage
        .put_blob_verified(&multi_npkg_digest, &multi_npkg)
        .expect("put multi npkg");
    storage
        .put_blob_verified(&nld1_s0_digest, &nld1_s0)
        .expect("put nld1 s0");
    storage
        .put_blob_verified(&nld1_s1_digest, &nld1_s1)
        .expect("put nld1 s1");

    let cand_s0 = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        &multi_npkg,
        NpkgCoreIsaProfile::X86_64Baseline,
        &multi_spec,
        &multi_abi,
        &nld1_s0_digest,
        ParetoCandidateMetrics {
            step_bound: 80,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("entry 0 candidate");
    assert_eq!(cand_s0.stack_bytes(), 64);
    assert_eq!(cand_s0.code_bytes(), 4);
    assert_eq!(cand_s0.isa_tag(), "x86_64-baseline");
    assert_eq!(cand_s0.admission_tier(), ParetoAdmissionTier::StructuralUnadmitted);
    assert!(!cand_s0.is_proof_admitted());

    let cand_s1 = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        &multi_npkg,
        NpkgCoreIsaProfile::X86_64Baseline,
        &multi_spec,
        &multi_abi,
        &nld1_s1_digest,
        ParetoCandidateMetrics {
            step_bound: 40,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect("entry 1 candidate");
    assert_eq!(cand_s1.stack_bytes(), 128);
    assert_eq!(cand_s1.code_bytes(), 8);
    assert_eq!(cand_s1.admission_tier(), ParetoAdmissionTier::StructuralUnadmitted);

    let r0 = insert_pareto_candidate_unadmitted(&mut storage, None, cand_s0)
        .expect("insert multi-sym entry 0");
    let r1 = insert_pareto_candidate_unadmitted(&mut storage, Some(r0.new_pareto_root()), cand_s1)
        .expect("insert multi-sym entry 1");
    assert_eq!(r1.frontier_len(), 2);

    // 2. FatMultiIsa container with non-host ISA (Aarch64Neon + X86_64Baseline).
    let x86_code = [0x90u8, 0x90, 0x90, 0xc3];
    let a64_code = [0x1fu8, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6];
    let a64_offset = 16usize;
    let mut fat_exec = vec![0u8; a64_offset + a64_code.len()];
    fat_exec[..x86_code.len()].copy_from_slice(&x86_code);
    fat_exec[a64_offset..].copy_from_slice(&a64_code);
    let x86_elf = mock_elf64_for_code(62, &x86_code);
    let a64_elf = mock_elf64_for_code(183, &a64_code);
    let fat_payload = build_nfat_payload_for_pareto(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);
    let fat_spec = Blake3Hex32::of_bytes(b"p2_3:fat:spec");
    let fat_contract = Blake3Hex32::of_bytes(b"p2_3:fat:contract");
    let fat_abi = Blake3Hex32::of_bytes(b"p2_3:fat:abi");
    let fat_x86_nld1 = encode_code_bound_nld1(fix, &x86_code);
    let fat_a64_nld1 = encode_code_bound_nld1(fix, &a64_code);
    let fat_x86_nld1_digest = Blake3Hex32::of_bytes(&fat_x86_nld1);
    let fat_a64_nld1_digest = Blake3Hex32::of_bytes(&fat_a64_nld1);

    let fat_syms = [
        NpkgV3BuildSymbol {
            name: "fat_kernel",
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *fat_spec.as_bytes(),
            target_root: PARETO_TARGET_ROOT,
            nld1_bytes: &fat_x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: "fat_kernel",
            exec_offset: a64_offset as u32,
            size_bytes: a64_code.len() as u32,
            stack_bound_bytes: 96,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *fat_spec.as_bytes(),
            target_root: PARETO_TARGET_ROOT,
            nld1_bytes: &fat_a64_nld1,
        },
    ];
    let fat_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *fat_spec.as_bytes(),
        contract_id: *fat_contract.as_bytes(),
        abi_id: *fat_abi.as_bytes(),
        metadata_bytes: b"p2-3-fat",
        exec_text_bytes: &fat_exec,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &fat_syms,
    })
    .expect("build FatMultiIsa .npkg v3");
    let fat_npkg_digest = Blake3Hex32::of_bytes(&fat_npkg);
    storage
        .put_blob_verified(&fat_npkg_digest, &fat_npkg)
        .expect("put fat npkg");
    storage
        .put_blob_verified(&fat_a64_nld1_digest, &fat_a64_nld1)
        .expect("put fat a64 nld1");

    // Wrong ISA paired with a64 NLD1 MUST fail closed with E_MERKLE_WORLD_INVALID_NPKG.
    let mismatch_err = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        &fat_npkg,
        NpkgCoreIsaProfile::X86_64Baseline,
        &fat_spec,
        &fat_abi,
        &fat_a64_nld1_digest,
        ParetoCandidateMetrics {
            step_bound: 50,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect_err("cross-ISA mismatch must fail closed");
    assert!(mismatch_err.to_string().contains(E_MERKLE_WORLD_INVALID_NPKG));

    // Exact non-host Aarch64Neon entry succeeds cleanly on x86_64 host!
    let cand_a64 = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        &fat_npkg,
        NpkgCoreIsaProfile::Aarch64Neon,
        &fat_spec,
        &fat_abi,
        &fat_a64_nld1_digest,
        ParetoCandidateMetrics {
            step_bound: 55,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect("Aarch64Neon entry candidate");
    assert_eq!(cand_a64.isa_tag(), "aarch64-neon");
    assert_eq!(cand_a64.stack_bytes(), 96);
    assert_eq!(cand_a64.code_bytes(), a64_code.len() as u64);
    assert_eq!(cand_a64.proof_blob_blake3(), &fat_a64_nld1_digest);
    assert_eq!(cand_a64.admission_tier(), ParetoAdmissionTier::StructuralUnadmitted);

    let r2 = insert_pareto_candidate_unadmitted(&mut storage, Some(r1.new_pareto_root()), cand_a64)
        .expect("insert FatMultiIsa Aarch64Neon entry");
    assert_eq!(r2.frontier_len(), 1);

    // StructuralUnadmitted entries MUST NEVER be returned by resolve_pareto_optimal.
    assert_eq!(
        resolve_pareto_optimal(&storage, Some(r2.new_pareto_root()), &fat_spec, "aarch64-neon", 256, 0)
            .expect("resolve"),
        None
    );

    // Commit world root and confirm world_collect_reachable validates and pins all entry blobs!
    let snap = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(None, Some(r2.new_pareto_root().clone()), None, None),
    )
    .expect("commit world root");
    let mut reachable = BTreeSet::new();
    world_collect_reachable(&storage, snap.world_root_blake3(), &mut reachable)
        .expect("world_collect_reachable over entry-level Pareto candidates");
    assert!(reachable.contains(&multi_npkg_digest));
    assert!(reachable.contains(&nld1_s0_digest));
    assert!(reachable.contains(&nld1_s1_digest));
    assert!(reachable.contains(&fat_npkg_digest));
    assert!(reachable.contains(&fat_a64_nld1_digest));
    let _ = fat_x86_nld1_digest;
}
