#![forbid(unsafe_code)]
//! End-to-end tests for kernel-verified zero-reproof refinement cutoff (`ucm_verified_cutoff`).
//!
//! Mints REAL `NpkgV3Admitted` and `NpkgV3CodeBound` witnesses from live Lean 4.35 `leanexport`
//! base checkpoints and tests:
//! - Genuine zero-reproof cutoff (`leaf_v1 -> leaf_v2`, matching `spec_id`, `contract_id`,
//!   `abi_id`, `isa_profile`, `proven_peak_stack_bytes = 96 <= 128`) preserving abstract-spec
//!   callers and avoiding downstream reproofs (`caller_hash_unchanged == true`, accurate
//!   `npkg_v3_preserved`, `downstream_reproofs_avoided >= 2`).
//! - `CodeBound` tier fail-closed enforcement: NEVER sets `zero_reproof_cutoff_achieved = true`,
//!   NEVER preserves `.npkg` v3 blobs, records `unauthenticated_or_code_bound_only`.
//! - Fail-closed negative controls: wrong `spec_id`, wrong `contract_id`, wrong `abi_id`,
//!   wrong `isa_profile`, stack regression (`96 > 64`), mismatched `.npkg` bytes, missing or
//!   spec-mismatched `old_dag_root` in snapshot, unknown/self/non-caller `AbstractSpecCallEdge`,
//!   self-recursive binding skipping, ABI/ISA-mismatched abstract edge, and diamond-invalidation
//!   demotion (`leaf -> concrete_mid -> abstract_top`, `leaf -> abstract_top`).
//! - MVCC lineage (`parent_snapshot`, `generation + 1`, `validate()`) on projected snapshots.
//! - Read-only eligibility planner (`plan_abstract_cutoff_eligibility`) including diamond subtraction.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::ucm_namespace::{
    add_term, NamespaceSnapshot, TermBinding, UcmPath, E_UCM_TERM_NOT_FOUND,
};
use noble_store_core::ucm_verified_cutoff::{
    apply_verified_spec_cutoff, plan_abstract_cutoff_eligibility, AbstractSpecCallEdge,
    CallerCutoffEligibility, CutoffWitnessTier, RefinementBaseline, VerifiedRefinementCutoff,
    E_UCM_CUTOFF_ABI_MISMATCH, E_UCM_CUTOFF_CONTRACT_MISMATCH, E_UCM_CUTOFF_INVALID_EDGE,
    E_UCM_CUTOFF_INVALID_WITNESS, E_UCM_CUTOFF_ISA_MISMATCH, E_UCM_CUTOFF_SPEC_MISMATCH,
    E_UCM_CUTOFF_STACK_REGRESSION, REASON_CONCRETE_BYTE_BOUND_CALLEE, REASON_STACK_BUDGET_EXCEEDED,
    REASON_TRANSITIVE_INVALIDATED_CALLEE, REASON_UNAUTHENTICATED_OR_CODE_BOUND_ONLY,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_code_bound,
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth,
    NpkgV3CodeBound,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

const CUTOFF_TARGET_ROOT: &str = "NobleCutoff.code_ok";
const CUTOFF_CODE_DEF: &str = "NobleCutoffCode";
const CUTOFF_SYMBOL_NAME: &str = "cutoff_leaf";

const CUTOFF_LEAN_BASE_SRC: &str = r#"
def cutoffSem (xs : List UInt8) : Prop := xs = xs
theorem cutoffSem_ok (xs : List UInt8) : cutoffSem xs := rfl
def cutoffAnchor : List UInt8 := [0x00, 0x01]
theorem cutoffAnchor_ok : cutoffSem cutoffAnchor := cutoffSem_ok cutoffAnchor
"#;

struct CutoffAdmitFixture {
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
    cutoff_sem_ie: u32,
    cutoff_sem_ok_ie: u32,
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
    panic!("Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR, PATH, or /nix/store");
}

fn cutoff_expected_statement() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("cutoffSem".to_string()),
        OptionBNoStdExprAst::Const(CUTOFF_CODE_DEF.to_string()),
    )
}

fn encode_code_bound_nld1(fix: &CutoffAdmitFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{CUTOFF_CODE_DEF}\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleCutoff\"}}}}\n"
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
        fix.cutoff_sem_ie
    ));
    let thm_val_ie = next_ie;
    full.push_str(&format!(
        "{{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.cutoff_sem_ok_ie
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

fn cutoff_fixture() -> &'static CutoffAdmitFixture {
    static FIX: OnceLock<CutoffAdmitFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-ucm-cutoff-lean-base-{pid}"));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create lean tmp dir");
        let lean_path = tmp_dir.join("CutoffBase.lean");
        let olean_path = tmp_dir.join("CutoffBase.olean");
        std::fs::write(&lean_path, CUTOFF_LEAN_BASE_SRC).expect("write CutoffBase.lean");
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
            .arg("CutoffBase")
            .arg("--")
            .arg("cutoffAnchor_ok")
            .arg("cutoffSem_ok")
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
                if names.get(&nm_id).map(String::as_str) == Some("cutoffAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("thm name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("cutoffAnchor_ok") {
                    anchor_thm_val = Some(thm["value"].as_u64().expect("tval") as u32);
                }
            }
        }
        let (list_u8_ty_ie, anchor_val_ie) = anchor_def.expect("cutoffAnchor def");
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        let (ofnat_lit0_ie, inst_lit0_ie) = apps[&elem0_ie];
        let (ofnat_u8_ie, _) = apps[&ofnat_lit0_ie];
        let (uint8_inst_ofnat_ie, _) = apps[&inst_lit0_ie];
        let (cutoff_sem_ok_ie, _) = apps[&anchor_thm_val.expect("cutoffAnchor_ok")];
        let cutoff_sem_ie = *consts
            .iter()
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("cutoffSem"))
            .expect("cutoffSem const ie")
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
        let mut fix = CutoffAdmitFixture {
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
            cutoff_sem_ie,
            cutoff_sem_ok_ie,
        };
        let spec_nld1 = encode_code_bound_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &cutoff_expected_statement(),
            CUTOFF_CODE_DEF,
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

fn alternate_isa_profile(host: NpkgCoreIsaProfile) -> NpkgCoreIsaProfile {
    match host {
        NpkgCoreIsaProfile::X86_64Baseline => NpkgCoreIsaProfile::X86_64Avx2,
        _ => NpkgCoreIsaProfile::X86_64Baseline,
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

fn build_real_npkg_v3(
    spec_id: &Blake3Hex32,
    contract_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    tag: &str,
    stack_bound_bytes: u32,
) -> Vec<u8> {
    let fix = cutoff_fixture();
    let (isa_profile, e_machine) = host_isa_profile();
    let code = blake3::hash(format!("code:{tag}").as_bytes()).as_bytes()[..8].to_vec();
    let nld1 = encode_code_bound_nld1(fix, &code);
    let elf_payload = mock_elf64_for_code(e_machine, &code);
    let sym = NpkgV3BuildSymbol {
        name: CUTOFF_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: CUTOFF_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build real .npkg v3 container")
}

fn admit_real_npkg_v3<'a>(npkg_bytes: &'a [u8]) -> NpkgV3Admitted<'a> {
    let fix = cutoff_fixture();
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).expect("structural parse");
    let isa_profile = view.proof_entries()[0].isa_profile();
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (isa_profile.as_str().to_string(), CUTOFF_SYMBOL_NAME.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), cutoff_expected_statement());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: CUTOFF_CODE_DEF.to_string(),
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
    verify_npkg_v3_and_admit(npkg_bytes, &auth, &policy).expect("verify_npkg_v3_and_admit")
}

fn replay_code_bound_real_npkg_v3<'a>(npkg_bytes: &'a [u8]) -> NpkgV3CodeBound<'a> {
    let fix = cutoff_fixture();
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).expect("structural parse");
    let isa_profile = view.proof_entries()[0].isa_profile();
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (isa_profile.as_str().to_string(), CUTOFF_SYMBOL_NAME.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), cutoff_expected_statement());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: CUTOFF_CODE_DEF.to_string(),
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
    verify_npkg_v3_and_replay_code_bound(npkg_bytes, &auth, &policy)
        .expect("verify_npkg_v3_and_replay_code_bound")
}

fn digest(label: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(label.as_bytes())
}

fn make_binding(
    label: &str,
    spec_id: Option<Blake3Hex32>,
    npkg_v3_blob: Option<Blake3Hex32>,
    mut callee_roots: Vec<Blake3Hex32>,
) -> TermBinding {
    callee_roots.sort();
    callee_roots.dedup();
    TermBinding {
        dag_blob: digest(&format!("blob:{label}")),
        dag_root: digest(&format!("root:{label}")),
        signature_digest: digest(&format!("sig:{label}")),
        spec_id,
        npkg_v3_blob,
        callee_roots,
        doc_summary: format!("term {label}"),
    }
}

#[test]
fn verified_cutoff_admitted_preserves_abstract_callers_and_avoids_downstream_reproofs() {
    let spec_id = digest("spec:leaf");
    let contract_id = digest("contract:leaf");
    let abi_id = digest("abi:leaf");
    let (isa_profile, _) = host_isa_profile();
    let leaf_v1_root = digest("root:leaf_v1");

    let npkg_v2 = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "leaf-v2-opt", 96);
    let admitted_v2 = admit_real_npkg_v3(&npkg_v2);
    let expected_npkg = Blake3Hex32::of_bytes(&npkg_v2);
    let expected_artifact =
        Blake3Hex32::from_bytes(*admitted_v2.view().structure().artifact_blake3());

    let baseline = RefinementBaseline {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_profile,
        peak_stack_bytes: 128,
    };
    let cutoff = VerifiedRefinementCutoff::mint_from_admitted(&baseline, &admitted_v2, &npkg_v2)
        .expect("mint verified cutoff from real NpkgV3Admitted");

    assert_eq!(cutoff.spec_id(), &spec_id);
    assert_eq!(cutoff.contract_id(), &contract_id);
    assert_eq!(cutoff.abi_id(), &abi_id);
    assert_eq!(cutoff.isa_profile(), isa_profile);
    assert_eq!(cutoff.policy_peak_stack_ceiling_bytes(), 128);
    assert_eq!(cutoff.proven_peak_stack_bytes(), 96);
    assert_eq!(cutoff.npkg_blake3(), &expected_npkg);
    assert_eq!(cutoff.artifact_blake3(), &expected_artifact);
    assert_eq!(cutoff.witness_tier(), CutoffWitnessTier::Admitted);

    // Build snapshot:
    //   leaf_v1 <- math.mid (with npkg) <- app.pipeline <- app.service
    //   leaf_v1 <- math.mid_no_npkg (without npkg: tests P3-1 npkg_v3_preserved == false!)
    let leaf_b = make_binding(
        "leaf_v1",
        Some(spec_id.clone()),
        Some(digest("npkg:leaf_v1")),
        vec![],
    );
    let mid_npkg = digest("npkg:mid");
    let mid_b = make_binding(
        "mid",
        Some(digest("spec:mid")),
        Some(mid_npkg.clone()),
        vec![leaf_v1_root.clone()],
    );
    let mid_root = mid_b.dag_root.clone();
    let mid_blob = mid_b.dag_blob.clone();

    let mid_no_npkg_b = make_binding(
        "mid_no_npkg",
        Some(digest("spec:mid_no_npkg")),
        None,
        vec![leaf_v1_root.clone()],
    );

    let pipe_npkg = digest("npkg:pipeline");
    let pipe_b = make_binding(
        "pipeline",
        Some(digest("spec:pipeline")),
        Some(pipe_npkg.clone()),
        vec![mid_root.clone()],
    );
    let pipe_root = pipe_b.dag_root.clone();

    let svc_npkg = digest("npkg:service");
    let svc_b = make_binding(
        "service",
        Some(digest("spec:service")),
        Some(svc_npkg.clone()),
        vec![pipe_root],
    );

    let snap = NamespaceSnapshot::empty();
    let snap = add_term(&snap, &UcmPath::parse("math.leaf").expect("path"), leaf_b).expect("add");
    let snap = add_term(&snap, &UcmPath::parse("math.mid").expect("path"), mid_b).expect("add");
    let snap = add_term(
        &snap,
        &UcmPath::parse("math.mid_no_npkg").expect("path"),
        mid_no_npkg_b,
    )
    .expect("add");
    let snap =
        add_term(&snap, &UcmPath::parse("app.pipeline").expect("path"), pipe_b).expect("add");
    let snap =
        add_term(&snap, &UcmPath::parse("app.service").expect("path"), svc_b).expect("add");

    let edges = [
        AbstractSpecCallEdge {
            caller_path: UcmPath::parse("math.mid").expect("path"),
            callee_spec_id: spec_id.clone(),
            callee_contract_id: contract_id.clone(),
            callee_abi_id: abi_id.clone(),
            callee_isa_profile: isa_profile,
            max_callee_stack_bytes: 128,
        },
        AbstractSpecCallEdge {
            caller_path: UcmPath::parse("math.mid_no_npkg").expect("path"),
            callee_spec_id: spec_id,
            callee_contract_id: contract_id,
            callee_abi_id: abi_id,
            callee_isa_profile: isa_profile,
            max_callee_stack_bytes: 128,
        },
    ];

    let outcome = apply_verified_spec_cutoff(&snap, &cutoff, &leaf_v1_root, &edges)
        .expect("apply verified spec cutoff");

    assert_eq!(outcome.witness_tier(), CutoffWitnessTier::Admitted);
    assert!(outcome.zero_reproof_cutoff_achieved());
    assert!(!outcome.execution_admitted());
    assert!(outcome.reproof_required_callers().is_empty());
    assert!(outcome.concrete_reproof_required_callers().is_empty());
    assert_eq!(outcome.cutoff_witness_digest(), cutoff.cutoff_witness_digest());
    assert_eq!(outcome.zero_reproof_callers().len(), 2);

    let rec_mid = &outcome.zero_reproof_callers()[0];
    assert_eq!(rec_mid.caller_path, "math.mid");
    assert!(rec_mid.caller_hash_unchanged);
    assert!(rec_mid.npkg_v3_preserved);
    assert_eq!(rec_mid.preserved_dag_root, mid_root);
    assert_eq!(rec_mid.preserved_dag_blob, mid_blob);
    assert_eq!(rec_mid.preserved_npkg_v3_blob.as_ref(), Some(&mid_npkg));
    assert_eq!(rec_mid.max_callee_stack_bytes, 128);
    assert_eq!(rec_mid.new_callee_peak_stack_bytes, 96);
    assert_eq!(rec_mid.transitive_descendants_shielded, 2);

    // P3-1: caller without npkg_v3_blob must report npkg_v3_preserved == false.
    let rec_no_npkg = &outcome.zero_reproof_callers()[1];
    assert_eq!(rec_no_npkg.caller_path, "math.mid_no_npkg");
    assert!(rec_no_npkg.caller_hash_unchanged);
    assert!(!rec_no_npkg.npkg_v3_preserved);
    assert_eq!(rec_no_npkg.preserved_npkg_v3_blob, None);

    assert_eq!(outcome.downstream_reproofs_avoided(), 2);
    assert_eq!(
        outcome.downstream_reproofs_avoided_paths(),
        &["app.pipeline".to_string(), "app.service".to_string()]
    );

    // Projected snapshot has zero mutations -> identical generation and parent_snapshot!
    let proj = outcome.projected_snapshot();
    assert_eq!(proj.generation, snap.generation);
    assert_eq!(proj.parent_snapshot, snap.parent_snapshot);
    assert_eq!(proj.terms["math.mid"].dag_root, mid_root);
    assert_eq!(proj.terms["math.mid"].npkg_v3_blob.as_ref(), Some(&mid_npkg));
    assert_eq!(
        proj.terms["app.pipeline"].npkg_v3_blob.as_ref(),
        Some(&pipe_npkg)
    );
    assert_eq!(
        proj.terms["app.service"].npkg_v3_blob.as_ref(),
        Some(&svc_npkg)
    );
}

#[test]
fn verified_cutoff_code_bound_tier_fails_closed_and_never_preserves_npkg() {
    let spec_id = digest("spec:cb");
    let contract_id = digest("contract:cb");
    let abi_id = digest("abi:cb");
    let (isa_profile, _) = host_isa_profile();

    let npkg = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "cb-v2", 64);
    let admitted = admit_real_npkg_v3(&npkg);
    let code_bound = replay_code_bound_real_npkg_v3(&npkg);

    let baseline = RefinementBaseline {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_profile,
        peak_stack_bytes: 128,
    };

    let c_adm = VerifiedRefinementCutoff::mint_from_admitted(&baseline, &admitted, &npkg)
        .expect("mint admitted");
    let c_cb = VerifiedRefinementCutoff::mint_from_code_bound(&baseline, &code_bound, &npkg)
        .expect("mint code_bound");

    assert_eq!(c_adm.witness_tier(), CutoffWitnessTier::Admitted);
    assert_eq!(c_cb.witness_tier(), CutoffWitnessTier::CodeBound);
    assert_ne!(
        c_adm.cutoff_witness_digest(),
        c_cb.cutoff_witness_digest(),
        "Admitted and CodeBound cutoffs MUST have distinct domain-separated digests"
    );

    // P0-1: CodeBound MUST fail closed in apply_verified_spec_cutoff, NEVER preserve .npkg v3,
    // and NEVER set zero_reproof_cutoff_achieved == true!
    let leaf_b = make_binding(
        "cb_leaf_v1",
        Some(spec_id.clone()),
        Some(digest("npkg:cb_leaf_v1")),
        vec![],
    );
    let leaf_root = leaf_b.dag_root.clone();
    let mid_b = make_binding(
        "cb_mid",
        Some(digest("spec:cb_mid")),
        Some(digest("npkg:cb_mid")),
        vec![leaf_root.clone()],
    );
    let mid_root = mid_b.dag_root.clone();
    let app_b = make_binding(
        "cb_app",
        Some(digest("spec:cb_app")),
        Some(digest("npkg:cb_app")),
        vec![mid_root],
    );

    let mut snap = NamespaceSnapshot::empty();
    snap = add_term(&snap, &UcmPath::parse("math.leaf").expect("path"), leaf_b).expect("add");
    snap = add_term(&snap, &UcmPath::parse("math.mid").expect("path"), mid_b).expect("add");
    snap = add_term(&snap, &UcmPath::parse("app.cb").expect("path"), app_b).expect("add");
    let snap_digest = snap.snapshot_digest().expect("snap digest");

    let edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.mid").expect("path"),
        callee_spec_id: spec_id,
        callee_contract_id: contract_id,
        callee_abi_id: abi_id,
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };

    let outcome = apply_verified_spec_cutoff(&snap, &c_cb, &leaf_root, &[edge])
        .expect("apply code_bound cutoff");

    assert_eq!(outcome.witness_tier(), CutoffWitnessTier::CodeBound);
    assert!(!outcome.zero_reproof_cutoff_achieved());
    assert!(!outcome.execution_admitted());
    assert!(outcome.zero_reproof_callers().is_empty());
    assert_eq!(outcome.downstream_reproofs_avoided(), 0);
    assert!(outcome.downstream_reproofs_avoided_paths().is_empty());
    assert_eq!(outcome.reproof_required_callers().len(), 1);
    let rec = &outcome.reproof_required_callers()[0];
    assert_eq!(rec.caller_path, "math.mid");
    assert_eq!(rec.reason, REASON_UNAUTHENTICATED_OR_CODE_BOUND_ONLY);
    assert!(rec.cleared_stale_npkg);

    let proj = outcome.projected_snapshot();
    assert_eq!(proj.terms["math.mid"].npkg_v3_blob, None);
    assert_eq!(proj.terms["app.cb"].npkg_v3_blob, None);
    // P2-1: Mutated projected_snapshot MUST advance MVCC generation and bind parent_snapshot!
    assert_eq!(proj.generation, snap.generation + 1);
    assert_eq!(proj.parent_snapshot.as_ref(), Some(&snap_digest));
    proj.validate().expect("projected snapshot MVCC valid");
}

#[test]
fn verified_cutoff_negative_controls_fail_closed() {
    let spec_id = digest("spec:neg");
    let wrong_spec = digest("spec:wrong");
    let contract_id = digest("contract:neg");
    let wrong_contract = digest("contract:wrong");
    let abi_id = digest("abi:neg");
    let wrong_abi = digest("abi:wrong");
    let (isa_profile, _) = host_isa_profile();
    let wrong_isa = alternate_isa_profile(isa_profile);

    let npkg = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "neg-v2", 96);
    let other_npkg = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "neg-other", 96);
    let admitted = admit_real_npkg_v3(&npkg);

    // 1. Wrong spec_id -> E_UCM_CUTOFF_SPEC_MISMATCH
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: wrong_spec.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted,
        &npkg,
    )
    .expect_err("wrong spec_id must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_SPEC_MISMATCH), "err={err}");

    // 2. Wrong contract_id -> E_UCM_CUTOFF_CONTRACT_MISMATCH
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: wrong_contract,
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted,
        &npkg,
    )
    .expect_err("wrong contract_id must fail closed");
    assert!(
        err.to_string().contains(E_UCM_CUTOFF_CONTRACT_MISMATCH),
        "err={err}"
    );

    // 3. P0-2: Wrong abi_id -> E_UCM_CUTOFF_ABI_MISMATCH
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: wrong_abi.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted,
        &npkg,
    )
    .expect_err("wrong abi_id must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_ABI_MISMATCH), "err={err}");

    // 4. P0-2: Wrong isa_profile -> E_UCM_CUTOFF_ISA_MISMATCH
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile: wrong_isa,
            peak_stack_bytes: 128,
        },
        &admitted,
        &npkg,
    )
    .expect_err("wrong isa_profile must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_ISA_MISMATCH), "err={err}");

    // 5. P1-1: Proven container stack (96) exceeding policy ceiling (64) -> E_UCM_CUTOFF_STACK_REGRESSION
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 64,
        },
        &admitted,
        &npkg,
    )
    .expect_err("proven stack > policy ceiling must fail closed");
    assert!(
        err.to_string().contains(E_UCM_CUTOFF_STACK_REGRESSION),
        "err={err}"
    );

    // 6. P1-1: Mismatched raw .npkg bytes against NpkgV3Admitted -> E_UCM_CUTOFF_INVALID_WITNESS
    let err = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted,
        &other_npkg,
    )
    .expect_err("mismatched npkg_bytes must fail closed");
    assert!(
        err.to_string().contains(E_UCM_CUTOFF_INVALID_WITNESS),
        "err={err}"
    );

    let valid_cutoff = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted,
        &npkg,
    )
    .expect("valid cutoff");

    // 7. P0-3: old_dag_root absent from snapshot -> E_UCM_TERM_NOT_FOUND
    let err = apply_verified_spec_cutoff(
        &NamespaceSnapshot::empty(),
        &valid_cutoff,
        &digest("root:absent"),
        &[],
    )
    .expect_err("absent old_dag_root must fail closed");
    assert!(err.to_string().contains(E_UCM_TERM_NOT_FOUND), "err={err}");

    // 8. P0-3: old_dag_root present with spec_id == None -> E_UCM_CUTOFF_SPEC_MISMATCH
    let leaf_no_spec = make_binding("leaf_nospec", None, None, vec![]);
    let leaf_no_spec_root = leaf_no_spec.dag_root.clone();
    let snap_nospec = add_term(
        &NamespaceSnapshot::empty(),
        &UcmPath::parse("math.leaf").expect("path"),
        leaf_no_spec,
    )
    .expect("add");
    let err = apply_verified_spec_cutoff(&snap_nospec, &valid_cutoff, &leaf_no_spec_root, &[])
        .expect_err("old_dag_root without spec_id must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_SPEC_MISMATCH), "err={err}");

    // 9. P0-3: old_dag_root present with wrong spec_id -> E_UCM_CUTOFF_SPEC_MISMATCH
    let leaf_wrong_spec = make_binding("leaf_wrongspec", Some(wrong_spec), None, vec![]);
    let leaf_wrong_spec_root = leaf_wrong_spec.dag_root.clone();
    let snap_wrong = add_term(
        &NamespaceSnapshot::empty(),
        &UcmPath::parse("math.leaf").expect("path"),
        leaf_wrong_spec,
    )
    .expect("add");
    let err = apply_verified_spec_cutoff(&snap_wrong, &valid_cutoff, &leaf_wrong_spec_root, &[])
        .expect_err("old_dag_root with wrong spec_id must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_SPEC_MISMATCH), "err={err}");

    // Build valid snapshot with leaf (self-recursive!), real caller, and unrelated term.
    let self_leaf_root = digest("root:self_leaf");
    let self_leaf = make_binding(
        "self_leaf",
        Some(spec_id.clone()),
        Some(digest("npkg:self_leaf")),
        vec![self_leaf_root.clone()],
    );
    let real_caller = make_binding(
        "real_caller",
        Some(digest("spec:real_caller")),
        Some(digest("npkg:real_caller")),
        vec![self_leaf_root.clone()],
    );
    let unrelated = make_binding("unrelated", Some(digest("spec:unrelated")), None, vec![]);

    let mut snap = NamespaceSnapshot::empty();
    snap = add_term(&snap, &UcmPath::parse("math.leaf").expect("path"), self_leaf).expect("add");
    snap =
        add_term(&snap, &UcmPath::parse("math.caller").expect("path"), real_caller).expect("add");
    snap = add_term(
        &snap,
        &UcmPath::parse("math.unrelated").expect("path"),
        unrelated,
    )
    .expect("add");

    // 10. Unknown caller path on AbstractSpecCallEdge -> E_UCM_CUTOFF_INVALID_EDGE
    let ghost_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("ghost.caller").expect("path"),
        callee_spec_id: spec_id.clone(),
        callee_contract_id: contract_id.clone(),
        callee_abi_id: abi_id.clone(),
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };
    let err = apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[ghost_edge])
        .expect_err("unknown caller in abstract edge must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_INVALID_EDGE), "err={err}");

    // 11. P1-2: Self-edge AbstractSpecCallEdge -> E_UCM_CUTOFF_INVALID_EDGE
    let self_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.leaf").expect("path"),
        callee_spec_id: spec_id.clone(),
        callee_contract_id: contract_id.clone(),
        callee_abi_id: abi_id.clone(),
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };
    let err = apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[self_edge])
        .expect_err("self-edge must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_INVALID_EDGE), "err={err}");

    // 12. P1-2: Non-caller AbstractSpecCallEdge -> E_UCM_CUTOFF_INVALID_EDGE
    let non_caller_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.unrelated").expect("path"),
        callee_spec_id: spec_id.clone(),
        callee_contract_id: contract_id.clone(),
        callee_abi_id: abi_id.clone(),
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };
    let err =
        apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[non_caller_edge])
            .expect_err("non-caller edge must fail closed");
    assert!(err.to_string().contains(E_UCM_CUTOFF_INVALID_EDGE), "err={err}");

    // 13. P1-2: Self-loop in snap.terms is skipped in candidate callers (only math.caller evaluated).
    let valid_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.caller").expect("path"),
        callee_spec_id: spec_id.clone(),
        callee_contract_id: contract_id.clone(),
        callee_abi_id: abi_id.clone(),
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };
    let self_skip_outcome =
        apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[valid_edge])
            .expect("self-loop binding must be skipped");
    assert!(self_skip_outcome.zero_reproof_cutoff_achieved());
    assert_eq!(self_skip_outcome.zero_reproof_callers().len(), 1);
    assert_eq!(
        self_skip_outcome.zero_reproof_callers()[0].caller_path,
        "math.caller"
    );

    // 14. P0-2: Abstract edge with mismatched abi_id or isa_profile must NOT grant zero-reproof.
    let wrong_abi_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.caller").expect("path"),
        callee_spec_id: spec_id.clone(),
        callee_contract_id: contract_id.clone(),
        callee_abi_id: wrong_abi,
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };
    let abi_miss_outcome =
        apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[wrong_abi_edge])
            .expect("mismatched abi edge fails closed to concrete");
    assert!(!abi_miss_outcome.zero_reproof_cutoff_achieved());
    assert!(abi_miss_outcome.zero_reproof_callers().is_empty());
    assert_eq!(abi_miss_outcome.concrete_reproof_required_callers().len(), 1);

    let wrong_isa_edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.caller").expect("path"),
        callee_spec_id: spec_id,
        callee_contract_id: contract_id,
        callee_abi_id: abi_id,
        callee_isa_profile: wrong_isa,
        max_callee_stack_bytes: 128,
    };
    let isa_miss_outcome =
        apply_verified_spec_cutoff(&snap, &valid_cutoff, &self_leaf_root, &[wrong_isa_edge])
            .expect("mismatched isa edge fails closed to concrete");
    assert!(!isa_miss_outcome.zero_reproof_cutoff_achieved());
    assert!(isa_miss_outcome.zero_reproof_callers().is_empty());
    assert_eq!(isa_miss_outcome.concrete_reproof_required_callers().len(), 1);
}

#[test]
fn verified_cutoff_mixed_abstract_budget_exceeded_concrete_and_diamond_fail_closed() {
    let spec_id = digest("spec:mixed");
    let contract_id = digest("contract:mixed");
    let abi_id = digest("abi:mixed");
    let (isa_profile, _) = host_isa_profile();
    let leaf_v1_root = digest("root:mixed_leaf_v1");

    let npkg_v2 = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "mixed-v2", 96);
    let admitted_v2 = admit_real_npkg_v3(&npkg_v2);
    let cutoff = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted_v2,
        &npkg_v2,
    )
    .expect("mint cutoff");

    let leaf_b = make_binding(
        "mixed_leaf_v1",
        Some(spec_id.clone()),
        Some(digest("npkg:mixed_leaf")),
        vec![],
    );
    let ok_npkg = digest("npkg:abstract_ok");
    let abstract_ok_b = make_binding(
        "abstract_ok",
        Some(digest("spec:abstract_ok")),
        Some(ok_npkg.clone()),
        vec![leaf_v1_root.clone()],
    );
    let abstract_ok_root = abstract_ok_b.dag_root.clone();

    let tight_b = make_binding(
        "abstract_tight",
        Some(digest("spec:abstract_tight")),
        Some(digest("npkg:abstract_tight")),
        vec![leaf_v1_root.clone()],
    );
    let tight_root = tight_b.dag_root.clone();

    let concrete_b = make_binding(
        "concrete_only",
        Some(digest("spec:concrete_only")),
        Some(digest("npkg:concrete_only")),
        vec![leaf_v1_root.clone()],
    );
    let concrete_root = concrete_b.dag_root.clone();

    let ok_consumer_npkg = digest("npkg:ok_consumer");
    let ok_consumer_b = make_binding(
        "ok_consumer",
        None,
        Some(ok_consumer_npkg.clone()),
        vec![abstract_ok_root.clone()],
    );
    let tight_consumer_b = make_binding(
        "tight_consumer",
        None,
        Some(digest("npkg:tight_consumer")),
        vec![tight_root],
    );
    let concrete_consumer_b = make_binding(
        "concrete_consumer",
        None,
        Some(digest("npkg:concrete_consumer")),
        vec![concrete_root.clone()],
    );
    let diamond_b = make_binding(
        "shared_diamond",
        None,
        Some(digest("npkg:shared_diamond")),
        vec![abstract_ok_root, concrete_root],
    );

    let mut snap = NamespaceSnapshot::empty();
    for (p, b) in [
        ("math.leaf", leaf_b),
        ("math.abstract_ok", abstract_ok_b),
        ("math.abstract_tight", tight_b),
        ("math.concrete_only", concrete_b),
        ("app.ok_consumer", ok_consumer_b),
        ("app.tight_consumer", tight_consumer_b),
        ("app.concrete_consumer", concrete_consumer_b),
        ("app.shared_diamond", diamond_b),
    ] {
        snap = add_term(&snap, &UcmPath::parse(p).expect("path"), b).expect("add");
    }
    let snap_digest = snap.snapshot_digest().expect("snap digest");

    let edges = [
        AbstractSpecCallEdge {
            caller_path: UcmPath::parse("math.abstract_ok").expect("path"),
            callee_spec_id: spec_id.clone(),
            callee_contract_id: contract_id.clone(),
            callee_abi_id: abi_id.clone(),
            callee_isa_profile: isa_profile,
            max_callee_stack_bytes: 128,
        },
        AbstractSpecCallEdge {
            caller_path: UcmPath::parse("math.abstract_tight").expect("path"),
            callee_spec_id: spec_id,
            callee_contract_id: contract_id,
            callee_abi_id: abi_id,
            callee_isa_profile: isa_profile,
            max_callee_stack_bytes: 64, // < 96 => MUST fail closed!
        },
    ];

    let outcome = apply_verified_spec_cutoff(&snap, &cutoff, &leaf_v1_root, &edges)
        .expect("apply mixed cutoff");

    assert_eq!(outcome.witness_tier(), CutoffWitnessTier::Admitted);
    assert!(!outcome.zero_reproof_cutoff_achieved());
    assert!(!outcome.execution_admitted());

    assert_eq!(outcome.zero_reproof_callers().len(), 1);
    assert_eq!(outcome.zero_reproof_callers()[0].caller_path, "math.abstract_ok");
    assert_eq!(
        outcome.zero_reproof_callers()[0].transitive_descendants_shielded,
        1
    );

    assert_eq!(outcome.reproof_required_callers().len(), 1);
    let tight_rec = &outcome.reproof_required_callers()[0];
    assert_eq!(tight_rec.caller_path, "math.abstract_tight");
    assert_eq!(tight_rec.reason, REASON_STACK_BUDGET_EXCEEDED);
    assert!(tight_rec.cleared_stale_npkg);
    assert_eq!(tight_rec.max_callee_stack_bytes, Some(64));
    assert_eq!(tight_rec.observed_callee_peak_stack_bytes, 96);

    assert_eq!(outcome.concrete_reproof_required_callers().len(), 1);
    let conc_rec = &outcome.concrete_reproof_required_callers()[0];
    assert_eq!(conc_rec.caller_path, "math.concrete_only");
    assert_eq!(conc_rec.reason, REASON_CONCRETE_BYTE_BOUND_CALLEE);
    assert!(conc_rec.cleared_stale_npkg);

    // Only `app.ok_consumer` is shielded; `app.shared_diamond` depends on invalidated `math.concrete_only`!
    assert_eq!(outcome.downstream_reproofs_avoided(), 1);
    assert_eq!(
        outcome.downstream_reproofs_avoided_paths(),
        &["app.ok_consumer".to_string()]
    );

    let proj = outcome.projected_snapshot();
    assert_eq!(proj.generation, snap.generation + 1);
    assert_eq!(proj.parent_snapshot.as_ref(), Some(&snap_digest));
    proj.validate().expect("projected snapshot MVCC valid");
    assert_eq!(
        proj.terms["math.abstract_ok"].npkg_v3_blob.as_ref(),
        Some(&ok_npkg)
    );
    assert_eq!(
        proj.terms["app.ok_consumer"].npkg_v3_blob.as_ref(),
        Some(&ok_consumer_npkg)
    );
    assert_eq!(proj.terms["math.abstract_tight"].npkg_v3_blob, None);
    assert_eq!(proj.terms["app.tight_consumer"].npkg_v3_blob, None);
    assert_eq!(proj.terms["math.concrete_only"].npkg_v3_blob, None);
    assert_eq!(proj.terms["app.concrete_consumer"].npkg_v3_blob, None);
    assert_eq!(proj.terms["app.shared_diamond"].npkg_v3_blob, None);
}

#[test]
fn verified_cutoff_diamond_transitively_invalidated_abstract_direct_caller_demoted() {
    // P1-3: leaf -> concrete_mid -> abstract_top -> top_consumer, AND leaf -> abstract_top!
    // abstract_top has a valid AbstractSpecCallEdge to leaf, but ALSO calls invalidated
    // concrete_mid -> abstract_top MUST be demoted OUT of zero_reproof_callers!
    let spec_id = digest("spec:diamond_p13");
    let contract_id = digest("contract:diamond_p13");
    let abi_id = digest("abi:diamond_p13");
    let (isa_profile, _) = host_isa_profile();

    let npkg_v2 = build_real_npkg_v3(&spec_id, &contract_id, &abi_id, "diamond-p13-v2", 96);
    let admitted_v2 = admit_real_npkg_v3(&npkg_v2);
    let cutoff = VerifiedRefinementCutoff::mint_from_admitted(
        &RefinementBaseline {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_profile,
            peak_stack_bytes: 128,
        },
        &admitted_v2,
        &npkg_v2,
    )
    .expect("mint cutoff");

    let leaf_b = make_binding(
        "d_leaf",
        Some(spec_id.clone()),
        Some(digest("npkg:d_leaf")),
        vec![],
    );
    let leaf_root = leaf_b.dag_root.clone();

    let concrete_mid_b = make_binding(
        "d_concrete_mid",
        Some(digest("spec:d_concrete_mid")),
        Some(digest("npkg:d_concrete_mid")),
        vec![leaf_root.clone()],
    );
    let concrete_mid_root = concrete_mid_b.dag_root.clone();

    let abstract_top_b = make_binding(
        "d_abstract_top",
        Some(digest("spec:d_abstract_top")),
        Some(digest("npkg:d_abstract_top")),
        vec![leaf_root.clone(), concrete_mid_root],
    );
    let abstract_top_root = abstract_top_b.dag_root.clone();

    let top_consumer_b = make_binding(
        "d_top_consumer",
        None,
        Some(digest("npkg:d_top_consumer")),
        vec![abstract_top_root],
    );

    let mut snap = NamespaceSnapshot::empty();
    for (p, b) in [
        ("math.leaf", leaf_b),
        ("math.concrete_mid", concrete_mid_b),
        ("math.abstract_top", abstract_top_b),
        ("app.top_consumer", top_consumer_b),
    ] {
        snap = add_term(&snap, &UcmPath::parse(p).expect("path"), b).expect("add");
    }
    let snap_digest = snap.snapshot_digest().expect("snap digest");

    let edge = AbstractSpecCallEdge {
        caller_path: UcmPath::parse("math.abstract_top").expect("path"),
        callee_spec_id: spec_id,
        callee_contract_id: contract_id,
        callee_abi_id: abi_id,
        callee_isa_profile: isa_profile,
        max_callee_stack_bytes: 128,
    };

    let outcome = apply_verified_spec_cutoff(&snap, &cutoff, &leaf_root, &[edge])
        .expect("apply diamond cutoff");

    assert!(!outcome.zero_reproof_cutoff_achieved());
    assert!(
        outcome.zero_reproof_callers().is_empty(),
        "transitively invalidated abstract_top MUST NOT appear in zero_reproof_callers"
    );
    assert_eq!(outcome.downstream_reproofs_avoided(), 0);
    assert!(outcome.downstream_reproofs_avoided_paths().is_empty());

    assert_eq!(outcome.concrete_reproof_required_callers().len(), 1);
    assert_eq!(
        outcome.concrete_reproof_required_callers()[0].caller_path,
        "math.concrete_mid"
    );

    assert_eq!(outcome.reproof_required_callers().len(), 1);
    let demoted = &outcome.reproof_required_callers()[0];
    assert_eq!(demoted.caller_path, "math.abstract_top");
    assert_eq!(demoted.reason, REASON_TRANSITIVE_INVALIDATED_CALLEE);
    assert!(demoted.cleared_stale_npkg);
    assert_eq!(demoted.max_callee_stack_bytes, Some(128));
    assert_eq!(demoted.observed_callee_peak_stack_bytes, 96);

    let proj = outcome.projected_snapshot();
    assert_eq!(proj.generation, snap.generation + 1);
    assert_eq!(proj.parent_snapshot.as_ref(), Some(&snap_digest));
    proj.validate().expect("projected snapshot MVCC valid");
    assert_eq!(proj.terms["math.concrete_mid"].npkg_v3_blob, None);
    assert_eq!(proj.terms["math.abstract_top"].npkg_v3_blob, None);
    assert_eq!(proj.terms["app.top_consumer"].npkg_v3_blob, None);
}

#[test]
fn plan_abstract_cutoff_eligibility_handles_spec_present_missing_diamond_and_not_found() {
    let leaf_spec = digest("spec:plan_leaf");
    let leaf_b = make_binding("plan_leaf", Some(leaf_spec.clone()), None, vec![]);
    let leaf_root = leaf_b.dag_root.clone();

    let elig_b = make_binding(
        "plan_elig",
        Some(digest("spec:plan_elig")),
        Some(digest("npkg:plan_elig")),
        vec![leaf_root.clone()],
    );
    let elig_root = elig_b.dag_root.clone();

    let no_spec_caller_b =
        make_binding("plan_no_spec_caller", None, None, vec![leaf_root.clone()]);
    let no_spec_root = no_spec_caller_b.dag_root.clone();

    let downstream_b = make_binding("plan_down", None, None, vec![elig_root.clone()]);
    // P2-2: Shared diamond depends on BOTH elig AND no_spec_caller -> NOT saveable!
    let shared_diamond_b = make_binding(
        "plan_shared_diamond",
        None,
        None,
        vec![elig_root, no_spec_root.clone()],
    );
    // P2-2: Direct abstract caller that ALSO depends on forced-reproof no_spec_caller -> NOT saveable!
    let elig_tainted_b = make_binding(
        "plan_elig_tainted",
        Some(digest("spec:plan_elig_tainted")),
        None,
        vec![leaf_root, no_spec_root],
    );

    let nospec_target_b = make_binding("nospec_target", None, None, vec![]);
    let nospec_target_root = nospec_target_b.dag_root.clone();
    let nospec_target_caller_b = make_binding(
        "nospec_target_caller",
        Some(digest("spec:caller_has_spec")),
        None,
        vec![nospec_target_root],
    );

    let mut snap = NamespaceSnapshot::empty();
    for (p, b) in [
        ("math.leaf", leaf_b),
        ("math.elig", elig_b),
        ("math.elig_tainted", elig_tainted_b),
        ("math.raw_caller", no_spec_caller_b),
        ("app.down", downstream_b),
        ("app.shared_diamond", shared_diamond_b),
        ("math.nospec", nospec_target_b),
        ("math.nospec_caller", nospec_target_caller_b),
    ] {
        snap = add_term(&snap, &UcmPath::parse(p).expect("path"), b).expect("add");
    }

    let plan = plan_abstract_cutoff_eligibility(
        &snap,
        &UcmPath::parse("math.leaf").expect("path"),
        Some(128),
    )
    .expect("plan with spec_id");
    assert!(!plan.execution_admitted());
    assert_eq!(plan.target_spec_id(), Some(&leaf_spec));
    assert_eq!(plan.max_callee_stack_budget(), Some(128));
    assert_eq!(plan.direct_callers().len(), 3);
    assert_eq!(plan.abstract_eligible_direct_callers(), 2);
    assert_eq!(plan.concrete_reproof_direct_callers(), 1);
    // Downstream: math.elig, math.elig_tainted, math.raw_caller, app.down, app.shared_diamond (5)
    assert_eq!(plan.transitive_downstream_callers().len(), 5);
    // P2-2: Only math.elig + app.down are saveable (2); app.shared_diamond and math.elig_tainted
    // are both reachable from forced-reproof math.raw_caller and MUST be subtracted!
    assert_eq!(plan.downstream_reproofs_saveable(), 2);
    assert_eq!(
        plan.direct_callers()[0].eligibility,
        CallerCutoffEligibility::AbstractSpecEligible
    );
    assert_eq!(
        plan.direct_callers()[2].eligibility,
        CallerCutoffEligibility::MissingCallerSpecId
    );

    let nospec_plan = plan_abstract_cutoff_eligibility(
        &snap,
        &UcmPath::parse("math.nospec").expect("path"),
        None,
    )
    .expect("plan without spec_id");
    assert_eq!(nospec_plan.target_spec_id(), None);
    assert_eq!(nospec_plan.abstract_eligible_direct_callers(), 0);
    assert_eq!(nospec_plan.concrete_reproof_direct_callers(), 1);
    assert_eq!(nospec_plan.downstream_reproofs_saveable(), 0);
    assert_eq!(
        nospec_plan.direct_callers()[0].eligibility,
        CallerCutoffEligibility::MissingTargetSpecId
    );

    let missing_err = plan_abstract_cutoff_eligibility(
        &snap,
        &UcmPath::parse("math.absent").expect("path"),
        None,
    )
    .expect_err("absent term must fail closed");
    assert!(
        missing_err.to_string().contains(E_UCM_TERM_NOT_FOUND),
        "err={missing_err}"
    );
}
