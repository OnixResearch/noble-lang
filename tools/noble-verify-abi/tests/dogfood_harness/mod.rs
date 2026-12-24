//! Shared Lean 4.35 code-bound `.npkg` v3 test harness for `dogfood_d1..d4` native E2E suites.
//!
//! Eliminates duplicated `find_lean_tools`, `compile_and_export_lean`, `format_chunked_u8_let_tails`,
//! `mock_elf64_x86`, and `build_and_admit_x86_npkg_v3` scaffolding across all native dogfood tests.

#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use noble_store_core::bao_stream::{encode_bao_stream, BaoStreamVerifier};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::fleet_ca_store::FleetNpkgV3CaStore;
use noble_store_core::mantle_adapter::MantleStoreConfig;
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use noble_verified_cores::store_core::check_store_first_execution_admitted;
use noble_verify_abi::AdmittedStoreWorldRuntime;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

pub fn find_lean_tools() -> (PathBuf, PathBuf) {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir);
        let lean = p.join("lean");
        let exp = p.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    let path_env = std::env::var("PATH").unwrap_or_default();
    for entry in std::env::split_paths(&path_env) {
        let lean = entry.join("lean");
        let exp = entry.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    panic!("lean and leanexport must be on PATH or NOBLE_LEAN_BIN_DIR");
}

pub fn compile_and_export_lean(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> String {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    fs::write(&lean_path, src).expect("write lean module");

    let lean_dir = lean_bin.parent().expect("lean bin dir");
    let orig_path = std::env::var("PATH").unwrap_or_default();
    let combined_path = format!("{}:{orig_path}", lean_dir.display());

    let out = Command::new(lean_bin)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path)
        .output()
        .expect("spawn lean");
    assert!(
        out.status.success(),
        "lean failed for {module_name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module_name)
        .arg("--")
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path);
    for r in roots {
        cmd.arg(r);
    }
    let exp = cmd.output().expect("spawn leanexport");
    assert!(
        exp.status.success(),
        "leanexport failed for {module_name}:\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stderr)
    );
    String::from_utf8(exp.stdout).expect("leanexport utf8")
}

pub fn format_flat_u8_list(chunk: &[u8]) -> String {
    let mut s = String::with_capacity(chunk.len() * 6 + 4);
    s.push('[');
    for (i, b) in chunk.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("0x{b:02X}"));
    }
    s.push(']');
    s
}

/// Emit `List (List UInt8)` using `let`-bound tails (`<= 16` chunks of `<= 128` bytes per step)
/// so arbitrarily large native machine-code binaries elaborate in Lean 4.35 with tiny recursion
/// depth and decode cleanly via `code_binding.rs::decode_code_bytes`.
pub fn format_chunked_u8_let_tails(bytes: &[u8]) -> String {
    let chunks: Vec<&[u8]> = bytes.chunks(128).collect();
    let groups: Vec<&[&[u8]]> = chunks.chunks(16).collect();
    if groups.len() <= 1 {
        let mut out = String::from("[");
        for (ci, c) in chunks.iter().enumerate() {
            if ci > 0 {
                out.push_str(", ");
            }
            out.push_str(&format_flat_u8_list(c));
        }
        out.push(']');
        return out;
    }

    let mut out = String::with_capacity(bytes.len() * 7 + 512);
    for gi in (1..groups.len()).rev() {
        let tail_ref = if gi + 1 == groups.len() {
            "([] : List (List UInt8))".to_string()
        } else {
            format!("t{}", gi + 1)
        };
        out.push_str(&format!("  let t{gi} : List (List UInt8) :=\n    "));
        for c in groups[gi] {
            out.push_str(&format_flat_u8_list(c));
            out.push_str(" :: ");
        }
        out.push_str(&tail_ref);
        out.push('\n');
    }
    out.push_str("  ");
    for c in groups[0] {
        out.push_str(&format_flat_u8_list(c));
        out.push_str(" :: ");
    }
    out.push_str("t1");
    out
}

pub fn mock_elf64_x86(code: &[u8]) -> Vec<u8> {
    const EHDR: usize = 64;
    const PHENT: usize = 56;
    const PT_LOAD: u32 = 1;
    const PF_X: u32 = 1;
    const PF_R: u32 = 4;
    const EM_X86_64: u16 = 62;
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&(EHDR as u64).to_le_bytes());
    buf[52..54].copy_from_slice(&(EHDR as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&(PHENT as u16).to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let ro_sz = (EHDR + 2 * PHENT) as u64;
    let p0 = EHDR;
    buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = EHDR + PHENT;
    let code_sz = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

pub struct DogfoodLeanBase {
    pub tmp_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub leanexport_bin: PathBuf,
    pub checkpoint: BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
    pub meaning_pin: [u8; 32],
}

const DOGFOOD_BASE_SRC: &str = r#"
def dogfoodBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true

theorem dogfood_base_anchor_thm : dogfoodBaseAnchor [[0xC3]] = true := by rfl
"#;

const DOGFOOD_SEM_SRC: &str = r#"
def dogfoodCodeNonEmpty : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true
"#;

pub fn dogfood_expected_stmt(code_def: &str) -> OptionBNoStdExprAst {
    let app = |f: OptionBNoStdExprAst, a: OptionBNoStdExprAst| {
        OptionBNoStdExprAst::App(Box::new(f), Box::new(a))
    };
    app(
        app(
            app(
                OptionBNoStdExprAst::Const("Eq".to_string()),
                OptionBNoStdExprAst::Const("Bool".to_string()),
            ),
            app(
                OptionBNoStdExprAst::Const("dogfoodCodeNonEmpty".to_string()),
                OptionBNoStdExprAst::Const(code_def.to_string()),
            ),
        ),
        OptionBNoStdExprAst::Const("Bool.true".to_string()),
    )
}

pub fn dogfood_lean_base(prefix: &str) -> &'static DogfoodLeanBase {
    static BASE: OnceLock<DogfoodLeanBase> = OnceLock::new();
    BASE.get_or_init(|| {
        let (lean_bin, leanexport_bin) = find_lean_tools();
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-dogfood-{prefix}-lean-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("create dogfood lean tmp dir");

        let base_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &tmp_dir,
            "DogfoodBase",
            DOGFOOD_BASE_SRC,
            &["dogfoodBaseAnchor", "dogfood_base_anchor_thm"],
        );
        let limits = KernelCheckLimits {
            max_steps: 50_000_000,
            max_depth: 4096,
            max_expr_nodes: 4_000_000,
            max_decls: 100_000,
        };
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint dogfood lean base");

        let spec_src = format!(
            "import DogfoodBase\n{DOGFOOD_SEM_SRC}\ndef dogfoodCode : List (List UInt8) := []\n"
        );
        let spec_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &tmp_dir,
            "DogfoodSpec",
            &spec_src,
            &["dogfoodCodeNonEmpty", "dogfoodCode"],
        );
        let spec_nld1 = encode_delta_from_text_export(
            &spec_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode dogfood spec nld1");

        let meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &dogfood_expected_stmt("dogfoodCode"),
            "dogfoodCode",
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive dogfood meaning closure pin");

        DogfoodLeanBase {
            tmp_dir,
            lean_bin,
            leanexport_bin,
            checkpoint,
            limits,
            meaning_pin,
        }
    })
}

pub fn build_and_admit_x86_npkg_v3(
    suite_prefix: &str,
    bundle_tag: &str,
    symbols: &[(&str, Vec<u8>)],
) -> AdmittedStoreWorldRuntime {
    let base = dogfood_lean_base(suite_prefix);
    let mut exec_text = Vec::new();
    let mut sym_records: Vec<(String, u32, u32, Vec<u8>)> = Vec::new();

    for (idx, (name, code)) in symbols.iter().enumerate() {
        assert!(!code.is_empty(), "compiled symbol `{name}` must be non-empty");
        while exec_text.len() % 16 != 0 {
            exec_text.push(0x90);
        }
        let off = u32::try_from(exec_text.len()).expect("exec_offset u32");
        let len = u32::try_from(code.len()).expect("size_bytes u32");
        exec_text.extend_from_slice(code);

        let mod_name = format!("DogfoodProof_{bundle_tag}_{idx}");
        let lean_src = format!(
            "import DogfoodBase\nset_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n{DOGFOOD_SEM_SRC}\nnoncomputable def dogfoodCode : List (List UInt8) :=\n{}\n\ntheorem dogfood_thm : dogfoodCodeNonEmpty dogfoodCode = true := by rfl\n",
            format_chunked_u8_let_tails(code)
        );
        let ndjson = compile_and_export_lean(
            &base.lean_bin,
            &base.leanexport_bin,
            &base.tmp_dir,
            &mod_name,
            &lean_src,
            &["dogfood_thm"],
        );
        let nld1 = encode_delta_from_text_export(
            &ndjson,
            base.checkpoint.base_decl_names(),
            base.checkpoint.closure_blake3(),
        )
        .expect("encode dogfood symbol nld1");
        sym_records.push(((*name).to_string(), off, len, nld1));
    }

    let payload = mock_elf64_x86(&exec_text);
    let build_syms: Vec<NpkgV3BuildSymbol<'_>> = sym_records
        .iter()
        .map(|(name, off, len, nld1)| NpkgV3BuildSymbol {
            name: name.as_str(),
            exec_offset: *off,
            size_bytes: *len,
            stack_bound_bytes: 1024,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(format!("noble-dogfood-{suite_prefix}-spec/{name}").as_bytes())
                .as_bytes(),
            target_root: "dogfood_thm",
            nld1_bytes: nld1.as_slice(),
        })
        .collect();

    let raw_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(format!("noble-dogfood-{suite_prefix}/{bundle_tag}/spec").as_bytes())
            .as_bytes(),
        contract_id: *blake3::hash(
            format!("noble-dogfood-{suite_prefix}/{bundle_tag}/contract").as_bytes(),
        )
        .as_bytes(),
        abi_id: *blake3::hash(format!("noble-dogfood-{suite_prefix}/{bundle_tag}/abi").as_bytes())
            .as_bytes(),
        metadata_bytes: br#"{"schema":"noble-dogfood-npkg-v3/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .expect("build dogfood .npkg v3");

    // Store-first publication & hostile round-trip through `FleetNpkgV3CaStore` (`MantleFsStore`) +
    // canonical `#![no_std]` Bao streaming + Verus `check_store_first_execution_admitted`.
    let store_dir = base.tmp_dir.join(format!("store-{suite_prefix}-{bundle_tag}"));
    let mut fleet_store = FleetNpkgV3CaStore::open(MantleStoreConfig {
        state_dir: store_dir,
        backend: MantleStoreBackend::Snix,
        logical_prefix: "/noble/dogfood/v3".to_string(),
        trust_policy_id: "noble-store-first-dogfood-v1".to_string(),
        owner_scope: "noble-dogfood-harness".to_string(),
    })
    .expect("open dogfood FleetNpkgV3CaStore");
    let raw_digest = Blake3Hex32::of_bytes(&raw_npkg_bytes);
    let node = MantleCastoreNode {
        payload_blake3: raw_digest.clone(),
        size: u64::try_from(raw_npkg_bytes.len()).expect("npkg len u64"),
        executable: false,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, root_digest, _) = fleet_store
        .mantle_store_mut()
        .publish_castore_envelope(&node, &raw_npkg_bytes)
        .expect("publish dogfood .npkg v3 into MantleFsStore");
    let (_, fetched_npkg_bytes) = fleet_store
        .mantle_store_mut()
        .read_castore_envelope(&root_digest)
        .expect("fetch dogfood .npkg v3 from MantleFsStore");
    let digest_match = Blake3Hex32::of_bytes(&fetched_npkg_bytes) == raw_digest;
    check_store_first_execution_admitted(true, digest_match, true, false)
        .expect("Verus check_store_first_execution_admitted for dogfood .npkg v3");
    let encoded_bao = encode_bao_stream(&fetched_npkg_bytes).expect("bao encode dogfood .npkg");
    let mut bao_v = BaoStreamVerifier::new(encoded_bao.root_hash, encoded_bao.total_len)
        .expect("bao verifier init");
    for pkt in &encoded_bao.packets {
        bao_v.verify_chunk(pkt).expect("bao chunk verify");
    }
    let npkg_bytes = bao_v.finish().expect("bao finish dogfood .npkg");
    assert_eq!(npkg_bytes, raw_npkg_bytes);

    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut spec_ids = BTreeMap::new();
    let isa = NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string();
    for sym in &build_syms {
        let key = (isa.clone(), sym.name.to_string());
        stmts.insert(key.clone(), dogfood_expected_stmt("dogfoodCode"));
        spec_ids.insert(key.clone(), sym.spec_id);
        bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: "dogfoodCode".to_string(),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: base.meaning_pin,
            },
        );
    }

    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("verify dogfood structural view");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base.checkpoint,
        expected_symbol_spec_ids: Some(&spec_ids),
        limits: base.limits,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };

    // P1-2 invariant: integrity-only `dogfoodCodeNonEmpty` MUST be refused by ISA-refinement
    // `admit_and_seal_npkg_v3`, and admitted only via explicit `admit_and_seal_npkg_v3_integrity_only`.
    let refused = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &npkg_bytes,
        &auth,
        &policy,
        4 * 1024 * 1024,
    )
    .err()
    .expect("ISA-refinement admit_and_seal_npkg_v3 must reject dogfoodCodeNonEmpty");
    assert_eq!(
        refused.code,
        noble_verify_core::npkg_v3_core::E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT
    );

    let rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3_integrity_only(
        &npkg_bytes,
        &auth,
        &policy,
        4 * 1024 * 1024,
    )
    .expect("admit and seal integrity-bound compiled .nssa .npkg v3");
    assert_eq!(
        rt.semantics_class(),
        noble_verify_core::npkg_v3_core::ProofSemanticsClass::IntegrityByteBindingOnly
    );
    rt
}

/// Admits a single-symbol x86-64 `.npkg` v3 via real Lean 4.35 `NoStdLeanKernel` CIC replay
/// (`verify_npkg_v3_and_admit_integrity_only`) and returns BOTH the live OS-W^X
/// [`AdmittedStoreWorldRuntime`] (carrying its real [`IcacheFlushWitness`]) AND the proof-admitted
/// Store-Native [`noble_verify_core::store_linked::StoreCasNode`] with ZERO byte repacking!
pub fn build_and_admit_x86_npkg_v3_cas_node(
    suite_prefix: &str,
    bundle_tag: &str,
    sym_name: &str,
    code: &[u8],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    stack_bound_bytes: u32,
    deps: Vec<noble_verify_core::store_linked::StoreDepRecord>,
) -> (
    AdmittedStoreWorldRuntime,
    noble_verify_core::store_linked::StoreCasNode,
    noble_verify_core::npkg_v3_core::SealPermit,
    Vec<u8>,
) {
    let base = dogfood_lean_base(suite_prefix);
    let mod_name = format!("DogfoodCasProof_{bundle_tag}");
    let lean_src = format!(
        "import DogfoodBase\nset_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n{DOGFOOD_SEM_SRC}\nnoncomputable def dogfoodCode : List (List UInt8) :=\n{}\n\ntheorem dogfood_thm : dogfoodCodeNonEmpty dogfoodCode = true := by rfl\n",
        format_chunked_u8_let_tails(code)
    );
    let ndjson = compile_and_export_lean(
        &base.lean_bin,
        &base.leanexport_bin,
        &base.tmp_dir,
        &mod_name,
        &lean_src,
        &["dogfood_thm"],
    );
    let nld1 = encode_delta_from_text_export(
        &ndjson,
        base.checkpoint.base_decl_names(),
        base.checkpoint.closure_blake3(),
    )
    .expect("encode dogfood cas nld1");

    let payload = mock_elf64_x86(code);
    let build_syms = [NpkgV3BuildSymbol {
        name: sym_name,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code len u32"),
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: "dogfood_thm",
        nld1_bytes: &nld1,
    }];
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: br#"{"schema":"noble-dogfood-cas-npkg-v3/v1"}"#,
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .expect("build dogfood cas .npkg v3");

    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut spec_ids = BTreeMap::new();
    let key = (
        NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
        sym_name.to_string(),
    );
    stmts.insert(key.clone(), dogfood_expected_stmt("dogfoodCode"));
    spec_ids.insert(key.clone(), spec_id);
    bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: "dogfoodCode".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: base.meaning_pin,
        },
    );
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base.checkpoint,
        expected_symbol_spec_ids: Some(&spec_ids),
        limits: base.limits,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };
    let admitted = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit_integrity_only(
        &npkg_bytes,
        &auth,
        &policy,
    )
    .expect("admit dogfood cas .npkg v3");
    let seal_permit = admitted
        .mint_integrity_seal_permit()
        .expect("mint integrity SealPermit");
    let cas_node = noble_verify_core::store_linked::StoreCasNode::from_npkg_v3_integrity_admitted(
        &admitted,
        deps,
        &[0u64],
    )
    .expect("mint StoreCasNode from NpkgV3IntegrityAdmitted");
    let rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3_integrity_only(
        &npkg_bytes,
        &auth,
        &policy,
        4 * 1024 * 1024,
    )
    .expect("admit and seal OS-W^X runtime");
    (rt, cas_node, seal_permit, code.to_vec())
}
