#![forbid(unsafe_code)]
//! Integration tests for:
//! - Read-only untrusted human syntax viewer (`noble view <file.nssa> --style rust|c|nssa-annotated`)
//!   (`r[NVIEW-RENDER-01]`, `r[NVIEW-TCB-01]`)
//! - Unified `noble` CLI verified workflow (`build`, `verify`, `pack`, `run`, `inspect`),
//!   4-layer content-addressed `.noble-cache/` with early cutoff & 1-bit tamper detection,
//!   and fail-closed `spec_verified` default admission (`r[NCLI-UX-01]`, `r[NCLI-CACHE-01]`,
//!   `r[NCLI-DEFAULT-01]`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ssa_ast::ast::StoreWorldStmt;
use noble_tools::stdlib_ffi_pack::reject_duplicate_json_keys;
use noble_tools::view::{
    render_nssa_file, render_nssa_view, ViewIdentityContext, ViewOptions, ViewStyle,
    E_NVIEW_INVALID_NSSA, E_NVIEW_INVALID_STYLE, NON_AUTHORITATIVE_VIEW_BANNER_PREFIX,
};
use noble_tools::workflow_cli::{
    derive_four_layer_identity, NobleCacheStore, VerificationDepth, E_NCLI_CACHE_TAMPERED,
    E_NCLI_INVALID_ARTIFACT, E_NCLI_INVALID_NSSA, E_NCLI_IO, E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
    E_NCLI_USAGE, E_NPKG_PROOF_REQUIRED, UNPKG_MAGIC,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE,
    NPKG_VERSION,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::flat_ssa_dag::{
    FlatDagArena, E_FLAT_DAG_DIGEST_MISMATCH, E_FLAT_DAG_ROOT_TYPE_MISMATCH,
};
use noble_verify_ext::recipe::alpha_rename_nssa_ident;
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use serde_json::{json, Value};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-w3-t4-cli-view-{}-{}-{}",
            label,
            std::process::id(),
            id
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

fn build_npkg_with_metadata(spec_id: [u8; 32], metadata: &[u8], exec_text: &[u8]) -> Vec<u8> {
    let symtab = make_symtab_entry("resp_reply_format", 0, exec_text.len() as u32, 64, "x86_64");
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
    let contract_id = *blake3::hash(b"w3-t4-contract-id").as_bytes();
    let abi_id = *blake3::hash(b"w3-t4-abi-id").as_bytes();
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

fn build_npkg_v3_with_metadata(
    spec_id: [u8; 32],
    metadata: &[u8],
    exec_text: &[u8],
    target_root: &str,
    nld1_bytes: &[u8],
) -> Vec<u8> {
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: *blake3::hash(b"w3-t4-contract-id").as_bytes(),
        abi_id: *blake3::hash(b"w3-t4-abi-id").as_bytes(),
        metadata_bytes: metadata,
        exec_text_bytes: exec_text,
        payload_bytes: exec_text,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "resp_reply_format",
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root,
            nld1_bytes,
        }],
    })
    .expect("build v3 npkg fixture")
}

const SYNTHETIC_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseTrue\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"BaseId\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"bvar\":0}\n",
    "{\"ie\":2,\"bvar\":1}\n",
    "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
    "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":3,\"type\":0}}\n",
    "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
    "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":3,\"type\":0}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
    "{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":7,\"value\":6}}\n"
);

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

fn bound_spec_full_ndjson(spec_id_hex: &str, exec_text_blake3: &str) -> String {
    format!(
        "{BOUND_SPEC_BASE_NDJSON}\
{{\"in\":10,\"str\":{{\"pre\":8,\"str\":\"{spec_id_hex}\"}}}}\n\
{{\"in\":11,\"str\":{{\"pre\":9,\"str\":\"{exec_text_blake3}\"}}}}\n\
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

fn synthetic_full_valid_ndjson() -> String {
    format!(
        "{SYNTHETIC_BASE_NDJSON}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"DeltaSpecThm\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":7,\"value\":8}}}}\n"
    )
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if !dir.is_dir() {
        return;
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read_dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            // `kernels/wasm/` holds WASM-dialect `iterate` fixtures, not canonical StoreWorld `.nssa`.
            if p.file_name().and_then(|s| s.to_str()) == Some("wasm") {
                continue;
            }
            collect_nssa_files(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(p);
        }
    }
}

#[test]
fn noble_view_renders_entire_admissible_nssa_corpus_deterministically() {
    let root = repo_root();
    let mut corpus_files = Vec::new();
    collect_nssa_files(&root.join("kernels"), &mut corpus_files);
    collect_nssa_files(&root.join("fixtures"), &mut corpus_files);
    assert!(
        corpus_files.len() >= 70,
        "expected >= 70 canonical .nssa corpus kernels, found {}",
        corpus_files.len()
    );

    for path in &corpus_files {
        for style in [ViewStyle::Rust, ViewStyle::C, ViewStyle::NssaAnnotated] {
            let opts = ViewOptions {
                style,
                identity: ViewIdentityContext::default(),
            };
            let first = render_nssa_file(path, &opts).unwrap_or_else(|e| {
                panic!("noble view {:?} failed on {}: {e}", style, path.display())
            });
            let second =
                render_nssa_file(path, &opts).expect("second render must succeed identically");
            assert_eq!(
                first.text,
                second.text,
                "noble view {:?} must be deterministic on {}",
                style,
                path.display()
            );
            let expected_banner = format!(
                "{NON_AUTHORITATIVE_VIEW_BANNER_PREFIX}{})",
                first.model.ssa_blake3
            );
            assert_eq!(first.banner, expected_banner);
            assert!(
                first.text.starts_with(&expected_banner),
                "rendered view of {} missing exact NON_AUTHORITATIVE_VIEW_ONLY banner",
                path.display()
            );
        }
    }

    // Verify specific corpus kernels via CLI binary (`resp_reply_format`, `kv_slot_commit`, `mem_fill_annotated`).
    for rel in [
        "kernels/nssa2/resp_reply_format.nssa",
        "kernels/nssa2/kv_slot_commit.nssa",
        "fixtures/pilot/mem_fill_annotated.nssa",
    ] {
        let full = root.join(rel);
        for style_str in ["rust", "c", "nssa-annotated"] {
            let out = Command::new(noble_bin())
                .args(["view"])
                .arg(&full)
                .args(["--style", style_str])
                .output()
                .expect("run noble view");
            assert!(
                out.status.success(),
                "noble view {rel} --style {style_str} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.starts_with(NON_AUTHORITATIVE_VIEW_BANNER_PREFIX));
        }

        let json_out = Command::new(noble_bin())
            .args(["view"])
            .arg(&full)
            .args(["--style", "rust", "--json"])
            .output()
            .expect("run noble view --json");
        assert!(json_out.status.success());
        let j: Value = serde_json::from_slice(&json_out.stdout).expect("parse view json");
        assert_eq!(j["ok"], true);
        assert_eq!(j["non_authoritative_view_only"], true);
        assert_eq!(j["authoritative_input"], false);
        assert_eq!(j["execution_admitted"], false);
        assert_eq!(j["ssa_blake3"].as_str().map(str::len), Some(64));
    }
}

#[test]
fn noble_view_renders_refinement_types_contracts_decreases_and_linear_world() {
    let annotated_src = "\
@type ByteLen = i64 { 0 <= it && it <= 4096 }
@pre readable_const 0 64
@pre writable_const 1 64
@post ret == %len
@decreases %len
fn demo_copy(buf.u8 %src, buf.u8 %dst, %len: i64) -> i64 {
  %c0 = const 0
  @inv %i <= %len
  @decreases %len - %i
  for %i in 0..%len {
    %b = buf.load.u8 %src, %i
    buf.store.u8 %dst, %i, %b
  }
  ret %len
}
";
    let rust_view = render_nssa_view(
        annotated_src,
        &ViewOptions {
            style: ViewStyle::Rust,
            identity: ViewIdentityContext::default(),
        },
    )
    .expect("render rust view");
    assert!(rust_view.text.contains("type ByteLen = i64;"));
    assert!(rust_view.text.contains("/// @pre readable_const 0 64"));
    assert!(rust_view.text.contains("/// @pre writable_const 1 64"));
    assert!(rust_view.text.contains("/// @post ret == %len"));
    assert!(rust_view.text.contains("/// @decreases %len"));
    assert!(rust_view.text.contains("world: &mut LinearWorld"));
    assert!(rust_view.text.contains("src: &[u8] /* ro */"));
    assert!(rust_view.text.contains("dst: &mut [u8] /* rw */"));
    assert!(rust_view.text.contains("// @inv %i <= %len"));
    assert!(rust_view.text.contains("// @decreases %len - %i"));
    assert!(rust_view.text.contains("for i in 0..len {"));

    let c_view = render_nssa_view(
        annotated_src,
        &ViewOptions {
            style: ViewStyle::C,
            identity: ViewIdentityContext::default(),
        },
    )
    .expect("render c view");
    assert!(c_view.text.contains("typedef int64_t ByteLen;"));
    assert!(c_view.text.contains("noble_world_t *world"));
    assert!(c_view.text.contains("const uint8_t *src /* ro */"));
    assert!(c_view.text.contains("uint8_t *dst /* rw */"));
    assert!(c_view.text.contains("/* @inv %i <= %len */"));
    assert!(c_view.text.contains("for (int64_t i = 0; i < len; ++i) {"));
}

#[test]
fn negative_rendered_rust_and_c_views_rejected_fail_closed_as_nssa_and_zero_tcb_dep() {
    let root = repo_root();
    let dir = TempDirGuard::create("view-reject");
    let kernel_path = root.join("kernels/nssa2/resp_reply_format.nssa");

    for (style, ext) in [(ViewStyle::Rust, "rs"), (ViewStyle::C, "c")] {
        let rendered = render_nssa_file(
            &kernel_path,
            &ViewOptions {
                style,
                identity: ViewIdentityContext::default(),
            },
        )
        .expect("render view");
        let view_file = dir.path().join(format!("projected.{ext}.nssa"));
        fs::write(&view_file, &rendered.text).expect("write rendered view");

        // 1. `noble build` MUST reject rendered Rust/C view fail-closed.
        let build_out = Command::new(noble_bin())
            .args(["build"])
            .arg(&view_file)
            .output()
            .expect("run noble build on rendered view");
        assert!(!build_out.status.success());
        let build_err = String::from_utf8_lossy(&build_out.stderr);
        assert!(
            build_err.contains(E_NCLI_INVALID_NSSA),
            "expected {E_NCLI_INVALID_NSSA}, got: {build_err}"
        );

        // 2. `noble check` MUST reject rendered Rust/C view fail-closed.
        let check_out = Command::new(noble_bin())
            .args(["check"])
            .arg(&view_file)
            .output()
            .expect("run noble check on rendered view");
        assert!(!check_out.status.success());

        // 3. `noble view` itself MUST reject its own rendered Rust/C output (strictly one-way!).
        let view_again = render_nssa_file(
            &view_file,
            &ViewOptions {
                style: ViewStyle::Rust,
                identity: ViewIdentityContext::default(),
            },
        );
        let err = view_again.expect_err("rendered Rust/C view must never re-parse as .nssa");
        assert_eq!(err.code, E_NVIEW_INVALID_NSSA);
    }

    // Unknown style rejected fail-closed.
    let bad_style = Command::new(noble_bin())
        .args(["view"])
        .arg(&kernel_path)
        .args(["--style", "python"])
        .output()
        .expect("run bad style");
    assert!(!bad_style.status.success());
    assert!(String::from_utf8_lossy(&bad_style.stderr).contains(E_NVIEW_INVALID_STYLE));

    // TCB firewall audit: ZERO dependency from TCB crates on `noble-tools`.
    for cargo_toml in [
        "crates/noble-pcc/Cargo.toml",
        "crates/noble-verify-core/Cargo.toml",
        "crates/noble-ssa-ast/Cargo.toml",
    ] {
        let text = fs::read_to_string(root.join(cargo_toml)).expect("read TCB Cargo.toml");
        assert!(
            !text.contains("noble-tools"),
            "TCB crate `{cargo_toml}` must NEVER depend on untrusted `noble-tools`"
        );
    }
}

#[test]
fn noble_cli_build_cache_hit_miss_early_cutoff_inspect_and_pack() {
    let dir = TempDirGuard::create("cache-cutoff");
    let project_dir = dir.path().join("proj");
    let cache_dir = dir.path().join(".noble-cache");
    fs::create_dir_all(&project_dir).expect("mkdir proj");

    let nssa_v1 = "\
@pre writable_const 0 64
fn slot_inc(buf.u8 %slot, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %slot, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %slot, %c0, %next
  ret %next
}
";
    let nssa_path = project_dir.join("slot_inc.nssa");
    fs::write(&nssa_path, nssa_v1).expect("write slot_inc.nssa");

    let spec_id_hex = encode_hex(blake3::hash(b"frozen-slot-inc-spec").as_bytes());
    let dossier_path = project_dir.join("spec-dossier.json");
    fs::write(
        &dossier_path,
        serde_json::to_string_pretty(&json!({
            "schema": "noble-spec-dossier/v1",
            "spec_id": spec_id_hex,
        }))
        .expect("encode dossier"),
    )
    .expect("write dossier");

    let spec_id_bytes = *blake3::hash(b"frozen-slot-inc-spec").as_bytes();
    let pkg_bytes = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x89, 0xf8, 0xc3],
    );
    let pkg_path = dir.path().join("slot_inc.npkg");
    fs::write(&pkg_path, &pkg_bytes).expect("write npkg");

    // 1. First `noble build` with zero-config project discovery -> cache miss & populate.
    let b1 = Command::new(noble_bin())
        .args(["build", "--project"])
        .arg(&project_dir)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run noble build 1");
    assert!(
        b1.status.success(),
        "build 1 failed: {}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let j1: Value = serde_json::from_slice(&b1.stdout).expect("parse build 1 json");
    assert_eq!(j1["input_kind"], "nssa");
    assert_eq!(j1["dag_root_digest"], Value::Null);
    assert_eq!(j1["cache_status"], "miss_populated");
    assert_eq!(j1["early_cutoff"], "full_reverify_required");
    assert_eq!(j1["receipt_minted"], false);
    assert_eq!(j1["admitted"], false);
    assert_eq!(j1["spec_id"], spec_id_hex);

    // 2. Second identical `noble build` -> exact cache hit.
    let b2 = Command::new(noble_bin())
        .args(["build", "--project"])
        .arg(&project_dir)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run noble build 2");
    assert!(b2.status.success());
    let j2: Value = serde_json::from_slice(&b2.stdout).expect("parse build 2 json");
    assert_eq!(j2["cache_status"], "hit");
    assert_eq!(j2["early_cutoff"], "exact_cache_hit");
    assert_eq!(j2["cache_key"], j1["cache_key"]);

    // 3. Alpha-renamed `.nssa` with same `.text` + `manifest_spec` -> Verus `text_early_cutoff` reuse!
    let nssa_alpha = alpha_rename_nssa_ident(nssa_v1, "%next", "%updated")
        .expect("alpha rename %next -> %updated");
    let nssa_alpha_path = dir.path().join("slot_inc_alpha.nssa");
    fs::write(&nssa_alpha_path, &nssa_alpha).expect("write alpha .nssa");
    let b_alpha = Command::new(noble_bin())
        .args(["build"])
        .arg(&nssa_alpha_path)
        .args(["--dossier"])
        .arg(&dossier_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run alpha build");
    assert!(b_alpha.status.success());
    let j_alpha: Value = serde_json::from_slice(&b_alpha.stdout).expect("parse alpha json");
    assert_eq!(j_alpha["cache_status"], "hit");
    assert_eq!(j_alpha["ssa_blake3"], j1["ssa_blake3"]);

    // 4. Tighter callee stack bound (2048 <= 4096) with changed `.text` -> `caller_admitted_under_tighter_callee`!
    let pkg_tighter = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x01, 0xf7, 0x48, 0x89, 0xf8, 0xc3],
    );
    let pkg_tighter_path = dir.path().join("slot_inc_tighter.npkg");
    fs::write(&pkg_tighter_path, &pkg_tighter).expect("write tighter npkg");
    let b_tighter = Command::new(noble_bin())
        .args(["build", "--project"])
        .arg(&project_dir)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_tighter_path)
        .args(["--stack-bound", "2048", "--json"])
        .output()
        .expect("run tighter build");
    assert!(b_tighter.status.success());
    let j_tighter: Value = serde_json::from_slice(&b_tighter.stdout).expect("parse tighter json");
    assert_eq!(j_tighter["cache_status"], "early_cutoff_hit");
    assert_eq!(
        j_tighter["early_cutoff"],
        "caller_admitted_under_tighter_callee"
    );

    // 5. Widened stack bound (8192 > 2048) -> `full_reverify_required` (fail-closed monotonicity).
    let pkg_wider = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x90, 0x90, 0x48, 0x89, 0xf8, 0xc3],
    );
    let pkg_wider_path = dir.path().join("slot_inc_wider.npkg");
    fs::write(&pkg_wider_path, &pkg_wider).expect("write wider npkg");
    let b_wider = Command::new(noble_bin())
        .args(["build", "--project"])
        .arg(&project_dir)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_wider_path)
        .args(["--stack-bound", "8192", "--json"])
        .output()
        .expect("run wider build");
    assert!(b_wider.status.success());
    let j_wider: Value = serde_json::from_slice(&b_wider.stdout).expect("parse wider json");
    assert_eq!(j_wider["early_cutoff"], "full_reverify_required");

    // 6. `noble inspect` across `.nssa`, `.npkg`, dossier, and `.noble-cache/` directory.
    for (target, expected_kind) in [
        (&nssa_path, "nssa_kernel"),
        (&pkg_path, "npkg_container"),
        (&dossier_path, "spec_dossier"),
        (&cache_dir, "noble_cache_dir"),
    ] {
        let ins = Command::new(noble_bin())
            .args(["inspect"])
            .arg(target)
            .arg("--json")
            .output()
            .expect("run noble inspect");
        assert!(
            ins.status.success(),
            "inspect {} failed: {}",
            target.display(),
            String::from_utf8_lossy(&ins.stderr)
        );
        let ji: Value = serde_json::from_slice(&ins.stdout).expect("parse inspect json");
        assert_eq!(ji["kind"], expected_kind);
        assert_eq!(ji["admitted"], false);
        assert_eq!(ji["execution_admitted"], false);
    }

    // 7. `noble pack` refuses unproved `.npkg` fail-closed (`E_NPKG_PROOF_REQUIRED`), while
    //    explicit `--out *.unpkg` writes canonical `UNPK\x01\x00\x00\x00` without minting receipts.
    let staged_pkg = dir.path().join("staged/out.npkg");
    let pk_denied = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&pkg_path)
        .args(["--out"])
        .arg(&staged_pkg)
        .arg("--json")
        .output()
        .expect("run unproved noble pack");
    assert!(
        !pk_denied.status.success(),
        "unproved noble pack -> .npkg must fail closed"
    );
    assert!(
        String::from_utf8_lossy(&pk_denied.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "expected {E_NPKG_PROOF_REQUIRED}, got: {}",
        String::from_utf8_lossy(&pk_denied.stderr)
    );

    let staged_unpkg = dir.path().join("staged/out.unpkg");
    let pk = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&pkg_path)
        .args(["--out"])
        .arg(&staged_unpkg)
        .arg("--json")
        .output()
        .expect("run noble pack -> .unpkg");
    assert!(
        pk.status.success(),
        "noble pack -> .unpkg failed: {}",
        String::from_utf8_lossy(&pk.stderr)
    );
    let jp: Value = serde_json::from_slice(&pk.stdout).expect("parse pack json");
    assert_eq!(jp["receipt_minted"], false);
    assert_eq!(jp["admitted"], false);
    assert_eq!(jp["proof_present"], false);
    assert_eq!(jp["container_kind"], "unpkg/v1-unverified");
    assert_eq!(
        &fs::read(&staged_unpkg).expect("read staged unpkg")[0..8],
        &UNPKG_MAGIC
    );
}

#[test]
fn noble_cli_name_bound_nld1_replay_is_never_spec_verified_and_1bit_cache_tamper_fail_closed() {
    let dir = TempDirGuard::create("spec-verified-and-tamper");
    let cache_dir = dir.path().join(".noble-cache");

    let spec_id_bytes = *blake3::hash(b"spec-verified-kernel").as_bytes();
    let spec_id_hex = encode_hex(&spec_id_bytes);
    let exec_text = [0x48u8, 0x31, 0xc0, 0xc3];
    let exec_text_hex = encode_hex(blake3::hash(&exec_text).as_bytes());
    let meta = format!(
        "{{\"verification_depth\":\"authenticated_unreplayed\",\"spec_id\":\"{spec_id_hex}\"}}"
    );

    // Generate a statement-bound NLD1 proving `NobleSpecVerified <spec_id> <exec_text_blake3>`.
    // Those constants are defined by the package itself (here `NobleSpecVerified` is `∀ p, p → p`
    // and the hash constants are arbitrary), so the theorem matches by name only and says nothing
    // about the bytes (audit C1/C2).
    let base_path = dir.path().join("base.ndjson");
    let full_path = dir.path().join("full.ndjson");
    let nld1_path = dir.path().join("proof.nld1");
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
        .expect("encode NLD1");
    assert!(
        enc.status.success(),
        "delta encode failed: {}",
        String::from_utf8_lossy(&enc.stderr)
    );
    let nld1_bytes = fs::read(&nld1_path).expect("read nld1");
    let pkg_bytes = build_npkg_v3_with_metadata(
        spec_id_bytes,
        meta.as_bytes(),
        &exec_text,
        "DeltaBoundSpecThm",
        &nld1_bytes,
    );
    let pkg_path = dir.path().join("verified.npkg");
    fs::write(&pkg_path, &pkg_bytes).expect("write verified.npkg");

    let nssa_path = dir.path().join("verified.nssa");
    fs::write(
        &nssa_path,
        "fn zero_ret(%x: i64) -> i64 {\n  %c0 = const 0\n  ret %c0\n}\n",
    )
    .expect("write nssa");

    // Populate `.noble-cache/` via `noble build` (no `--evidence` needed!).
    let build = Command::new(noble_bin())
        .args(["build"])
        .arg(&nssa_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_path)
        .args(["--nld1"])
        .arg(&nld1_path)
        .arg("--json")
        .output()
        .expect("build cached entry");
    assert!(build.status.success());
    let jb: Value = serde_json::from_slice(&build.stdout).expect("parse build json");
    let cache_key = jb["cache_key"].as_str().expect("cache_key").to_string();

    // `noble verify` still replays the NLD1 through the embedded `#![no_std]` CIC kernel, but a
    // name-only statement is never `spec_verified`: the strict default refuses it.
    let ver = Command::new(noble_bin())
        .args(["verify", "--cache-dir"])
        .arg(&cache_dir)
        .args(["--cache-key", &cache_key, "--base"])
        .arg(&base_path)
        .arg("--json")
        .output()
        .expect("verify cached name-bound replay");
    assert!(
        !ver.status.success(),
        "name-bound replay must not be admitted"
    );
    assert!(
        String::from_utf8_lossy(&ver.stderr).contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN),
        "expected {E_NCLI_UNVERIFIED_EXEC_FORBIDDEN}, got: {}",
        String::from_utf8_lossy(&ver.stderr)
    );
    let ver_diag = Command::new(noble_bin())
        .args(["verify", "--cache-dir"])
        .arg(&cache_dir)
        .args(["--cache-key", &cache_key, "--base"])
        .arg(&base_path)
        .args(["--allow-unreplayed-auth-only", "--json"])
        .output()
        .expect("diagnostic verify of name-bound replay");
    assert!(
        ver_diag.status.success(),
        "diagnostic verify failed: {}",
        String::from_utf8_lossy(&ver_diag.stderr)
    );
    let jv: Value = serde_json::from_slice(&ver_diag.stdout).expect("parse verify json");
    assert_eq!(jv["admitted"], false);
    assert_eq!(jv["execution_admitted"], false);
    assert_eq!(jv["receipt_minted"], false);
    assert_ne!(jv["verification_depth"], "spec_verified");
    assert_eq!(jv["nld1_replayed_by_nostd_kernel"], true);

    // `noble run` never maps the name-bound artifact executable.
    let run = Command::new(noble_bin())
        .args(["run", "--cache-dir"])
        .arg(&cache_dir)
        .args(["--cache-key", &cache_key, "--base"])
        .arg(&base_path)
        .arg("--json")
        .output()
        .expect("run cached name-bound replay");
    assert!(!run.status.success(), "name-bound replay must never run");
    assert!(
        String::from_utf8_lossy(&run.stderr).contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN),
        "expected {E_NCLI_UNVERIFIED_EXEC_FORBIDDEN}, got: {}",
        String::from_utf8_lossy(&run.stderr)
    );

    // Negative Control A: flip 1 bit in cached `artifact.npkg` -> MUST fail closed with `E_NCLI_CACHE_TAMPERED`!
    let cached_npkg = cache_dir
        .join("entries")
        .join(&cache_key)
        .join("artifact.npkg");
    let orig_npkg = fs::read(&cached_npkg).expect("read cached npkg");
    let mut tampered_npkg = orig_npkg.clone();
    tampered_npkg[128] ^= 0x01;
    fs::write(&cached_npkg, &tampered_npkg).expect("tamper cached npkg");

    for sub in ["verify", "run"] {
        let out = Command::new(noble_bin())
            .args([sub, "--cache-dir"])
            .arg(&cache_dir)
            .args(["--cache-key", &cache_key])
            .output()
            .expect("run tampered cache check");
        assert!(
            !out.status.success(),
            "{sub} must reject 1-bit tampered cached .npkg"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NCLI_CACHE_TAMPERED),
            "{sub} expected {E_NCLI_CACHE_TAMPERED}, got: {stderr}"
        );
    }
    fs::write(&cached_npkg, &orig_npkg).expect("restore cached npkg");

    // Negative Control B: flip 1 bit in cached `proof.nld1` -> MUST fail closed with `E_NCLI_CACHE_TAMPERED`!
    let cached_nld1 = cache_dir
        .join("entries")
        .join(&cache_key)
        .join("proof.nld1");
    let orig_nld1 = fs::read(&cached_nld1).expect("read cached nld1");
    let mut tampered_nld1 = orig_nld1.clone();
    let last_idx = tampered_nld1.len() - 1;
    tampered_nld1[last_idx] ^= 0x01;
    fs::write(&cached_nld1, &tampered_nld1).expect("tamper cached nld1");

    let run_tampered_nld1 = Command::new(noble_bin())
        .args(["run", "--cache-dir"])
        .arg(&cache_dir)
        .args(["--cache-key", &cache_key])
        .output()
        .expect("run with tampered cached nld1");
    assert!(!run_tampered_nld1.status.success());
    assert!(
        String::from_utf8_lossy(&run_tampered_nld1.stderr).contains(E_NCLI_CACHE_TAMPERED),
        "expected {E_NCLI_CACHE_TAMPERED} on 1-bit tampered proof.nld1"
    );
    fs::write(&cached_nld1, &orig_nld1).expect("restore cached nld1");

    // Negative Control C: mutate 1 byte in cached `entry.json` -> MUST fail closed with `E_NCLI_CACHE_TAMPERED`!
    let cached_entry = cache_dir
        .join("entries")
        .join(&cache_key)
        .join("entry.json");
    let orig_entry = fs::read_to_string(&cached_entry).expect("read entry.json");
    let tampered_entry =
        orig_entry.replace("\"stack_bound_bytes\": 4096", "\"stack_bound_bytes\": 4095");
    fs::write(&cached_entry, tampered_entry).expect("tamper entry.json");
    let store = NobleCacheStore::new(&cache_dir);
    let key_parsed = noble_tools::workflow_cli::CacheKey::parse(&cache_key).expect("parse key");
    let err = store
        .lookup_verified(&key_parsed)
        .expect_err("tampered entry.json must fail self-digest check");
    assert_eq!(err.code, E_NCLI_CACHE_TAMPERED);
}

#[test]
fn negative_default_spec_verified_gate_refuses_compilation_verified_and_unreplayed_artifacts() {
    let dir = TempDirGuard::create("unverified-refused");
    let spec_id_bytes = *blake3::hash(b"comp-only-spec").as_bytes();

    // Encode a structurally valid NLD1 delta so we can test unreplayed v3 containers in `noble run`
    // as well as legacy unproved v1 rejection (`E_NPKG_PROOF_REQUIRED`).
    let stub_base = dir.path().join("stub_base.ndjson");
    let stub_full = dir.path().join("stub_full.ndjson");
    let stub_nld1_path = dir.path().join("stub.nld1");
    fs::write(&stub_base, SYNTHETIC_BASE_NDJSON).expect("write stub base");
    fs::write(&stub_full, synthetic_full_valid_ndjson()).expect("write stub full");
    let stub_enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&stub_base)
        .args(["--full"])
        .arg(&stub_full)
        .args(["--out"])
        .arg(&stub_nld1_path)
        .output()
        .expect("encode stub nld1");
    assert!(stub_enc.status.success());
    let stub_nld1 = fs::read(&stub_nld1_path).expect("read stub nld1");

    // 0. Legacy unproved v1 `.npkg` MUST be rejected by `noble run` with `E_NPKG_PROOF_REQUIRED`!
    let legacy_v1_pkg = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x89, 0xf8, 0xc3],
    );
    let legacy_v1_path = dir.path().join("legacy_v1.npkg");
    fs::write(&legacy_v1_path, &legacy_v1_pkg).expect("write legacy_v1.npkg");
    let legacy_run = Command::new(noble_bin())
        .args(["run"])
        .arg(&legacy_v1_path)
        .output()
        .expect("run legacy v1");
    assert!(!legacy_run.status.success());
    assert!(
        String::from_utf8_lossy(&legacy_run.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "legacy v1 in noble run expected {E_NPKG_PROOF_REQUIRED}, got: {}",
        String::from_utf8_lossy(&legacy_run.stderr)
    );

    // 1. `compilation_verified`-only v3 artifact (unreplayed / lacks behavioral `spec_id` replay).
    let comp_pkg = build_npkg_v3_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x89, 0xf8, 0xc3],
        "DeltaSpecThm",
        &stub_nld1,
    );
    let comp_path = dir.path().join("compilation_only.npkg");
    fs::write(&comp_path, &comp_pkg).expect("write compilation_only.npkg");

    for sub in ["verify", "run"] {
        let out = Command::new(noble_bin())
            .arg(sub)
            .arg(&comp_path)
            .output()
            .expect("run default gate on compilation_verified");
        assert!(
            !out.status.success(),
            "{sub} must reject compilation_verified by default"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN),
            "{sub} expected {E_NCLI_UNVERIFIED_EXEC_FORBIDDEN}, got: {stderr}"
        );
    }

    // Diagnostic flag in `noble verify` emits `admitted: false`!
    let diag_verify = Command::new(noble_bin())
        .args(["verify"])
        .arg(&comp_path)
        .args(["--allow-compilation-verified-only", "--json"])
        .output()
        .expect("run diagnostic verify");
    assert!(diag_verify.status.success());
    let jdv: Value = serde_json::from_slice(&diag_verify.stdout).expect("parse diag verify");
    assert_eq!(jdv["admitted"], false);
    assert_eq!(jdv["execution_admitted"], false);

    // Diagnostic flag in `noble run` WITHOUT `--unsafe-diagnostic-exec` STILL FAILS CLOSED!
    let diag_run_blocked = Command::new(noble_bin())
        .args(["run"])
        .arg(&comp_path)
        .args(["--allow-compilation-verified-only"])
        .output()
        .expect("run diagnostic without unsafe flag");
    assert!(!diag_run_blocked.status.success());
    assert!(String::from_utf8_lossy(&diag_run_blocked.stderr)
        .contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN));

    // Diagnostic flag + `--unsafe-diagnostic-exec` emits `admitted: false`, `wx_rx_mapped: false`.
    let diag_run_unsafe = Command::new(noble_bin())
        .args(["run"])
        .arg(&comp_path)
        .args([
            "--allow-compilation-verified-only",
            "--unsafe-diagnostic-exec",
            "--json",
        ])
        .output()
        .expect("run diagnostic with unsafe flag");
    assert!(diag_run_unsafe.status.success());
    let jdu: Value = serde_json::from_slice(&diag_run_unsafe.stdout).expect("parse diag unsafe");
    assert_eq!(jdu["admitted"], false);
    assert_eq!(jdu["execution_admitted"], false);
    assert_eq!(jdu["wx_rx_mapped"], false);
    assert_eq!(jdu["unsafe_diagnostic_exec"], true);

    // 2. `authenticated_unreplayed` v3 artifact refused by default and unadmitted under diagnostic flag.
    let auth_pkg = build_npkg_v3_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"authenticated_unreplayed"}"#,
        &[0x48, 0x89, 0xf8, 0xc3],
        "DeltaSpecThm",
        &stub_nld1,
    );
    let auth_path = dir.path().join("auth_unreplayed.npkg");
    fs::write(&auth_path, &auth_pkg).expect("write auth_unreplayed.npkg");

    let run_auth = Command::new(noble_bin())
        .args(["run"])
        .arg(&auth_path)
        .output()
        .expect("run default gate on authenticated_unreplayed");
    assert!(!run_auth.status.success());
    assert!(String::from_utf8_lossy(&run_auth.stderr).contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN));

    let diag_auth_verify = Command::new(noble_bin())
        .args(["verify"])
        .arg(&auth_path)
        .args(["--allow-unreplayed-auth-only", "--json"])
        .output()
        .expect("run diag verify on authenticated_unreplayed");
    assert!(diag_auth_verify.status.success());
    let jda: Value = serde_json::from_slice(&diag_auth_verify.stdout).expect("parse diag auth");
    assert_eq!(jda["admitted"], false);
    assert_eq!(jda["execution_admitted"], false);

    // Confirm library API `derive_four_layer_identity` + `NobleCacheStore` rejects tampered digest directly.
    let parsed = noble_tools::view::parse_nssa_for_view("fn id(%x: i64) -> i64 {\n  ret %x\n}\n")
        .expect("parse id");
    let id = derive_four_layer_identity(&parsed, None, "x86_64-baseline", 1024, &comp_pkg, None)
        .expect("derive 4-layer id");
    let store = NobleCacheStore::new(dir.path().join("lib-cache"));
    let rec = store
        .store_entry(
            id,
            &parsed.ssa_blake3,
            &parsed.fn_name,
            VerificationDepth::CompilationVerified,
            false,
            Some(&comp_pkg),
            None,
            &[0x48, 0x89, 0xf8, 0xc3],
            br#"{"schema":"noble-pinned-spec-manifest/v2"}"#,
            1024,
        )
        .expect("store cache entry");
    let hit = store
        .lookup_verified(&rec.cache_key)
        .expect("lookup verified")
        .expect("entry exists");
    assert_eq!(
        hit.record.verification_depth,
        VerificationDepth::CompilationVerified
    );
}

#[test]
fn neg_p0_2_fake_evidence_json_and_trivial_nld1_rejected_fail_closed() {
    let dir = TempDirGuard::create("p0-2-exploits");
    let spec_id_bytes = *blake3::hash(b"p0-2-exploit-spec").as_bytes();
    let spec_id_hex = encode_hex(&spec_id_bytes);

    // Craft an `.npkg` v3 claiming `"verification_depth":"spec_verified"` in unauthenticated metadata
    // with a trivial/unbound embedded NLD1 (`DeltaSpecThm : ∀ p, p -> p`).
    let triv_base = dir.path().join("triv_base.ndjson");
    let triv_full = dir.path().join("triv_full.ndjson");
    let triv_nld1 = dir.path().join("triv.nld1");
    fs::write(&triv_base, SYNTHETIC_BASE_NDJSON).expect("write triv base");
    fs::write(&triv_full, synthetic_full_valid_ndjson()).expect("write triv full");
    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&triv_base)
        .args(["--full"])
        .arg(&triv_full)
        .args(["--out"])
        .arg(&triv_nld1)
        .output()
        .expect("encode trivial NLD1");
    assert!(enc.status.success(), "encode trivial NLD1");
    let triv_nld1_bytes = fs::read(&triv_nld1).expect("read triv nld1");

    let meta =
        format!("{{\"verification_depth\":\"spec_verified\",\"spec_id\":\"{spec_id_hex}\"}}");
    let pkg_bytes = build_npkg_v3_with_metadata(
        spec_id_bytes,
        meta.as_bytes(),
        &[0x90, 0x90, 0x48, 0x31, 0xc0, 0xc3],
        "DeltaSpecThm",
        &triv_nld1_bytes,
    );
    let pkg_path = dir.path().join("claimed_spec_verified.npkg");
    fs::write(&pkg_path, &pkg_bytes).expect("write claimed .npkg");
    let art_hex = encode_hex(blake3::hash(&pkg_bytes).as_bytes());

    // Exploit 1: Fake `--evidence` JSON with `{"verification_depth":"spec_verified","proof_replayed":true}`!
    let fake_ev_path = dir.path().join("fake_evidence.json");
    fs::write(
        &fake_ev_path,
        serde_json::to_string_pretty(&json!({
            "verification_depth": "spec_verified",
            "proof_replayed": true,
            "spec_id": spec_id_hex,
            "artifact_blake3": art_hex,
        }))
        .expect("encode fake evidence"),
    )
    .expect("write fake evidence");

    for sub in ["verify", "run"] {
        let out = Command::new(noble_bin())
            .arg(sub)
            .arg(&pkg_path)
            .args(["--evidence"])
            .arg(&fake_ev_path)
            .arg("--json")
            .output()
            .expect("run P0-2 fake evidence exploit");
        assert!(
            !out.status.success(),
            "P0-2: `{sub}` MUST reject fake `--evidence` JSON fail-closed! stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NCLI_UNVERIFIED_EXEC_FORBIDDEN),
            "expected {E_NCLI_UNVERIFIED_EXEC_FORBIDDEN}, got: {stderr}"
        );
    }

    // Even under diagnostic `--allow-unreplayed-auth-only`, `execution_admitted` MUST be false!
    let diag_out = Command::new(noble_bin())
        .args(["verify"])
        .arg(&pkg_path)
        .args(["--evidence"])
        .arg(&fake_ev_path)
        .args(["--allow-unreplayed-auth-only", "--json"])
        .output()
        .expect("diag verify with fake evidence");
    assert!(diag_out.status.success());
    let jd: Value = serde_json::from_slice(&diag_out.stdout).expect("parse diag json");
    assert_eq!(jd["admitted"], false);
    assert_eq!(jd["execution_admitted"], false);
    assert_eq!(jd["proof_replayed"], false);

    // Exploit 2: Valid but trivial/unbound NLD1 (`DeltaSpecThm : ∀ p, p -> p`, analogous to `True.intro`)
    // paired with the malicious `.npkg` MUST fail closed on consumer statement mismatch!

    for sub in ["verify", "run"] {
        let out = Command::new(noble_bin())
            .arg(sub)
            .arg(&pkg_path)
            .args(["--nld1"])
            .arg(&triv_nld1)
            .args(["--base"])
            .arg(&triv_base)
            .arg("--json")
            .output()
            .expect("run P0-2 trivial NLD1 exploit");
        assert!(
            !out.status.success(),
            "P0-2: `{sub}` MUST reject trivial/unbound NLD1 fail-closed! stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Exploit 3: NLD1 bound to DIFFERENT exec_text bytes MUST also be rejected fail-closed!
    let wrong_exec_hex = encode_hex(blake3::hash(b"different-code").as_bytes());
    let b_base = dir.path().join("b_base.ndjson");
    let b_full = dir.path().join("b_full.ndjson");
    let b_nld1 = dir.path().join("wrong_exec.nld1");
    fs::write(&b_base, BOUND_SPEC_BASE_NDJSON).expect("write b base");
    fs::write(
        &b_full,
        bound_spec_full_ndjson(&spec_id_hex, &wrong_exec_hex),
    )
    .expect("write wrong exec full");
    let enc2 = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&b_base)
        .args(["--full"])
        .arg(&b_full)
        .args(["--out"])
        .arg(&b_nld1)
        .output()
        .expect("encode wrong-exec NLD1");
    assert!(enc2.status.success());

    let out_wrong_exec = Command::new(noble_bin())
        .args(["run"])
        .arg(&pkg_path)
        .args(["--nld1"])
        .arg(&b_nld1)
        .args(["--base"])
        .arg(&b_base)
        .arg("--json")
        .output()
        .expect("run wrong exec_text NLD1 exploit");
    assert!(
        !out_wrong_exec.status.success(),
        "P0-2: `run` MUST reject NLD1 bound to mismatched exec_text_blake3!"
    );
}

#[test]
fn noble_workflow_build_accepts_nfd1_with_cache_cutoff_and_rejects_tampered_or_non_program_nfd1() {
    let dir = TempDirGuard::create("workflow-build-nfd1");
    let cache_dir = dir.path().join(".noble-cache");

    let nssa_src = "\
@pre writable_const 0 64
fn slot_inc(buf.u8 %slot, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %slot, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %slot, %c0, %next
  ret %next
}
";
    let nssa_path = dir.path().join("slot_inc.nssa");
    let nfd1_path = dir.path().join("slot_inc.nfd1");
    fs::write(&nssa_path, nssa_src).expect("write slot_inc.nssa");

    // 1. Encode canonical `.nssa` -> `.nfd1` using `noble dag encode`.
    let enc = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&nssa_path)
        .args(["--out"])
        .arg(&nfd1_path)
        .arg("--json")
        .output()
        .expect("run noble dag encode");
    assert!(
        enc.status.success(),
        "dag encode failed: {}",
        String::from_utf8_lossy(&enc.stderr)
    );
    let enc_json: Value = serde_json::from_slice(&enc.stdout).expect("parse dag encode json");
    let expected_root_digest = enc_json["root_digest"]
        .as_str()
        .expect("root_digest")
        .to_string();
    assert_eq!(expected_root_digest.len(), 64);

    let spec_id_bytes = *blake3::hash(b"nfd1-workflow-build-spec").as_bytes();
    let pkg_v1 = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x89, 0xf8, 0xc3],
    );
    let pkg_v1_path = dir.path().join("slot_inc_v1.npkg");
    fs::write(&pkg_v1_path, &pkg_v1).expect("write pkg_v1");

    // 2. First `noble build <kernel.nfd1> --json` -> miss & populate with `input_kind: "nfd1"`.
    let b1 = Command::new(noble_bin())
        .args(["build"])
        .arg(&nfd1_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_v1_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run noble build on .nfd1");
    assert!(
        b1.status.success(),
        "noble build on .nfd1 failed: {}",
        String::from_utf8_lossy(&b1.stderr)
    );
    let j1: Value = serde_json::from_slice(&b1.stdout).expect("parse b1 json");
    assert_eq!(j1["ok"], true);
    assert_eq!(j1["input_kind"], "nfd1");
    assert_eq!(j1["dag_root_digest"], expected_root_digest);
    assert_eq!(j1["cache_status"], "miss_populated");
    assert_eq!(j1["early_cutoff"], "full_reverify_required");
    assert_eq!(j1["receipt_minted"], false);
    assert_eq!(j1["admitted"], false);

    // 3. Second identical `noble build <kernel.nfd1> --json` -> exact cache hit!
    let b2 = Command::new(noble_bin())
        .args(["build"])
        .arg(&nfd1_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_v1_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run second noble build on .nfd1");
    assert!(b2.status.success());
    let j2: Value = serde_json::from_slice(&b2.stdout).expect("parse b2 json");
    assert_eq!(j2["ok"], true);
    assert_eq!(j2["input_kind"], "nfd1");
    assert_eq!(j2["dag_root_digest"], expected_root_digest);
    assert_eq!(j2["cache_status"], "hit");
    assert_eq!(j2["early_cutoff"], "exact_cache_hit");
    assert_eq!(j2["cache_key"], j1["cache_key"]);

    // 4. Magic-based detection (non-.nfd1 extension) via `noble-tools workflow build` -> exact cache hit!
    let nfd1_bytes = fs::read(&nfd1_path).expect("read nfd1 bytes");
    let magic_path = dir.path().join("slot_inc_magic.dagbin");
    fs::write(&magic_path, &nfd1_bytes).expect("write magic-only nfd1");
    let b_magic = Command::new(env!("CARGO_BIN_EXE_noble-tools"))
        .args(["workflow", "build"])
        .arg(&magic_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_v1_path)
        .args(["--stack-bound", "4096", "--json"])
        .output()
        .expect("run noble-tools workflow build on magic-only .nfd1");
    assert!(
        b_magic.status.success(),
        "workflow build on magic-only .nfd1 failed: {}",
        String::from_utf8_lossy(&b_magic.stderr)
    );
    let j_magic: Value = serde_json::from_slice(&b_magic.stdout).expect("parse magic json");
    assert_eq!(j_magic["ok"], true);
    assert_eq!(j_magic["input_kind"], "nfd1");
    assert_eq!(j_magic["dag_root_digest"], expected_root_digest);
    assert_eq!(j_magic["cache_status"], "hit");
    assert_eq!(j_magic["cache_key"], j1["cache_key"]);

    // 5. Tighter stack bound (2048 <= 4096) with updated `.text` -> `caller_admitted_under_tighter_callee` early cutoff!
    let pkg_tighter = build_npkg_with_metadata(
        spec_id_bytes,
        br#"{"verification_depth":"compilation_verified"}"#,
        &[0x48, 0x01, 0xf7, 0x48, 0x89, 0xf8, 0xc3],
    );
    let pkg_tighter_path = dir.path().join("slot_inc_tighter.npkg");
    fs::write(&pkg_tighter_path, &pkg_tighter).expect("write pkg_tighter");
    let b_tighter = Command::new(noble_bin())
        .args(["build"])
        .arg(&nfd1_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .args(["--npkg"])
        .arg(&pkg_tighter_path)
        .args(["--stack-bound", "2048", "--json"])
        .output()
        .expect("run tighter build on .nfd1");
    assert!(
        b_tighter.status.success(),
        "tighter build failed: {}",
        String::from_utf8_lossy(&b_tighter.stderr)
    );
    let j_tighter: Value = serde_json::from_slice(&b_tighter.stdout).expect("parse tighter json");
    assert_eq!(j_tighter["ok"], true);
    assert_eq!(j_tighter["input_kind"], "nfd1");
    assert_eq!(j_tighter["dag_root_digest"], expected_root_digest);
    assert_eq!(j_tighter["cache_status"], "early_cutoff_hit");
    assert_eq!(
        j_tighter["early_cutoff"],
        "caller_admitted_under_tighter_callee"
    );

    // 6. Negative control A: 1-bit tampered `.nfd1` fails closed with E_NCLI_INVALID_ARTIFACT + E_FLAT_DAG_DIGEST_MISMATCH!
    let mut tampered = nfd1_bytes;
    tampered[20] ^= 0x01; // Flip 1 bit inside the declared root digest (header bytes 16..48)
    let tampered_path = dir.path().join("tampered.nfd1");
    fs::write(&tampered_path, &tampered).expect("write tampered.nfd1");
    let b_tampered = Command::new(noble_bin())
        .args(["build"])
        .arg(&tampered_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build on tampered .nfd1");
    assert!(
        !b_tampered.status.success(),
        "1-bit tampered .nfd1 must fail closed"
    );
    let tampered_stderr = String::from_utf8_lossy(&b_tampered.stderr);
    assert!(
        tampered_stderr.contains(E_NCLI_INVALID_ARTIFACT),
        "expected {E_NCLI_INVALID_ARTIFACT}, got: {tampered_stderr}"
    );
    assert!(
        tampered_stderr.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {tampered_stderr}"
    );

    // 7. Negative control B: valid non-program `.nfd1` (standalone SwNop) fails closed with E_NCLI_INVALID_ARTIFACT + E_FLAT_DAG_ROOT_TYPE_MISMATCH!
    let non_prog_arena =
        FlatDagArena::from_store_world_stmt(&StoreWorldStmt::Nop).expect("build SwNop arena");
    let non_prog_bytes = non_prog_arena.encode_nfd1().expect("encode SwNop nfd1");
    let non_prog_path = dir.path().join("standalone_nop.nfd1");
    fs::write(&non_prog_path, &non_prog_bytes).expect("write standalone_nop.nfd1");
    let b_non_prog = Command::new(noble_bin())
        .args(["build"])
        .arg(&non_prog_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build on non-program .nfd1");
    assert!(
        !b_non_prog.status.success(),
        "non-program .nfd1 must fail closed"
    );
    let non_prog_stderr = String::from_utf8_lossy(&b_non_prog.stderr);
    assert!(
        non_prog_stderr.contains(E_NCLI_INVALID_ARTIFACT),
        "expected {E_NCLI_INVALID_ARTIFACT}, got: {non_prog_stderr}"
    );
    assert!(
        non_prog_stderr.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
        "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {non_prog_stderr}"
    );
}

#[test]
fn wave4_workflow_build_hardening_symlinks_closed_input_mode_and_project_discovery() {
    let dir = TempDirGuard::create("wave4-workflow-hardening");
    let cache_dir = dir.path().join(".noble-cache");

    let nssa_src = "\
@pre writable_const 0 64
fn slot_inc(buf.u8 %slot, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %slot, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %slot, %c0, %next
  ret %next
}
";
    let real_dir = dir.path().join("real_inputs");
    fs::create_dir_all(&real_dir).expect("create real_inputs dir");
    let nssa_path = real_dir.join("kernel.nssa");
    let nfd1_path = real_dir.join("kernel.nfd1");
    fs::write(&nssa_path, nssa_src).expect("write kernel.nssa");

    let enc = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&nssa_path)
        .args(["--out"])
        .arg(&nfd1_path)
        .arg("--json")
        .output()
        .expect("encode kernel.nfd1");
    assert!(
        enc.status.success(),
        "dag encode failed: {}",
        String::from_utf8_lossy(&enc.stderr)
    );
    let nfd1_bytes = fs::read(&nfd1_path).expect("read kernel.nfd1 bytes");

    // 1. P1-3: Ancestor symlink rejection in `noble-tools workflow build` (e.g. `linkdir/kernel.nfd1`).
    #[cfg(unix)]
    {
        let link_dir = dir.path().join("linkdir");
        std::os::unix::fs::symlink(&real_dir, &link_dir).expect("create ancestor symlink dir");
        let via_ancestor_symlink = link_dir.join("kernel.nfd1");

        let out_anc = Command::new(env!("CARGO_BIN_EXE_noble-tools"))
            .args(["workflow", "build"])
            .arg(&via_ancestor_symlink)
            .args(["--cache-dir"])
            .arg(&cache_dir)
            .arg("--json")
            .output()
            .expect("run workflow build through ancestor symlink");
        assert!(
            !out_anc.status.success(),
            "P1-3: ancestor symlink path MUST fail closed! stdout={} stderr={}",
            String::from_utf8_lossy(&out_anc.stdout),
            String::from_utf8_lossy(&out_anc.stderr)
        );
        let stderr_anc = String::from_utf8_lossy(&out_anc.stderr);
        assert!(
            stderr_anc.contains(E_NCLI_IO),
            "expected {E_NCLI_IO} on ancestor symlink, got: {stderr_anc}"
        );

        let leaf_link = dir.path().join("leaf_link.nfd1");
        std::os::unix::fs::symlink(&nfd1_path, &leaf_link).expect("create leaf symlink");
        let out_leaf = Command::new(env!("CARGO_BIN_EXE_noble-tools"))
            .args(["workflow", "build"])
            .arg(&leaf_link)
            .args(["--cache-dir"])
            .arg(&cache_dir)
            .arg("--json")
            .output()
            .expect("run workflow build on leaf symlink");
        assert!(
            !out_leaf.status.success(),
            "P1-3: leaf symlink MUST fail closed"
        );
        assert!(
            String::from_utf8_lossy(&out_leaf.stderr).contains(E_NCLI_IO),
            "expected {E_NCLI_IO} on leaf symlink, got: {}",
            String::from_utf8_lossy(&out_leaf.stderr)
        );
    }

    // 2. P2-3: Closed BuildInputMode (`ForceNssa` never sniffs `.nfd1` ext or `NFD1` magic).
    let out_force_nssa_ext = Command::new(env!("CARGO_BIN_EXE_noble-tools"))
        .args(["workflow", "build", "--nssa"])
        .arg(&nfd1_path)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run workflow build --nssa <kernel.nfd1>");
    assert!(
        !out_force_nssa_ext.status.success(),
        "P2-3: `--nssa <kernel.nfd1>` MUST fail closed as invalid .nssa!"
    );
    let stderr_ext = String::from_utf8_lossy(&out_force_nssa_ext.stderr);
    assert!(
        stderr_ext.contains(E_NCLI_INVALID_NSSA),
        "expected {E_NCLI_INVALID_NSSA}, got: {stderr_ext}"
    );

    let fake_nssa_with_magic = real_dir.join("fake_magic.nssa");
    fs::write(&fake_nssa_with_magic, &nfd1_bytes).expect("write fake .nssa with NFD1 magic");
    let out_force_nssa_eq = Command::new(env!("CARGO_BIN_EXE_noble-tools"))
        .args([
            "workflow",
            "build",
            &format!("--nssa={}", fake_nssa_with_magic.display()),
        ])
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run workflow build --nssa=<fake.nssa-with-nfd1-magic>");
    assert!(
        !out_force_nssa_eq.status.success(),
        "P2-3: `--nssa=<fake.nssa-with-nfd1-magic>` MUST fail closed as invalid .nssa!"
    );
    let stderr_eq = String::from_utf8_lossy(&out_force_nssa_eq.stderr);
    assert!(
        stderr_eq.contains(E_NCLI_INVALID_NSSA),
        "expected {E_NCLI_INVALID_NSSA}, got: {stderr_eq}"
    );

    // Mutually exclusive `--nssa` + `--nfd1` MUST fail closed with E_NCLI_USAGE.
    let out_mutex = Command::new(noble_bin())
        .args([
            "build",
            &format!("--nssa={}", nssa_path.display()),
            &format!("--nfd1={}", nfd1_path.display()),
        ])
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build with both --nssa= and --nfd1=");
    assert!(
        !out_mutex.status.success(),
        "P2-3: mutually exclusive --nssa and --nfd1 MUST fail closed"
    );
    assert!(
        String::from_utf8_lossy(&out_mutex.stderr).contains(E_NCLI_USAGE),
        "expected {E_NCLI_USAGE}, got: {}",
        String::from_utf8_lossy(&out_mutex.stderr)
    );

    // Positive controls for `--nssa=<valid>` and `--nfd1=<valid>`.
    let ok_nssa_eq = Command::new(noble_bin())
        .args(["build", &format!("--nssa={}", nssa_path.display())])
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build --nssa=<valid>");
    assert!(
        ok_nssa_eq.status.success(),
        "--nssa=<valid> failed: {}",
        String::from_utf8_lossy(&ok_nssa_eq.stderr)
    );
    let j_nssa_eq: Value = serde_json::from_slice(&ok_nssa_eq.stdout).expect("parse nssa= json");
    assert_eq!(j_nssa_eq["input_kind"], "nssa");

    let ok_nfd1_eq = Command::new(noble_bin())
        .args(["build", &format!("--nfd1={}", nfd1_path.display())])
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build --nfd1=<valid>");
    assert!(
        ok_nfd1_eq.status.success(),
        "--nfd1=<valid> failed: {}",
        String::from_utf8_lossy(&ok_nfd1_eq.stderr)
    );
    let j_nfd1_eq: Value = serde_json::from_slice(&ok_nfd1_eq.stdout).expect("parse nfd1= json");
    assert_eq!(j_nfd1_eq["input_kind"], "nfd1");

    // 3. P3-1: Ambiguous `--project` with BOTH `a.nssa` and `b.nfd1` fails closed with E_NCLI_USAGE.
    let mixed_proj = dir.path().join("mixed_project");
    fs::create_dir_all(&mixed_proj).expect("create mixed_project");
    fs::write(mixed_proj.join("a.nssa"), nssa_src).expect("write a.nssa");
    fs::write(mixed_proj.join("b.nfd1"), &nfd1_bytes).expect("write b.nfd1");
    let out_mixed = Command::new(noble_bin())
        .args(["build", "--project"])
        .arg(&mixed_proj)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .arg("--json")
        .output()
        .expect("run noble build --project on mixed .nssa + .nfd1");
    assert!(
        !out_mixed.status.success(),
        "P3-1: mixed .nssa + .nfd1 project dir MUST fail closed!"
    );
    let stderr_mixed = String::from_utf8_lossy(&out_mixed.stderr);
    assert!(
        stderr_mixed.contains(E_NCLI_USAGE),
        "expected {E_NCLI_USAGE} on mixed project dir, got: {stderr_mixed}"
    );

    // P3-1: Symlinked `--project` dir MUST fail closed with E_NCLI_IO, and symlinked file entries MUST be skipped.
    #[cfg(unix)]
    {
        let single_proj = dir.path().join("single_project");
        fs::create_dir_all(&single_proj).expect("create single_project");
        fs::write(single_proj.join("only.nssa"), nssa_src).expect("write only.nssa");
        let link_proj = dir.path().join("link_project");
        std::os::unix::fs::symlink(&single_proj, &link_proj).expect("create link_project symlink");

        let out_link_proj = Command::new(noble_bin())
            .args(["build", "--project"])
            .arg(&link_proj)
            .args(["--cache-dir"])
            .arg(&cache_dir)
            .arg("--json")
            .output()
            .expect("run noble build --project on symlinked project dir");
        assert!(
            !out_link_proj.status.success(),
            "P3-1: symlinked --project dir MUST fail closed!"
        );
        let stderr_link_proj = String::from_utf8_lossy(&out_link_proj.stderr);
        assert!(
            stderr_link_proj.contains(E_NCLI_IO),
            "expected {E_NCLI_IO} on symlinked project dir, got: {stderr_link_proj}"
        );

        let symlink_entry_proj = dir.path().join("symlink_entry_project");
        fs::create_dir_all(&symlink_entry_proj).expect("create symlink_entry_project");
        std::os::unix::fs::symlink(
            single_proj.join("only.nssa"),
            symlink_entry_proj.join("linked.nssa"),
        )
        .expect("create symlinked .nssa entry");
        let out_sym_entry = Command::new(noble_bin())
            .args(["build", "--project"])
            .arg(&symlink_entry_proj)
            .args(["--cache-dir"])
            .arg(&cache_dir)
            .arg("--json")
            .output()
            .expect("run noble build --project with only symlinked .nssa");
        assert!(
            !out_sym_entry.status.success(),
            "P3-1: symlinked .nssa inside --project MUST NOT be discovered as regular file!"
        );
        assert!(
            String::from_utf8_lossy(&out_sym_entry.stderr).contains(E_NCLI_USAGE),
            "expected {E_NCLI_USAGE} when only symlinked entries exist, got: {}",
            String::from_utf8_lossy(&out_sym_entry.stderr)
        );
    }
}

#[test]
fn wave4_p3_3_reject_duplicate_json_keys_enforces_strict_rfc8259_unicode_hex() {
    let signed_plus =
        reject_duplicate_json_keys(r#"{"a":"\u+041"}"#, "E_JSON_INVALID", "E_JSON_DUP");
    assert!(
        matches!(signed_plus, Err(("E_JSON_INVALID", _))),
        "P3-3: \\u+041 MUST be rejected directly by reject_duplicate_json_keys, got: {signed_plus:?}"
    );

    let signed_minus =
        reject_duplicate_json_keys(r#"{"a":"\u-041"}"#, "E_JSON_INVALID", "E_JSON_DUP");
    assert!(
        matches!(signed_minus, Err(("E_JSON_INVALID", _))),
        "P3-3: \\u-041 MUST be rejected directly by reject_duplicate_json_keys, got: {signed_minus:?}"
    );

    let valid_hex = reject_duplicate_json_keys(r#"{"a":"\u0041"}"#, "E_JSON_INVALID", "E_JSON_DUP");
    assert!(
        valid_hex.is_ok(),
        "valid 4-hex-digit \\u0041 must succeed, got: {valid_hex:?}"
    );

    let dup_escaped =
        reject_duplicate_json_keys(r#"{"a":1,"\u0061":2}"#, "E_JSON_INVALID", "E_JSON_DUP");
    assert!(
        matches!(dup_escaped, Err(("E_JSON_DUP", _))),
        "escaped duplicate key must still return duplicate error, got: {dup_escaped:?}"
    );
}
