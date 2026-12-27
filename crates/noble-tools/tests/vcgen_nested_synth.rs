#![forbid(unsafe_code)]
//! Live non-`#[ignore]` end-to-end certification & adversarial poisoned-hint test suite for
//! Wave-4 Nested-Loop VCGen and Untrusted Invariant-Hint Synthesis
//! (`r[VCGN2-NESTED-01]`, `r[VCGN2-SYNTH-01]`, `r[VCGN2-CORPUS-01]`).
//!
//! Zero compiler dependencies (`noble-witness-check` stays strictly out of `noble-lower`):
//! embeds the exact `noble-lower::store_world_regalloc`-compiled x86-64 machine bytes,
//! `locations/v2` hints, and `vcgen_synth`-synthesized `.nssa` sources for 4 distinct
//! multi-loop / bitwise / nested-loop corpus kernels and certifies ALL of them end-to-end
//! with ZERO bespoke per-kernel Lean proofs:
//! 1. `dual_pass_xor_mask` (98 B, 2 sequential loops, bitwise XOR+AND, `54 * S + 6`) ->
//!    `verify_native_refine_export_nostd` (`NoStdLeanKernel`, 50 Merkle base pins) + CLI + 8 MiB `nanoda_bin`.
//! 2. `triple_round_fnv_mix` (161 B, 3 sequential loops, bitwise XOR+ADD+SHR+AND, `104 * S + 8`) ->
//!    `verify_native_refine_export_nostd` (`NoStdLeanKernel`, 50 Merkle base pins) + CLI + 8 MiB `nanoda_bin`.
//! 3. `dual_pass_bitmask_scrub` (103 B, 2 sequential loops, bitwise AND+OR+XOR scrub, `63 * S + 7`) ->
//!    `verify_native_refine_export_nostd` (`NoStdLeanKernel`, 50 Merkle base pins) + CLI + 8 MiB `nanoda_bin`.
//! 4. `nested_2d_round_mix` (91 B, truly 2-level nested loop `for %i in 0..%len { for %r in 0..%rounds }`,
//!    lexicographic `Prod.Lex` measure, `56 * S + 7`) ->
//!    consumer `AnnotatedNssaSpec` + `ConsumerNativeRefineStatement` + live Lean 4.35
//!    `vcGenNested_to_bridge_spec_verified` (`ExecRALinkedStrictFlags` + `ExecRALinked`) +
//!    8 MiB `nanoda_bin` + `con-ron --verified --jobs=1`.
//! 5. 8 adversarial poisoned-hint & tamper fail-closed rejection controls.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{resolve_default_lean_bin, ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_pcc::pqc_lms::encode_hex;
use noble_ssa_ast::parse_store_world_ssa;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_ext::vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, verify_native_refine_export_nostd, AnnotatedNssaSpec,
    AnnotatedSpecConfig, ConsumerNativeRefineStatement, LinearInsnBound, UntrustedLocationHints,
    CALLEE_SAVED_VALID_MASK, E_VCGEN_FRAME_ESCAPE, E_VCGEN_INV_PRESERVATION_FAILED,
    E_VCGEN_MEASURE_NONDECREASING, E_VCGEN_TAMPERED_BYTES, VCGEN_DEF_ABI_ID,
    VCGEN_DEF_ARTIFACT_BYTES, VCGEN_DEF_BOUND_A, VCGEN_DEF_BOUND_B,
    VCGEN_DEF_CERTIFIED_BOUND_BLAKE3, VCGEN_DEF_CONTRACT_ID, VCGEN_DEF_INV_BLAKE3,
    VCGEN_DEF_LOOP_MEASURE_BLAKE3, VCGEN_DEF_POST_BLAKE3, VCGEN_DEF_POST_SPEC,
    VCGEN_DEF_SOURCE_PROG, VCGEN_DEF_SPEC_ID, VCGEN_OBLIGATION_CONST,
    VCGEN_OBLIGATION_PREAMBLE_LEAN, VCGEN_REFINE_KERNEL_LIMITS,
};
use noble_tools::native_refine_cli::{
    DEFAULT_BOUND_MAX_S, DEFAULT_MAX_EXPORT_BYTES, DEFAULT_MAX_STACK_BYTES,
    NATIVE_REFINE_CERTIFIED_STATUS, NATIVE_REFINE_CLI_RECEIPT_SCHEMA,
};

const VCGEN_LEAN_WAVES: &[&[&str]] = &[
    &["NobleMemSem"],
    &["X86_64MemSem"],
    &["X86_64LoopInv"],
    &["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"],
    &["X86_64MemEqSem", "X86_64RespIndexSem"],
    &["X86_64CallLinkSem"],
    &["X86_64StoreWorldSem"],
    &["X86_64RegAllocSem"],
    &["X86_64ScalarSuperoptSem", "X86_64RegAllocLinkedSem"],
    &["NobleNativeMachine", "NobleBoundedBreakSem", "X86_64FlagSafety"],
    &["NobleNativeMemory", "NobleMemFillBytes"],
    &["NobleRegionMachine"],
    &["NobleNativeSym"],
    &["NobleNativeRefine"],
    &["NobleNativeRefineSound", "NobleMemFillSource"],
    &["NobleNativeRefineMem"],
    &["NobleNativeRefinePath"],
    &["NobleNativeRefineWalk"],
    &["NobleNativeSrc"],
    &["NobleMemFillComplete"],
    &["NobleRegionBridge"],
    &["NobleNssaVcGen"],
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);
static VCGEN_OLEAN_DIR: OnceLock<PathBuf> = OnceLock::new();

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-vcgen-nested-{tag}-{}-{nanos}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_proofs_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs")
}

struct LeanToolchainBins {
    lean: PathBuf,
    leanexport: PathBuf,
    nanoda: PathBuf,
    con_ron: PathBuf,
}

fn resolve_lean_toolchain() -> LeanToolchainBins {
    let toolchain_dir = std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
        .filter(|v| !v.is_empty())
        .map(|v| v.to_string_lossy().into_owned());
    let path_dirs = std::env::var_os("PATH")
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .map(|d| d.to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    let lean = PathBuf::from(resolve_default_lean_bin(
        &noble_os_port::StdHostIoPort::new(),
        &ToolchainSearchEnv {
            toolchain_dir,
            path_dirs,
        },
    ));
    let bin_dir = lean.parent().expect("lean parent bin dir");
    let leanexport = bin_dir.join("leanexport");
    let nanoda = bin_dir.join("nanoda_bin");
    let con_ron = bin_dir.join("con-ron");
    assert!(lean.is_file(), "lean missing at {}", lean.display());
    assert!(
        leanexport.is_file(),
        "leanexport missing at {}",
        leanexport.display()
    );
    assert!(nanoda.is_file(), "nanoda_bin missing at {}", nanoda.display());
    assert!(
        con_ron.is_file(),
        "con-ron missing at {}",
        con_ron.display()
    );
    LeanToolchainBins {
        lean,
        leanexport,
        nanoda,
        con_ron,
    }
}

fn seed_prebuilt_base_oleans(stage_dir: &Path) {
    let mut candidate_dirs: Vec<PathBuf> = Vec::new();
    if let Some(dir) = std::env::var_os("NOBLE_LEAN_OLEAN_DIR").filter(|v| !v.is_empty()) {
        candidate_dirs.push(PathBuf::from(dir));
    }
    if let Some(root) = std::env::var_os("NOBLE_PCC_BASE_OLEANS_DIR").filter(|v| !v.is_empty()) {
        let root_path = PathBuf::from(root);
        if let Ok(entries) = fs::read_dir(&root_path) {
            let mut subdirs: Vec<PathBuf> = entries
                .filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect();
            subdirs.sort();
            candidate_dirs.extend(subdirs);
        }
        candidate_dirs.push(root_path);
    }
    // Also opportunistically reuse any precompiled base oleans from sibling cache dirs in TMPDIR
    if let Ok(entries) = fs::read_dir(std::env::temp_dir()) {
        for entry in entries.filter_map(Result::ok) {
            let p = entry.path();
            if p.is_dir() {
                if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
                    if name.starts_with("noble-vcgen-oleans-") && p.join("NobleRegionBridge.olean").is_file() {
                        candidate_dirs.push(p);
                    }
                }
            }
        }
    }
    for dir in candidate_dirs {
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.filter_map(Result::ok) {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("olean") {
                    if let Some(fname) = path.file_name() {
                        // Never copy stale NobleNssaVcGen.olean; always recompile it if source hash changed
                        if fname == "NobleNssaVcGen.olean" {
                            continue;
                        }
                        let dst = stage_dir.join(fname);
                        if !dst.exists() {
                            let _ = fs::copy(&path, &dst);
                        }
                    }
                }
            }
        }
    }
}

fn ensure_vcgen_olean_dir() -> &'static PathBuf {
    VCGEN_OLEAN_DIR.get_or_init(|| {
        let bins = resolve_lean_toolchain();
        let proofs_dir = repo_proofs_dir();

        let mut h = blake3::Hasher::new();
        h.update(b"noble-vcgen-olean-cache/v1\0");
        h.update(bins.lean.to_string_lossy().as_bytes());
        h.update(&[0u8]);
        for wave in VCGEN_LEAN_WAVES {
            for &m in *wave {
                let p = proofs_dir.join(format!("{m}.lean"));
                let bytes = fs::read(&p)
                    .unwrap_or_else(|e| panic!("read proof source {}: {e}", p.display()));
                h.update(m.as_bytes());
                h.update(&[0u8]);
                h.update(&bytes);
                h.update(&[0u8]);
            }
        }
        let cache_key = encode_hex(h.finalize().as_bytes());
        let cache_dir =
            std::env::temp_dir().join(format!("noble-vcgen-oleans-{}", &cache_key[..16]));
        if cache_dir.join("NobleNssaVcGen.olean").is_file() {
            return cache_dir;
        }

        let stage = TempDirGuard::create("olean-stage");
        seed_prebuilt_base_oleans(stage.path());

        let bin_dir = bins.lean.parent().expect("lean bin dir");
        let existing_path = std::env::var("PATH").unwrap_or_default();
        let merged_path = format!("{}:{existing_path}", bin_dir.display());

        for wave in VCGEN_LEAN_WAVES {
            let to_build: Vec<&str> = wave
                .iter()
                .copied()
                .filter(|m| !stage.path().join(format!("{m}.olean")).is_file())
                .collect();
            if to_build.is_empty() {
                continue;
            }
            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(to_build.len());
                for m in to_build {
                    let lean_ref = &bins.lean;
                    let path_ref = &merged_path;
                    let proofs_ref = &proofs_dir;
                    let stage_path = stage.path();
                    handles.push(scope.spawn(move || {
                        let out = Command::new(lean_ref)
                            .env("PATH", path_ref)
                            .env("LEAN_PATH", stage_path)
                            .arg("-R")
                            .arg(proofs_ref)
                            .arg("-o")
                            .arg(stage_path.join(format!("{m}.olean")))
                            .arg(proofs_ref.join(format!("{m}.lean")))
                            .output()
                            .unwrap_or_else(|e| panic!("spawn lean for {m}: {e}"));
                        assert!(
                            out.status.success(),
                            "failed compiling {m}.lean:\nstdout: {}\nstderr: {}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr),
                        );
                    }));
                }
                for handle in handles {
                    handle.join().expect("lean worker panicked");
                }
            });
        }

        if fs::rename(stage.path(), &cache_dir).is_err()
            && !cache_dir.join("NobleNssaVcGen.olean").is_file()
        {
            fs::create_dir_all(&cache_dir).expect("create cache_dir");
            for entry in fs::read_dir(stage.path())
                .expect("read stage")
                .filter_map(Result::ok)
            {
                let src = entry.path();
                if let Some(fname) = src.file_name() {
                    let _ = fs::copy(&src, cache_dir.join(fname));
                }
            }
        }
        assert!(cache_dir.join("NobleNssaVcGen.olean").is_file());
        cache_dir
    })
}

fn compile_and_export_lean(
    tag: &str,
    mod_name: &str,
    full_src: &str,
    olean_dir: &Path,
    export_roots: &[&str],
) -> Vec<u8> {
    let bins = resolve_lean_toolchain();
    let bin_dir = bins.lean.parent().expect("lean bin dir");
    let tmp = TempDirGuard::create(tag);
    let lean_path = tmp.path().join(format!("{mod_name}.lean"));
    let olean_path = tmp.path().join(format!("{mod_name}.olean"));
    fs::write(&lean_path, full_src).expect("write lean module");

    let existing_path = std::env::var("PATH").unwrap_or_default();
    let merged_path = format!("{}:{existing_path}", bin_dir.display());
    let joined_lean_path =
        std::env::join_paths([tmp.path(), olean_dir]).expect("join LEAN_PATH");

    let lean_out = Command::new(&bins.lean)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg("-R")
        .arg(tmp.path())
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("spawn pinned lean");
    assert!(
        lean_out.status.success(),
        "pinned lean elaboration failed for {tag}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr),
    );

    let mut cmd = Command::new(&bins.leanexport);
    cmd.env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg(mod_name)
        .arg("--");
    for root in export_roots {
        cmd.arg(root);
    }
    let export_out = cmd.output().expect("spawn leanexport");
    assert!(
        export_out.status.success(),
        "leanexport failed for {tag}:\nstderr: {}",
        String::from_utf8_lossy(&export_out.stderr),
    );
    assert!(!export_out.stdout.is_empty());
    export_out.stdout
}

fn check_ndjson_with_nanoda_8mib(tag: &str, ndjson: &[u8]) {
    let bins = resolve_lean_toolchain();
    let tmp = TempDirGuard::create(&format!("nanoda-{tag}"));
    let ndjson_path = tmp.path().join("export.ndjson");
    let cfg_path = tmp.path().join("nanoda_config.json");
    fs::write(&ndjson_path, ndjson).expect("write ndjson");
    let cfg = serde_json::json!({
        "export_file_path": ndjson_path.to_str().expect("utf8"),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "nat_extension": true,
        "string_extension": true,
        "pp_decl_depth": 0,
        "print_success_message": true
    });
    fs::write(&cfg_path, cfg.to_string()).expect("write nanoda config");

    let script = format!(
        "ulimit -s 8192 && \"{}\" \"{}\"",
        bins.nanoda.display(),
        cfg_path.display()
    );
    let out = Command::new("bash")
        .arg("-c")
        .arg(&script)
        .output()
        .expect("run nanoda_bin under 8 MiB stack");
    assert!(
        out.status.success(),
        "nanoda_bin (8 MiB stack) rejected {tag}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn check_ndjson_with_con_ron(tag: &str, ndjson: &[u8]) {
    let bins = resolve_lean_toolchain();
    let tmp = TempDirGuard::create(&format!("conron-{tag}"));
    let ndjson_path = tmp.path().join("export.ndjson");
    fs::write(&ndjson_path, ndjson).expect("write ndjson");

    let out = Command::new(&bins.con_ron)
        .args(["--verified", "--jobs=1"])
        .arg(&ndjson_path)
        .output()
        .expect("run con-ron");
    assert!(
        out.status.success(),
        "con-ron rejected {tag}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

struct CorpusKernelFixture {
    name: &'static str,
    nssa_synthesized: &'static str,
    machine_bytes: &'static [u8],
    epilogue_offset: u64,
    saved_callee_regs: &'static [&'static str],
    bound_a: u64,
    bound_b: u64,
    frags: &'static [(usize, usize, &'static [u64])],
    lean_layout_and_hints: &'static str,
    lean_depth_of: &'static str,
    lean_auto_vcgen_call: &'static str,
}

// ============================================================================
// Corpus Kernel 1: `dual_pass_xor_mask` (98 B, 2 sequential loops, bitwise XOR+AND)
// Compiled directly by `noble-lower::store_world_regalloc::compile_store_world_regalloc`,
// annotated automatically by `noble-lower::vcgen_synth::synthesize_loop_hints`.
// ============================================================================
const K1_NSSA: &str = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn dual_pass_xor_mask(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %c5a = const 90
  @inv %i <= %len
  @inv (%b0 & 255) == %b0
  @inv writes_only %out[0..%i)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %b0 = i64.and %val, %c255
    buf.store.u8 %out, %i, %b0
  }
  @inv %j <= %len
  @inv (%cur & 255) == %cur
  @inv (%x2 & 255) == %x2
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %j
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %x1 = i64.xor %cur, %c5a
    %x2 = i64.and %x1, %c255
    buf.store.u8 %out, %j, %x2
  }
  ret %len
}
";

const K1_BYTES: [u8; 98] = [
    0x53, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x48, 0x89, 0xcb, 0x45, 0x31, 0xc0,
    0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x16, 0x00, 0x00, 0x00, 0x49, 0x89, 0xdb, 0x49, 0x81, 0xe3, 0xff,
    0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01, 0x49, 0xff, 0xc0, 0xe9, 0xe1, 0xff, 0xff, 0xff, 0x45,
    0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x22, 0x00, 0x00, 0x00, 0x47, 0x0f, 0xb6, 0x1c, 0x01,
    0x4c, 0x89, 0xdb, 0x48, 0x83, 0xf3, 0x5a, 0x49, 0x89, 0xdb, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00,
    0x00, 0x47, 0x88, 0x1c, 0x01, 0x49, 0xff, 0xc0, 0xe9, 0xd5, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd0,
    0x5b, 0xc3,
];

const K1_FIXTURE: CorpusKernelFixture = CorpusKernelFixture {
    name: "dual_pass_xor_mask",
    nssa_synthesized: K1_NSSA,
    machine_bytes: &K1_BYTES,
    epilogue_offset: 93,
    saved_callee_regs: &["rbx"],
    bound_a: 54,
    bound_b: 6,
    frags: &[
        (0, 16, &[]),
        (16, 9, &[47]),
        (25, 14, &[]),
        (39, 8, &[16]),
        (47, 3, &[]),
        (50, 9, &[93]),
        (59, 26, &[]),
        (85, 8, &[50]),
        (93, 5, &[]),
    ],
    lean_layout_and_hints: "
def kLayout : NobleNative.Layout := ⟨[
  ⟨0x00, [0x53, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x48, 0x89, 0xcb, 0x45, 0x31, 0xc0]⟩,
  ⟨0x10, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x16, 0x00, 0x00, 0x00]⟩,
  ⟨0x19, [0x49, 0x89, 0xdb, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01]⟩,
  ⟨0x27, [0x49, 0xff, 0xc0, 0xe9, 0xe1, 0xff, 0xff, 0xff]⟩,
  ⟨0x2f, [0x45, 0x31, 0xc0]⟩,
  ⟨0x32, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x22, 0x00, 0x00, 0x00]⟩,
  ⟨0x3b, [0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xf3, 0x5a, 0x49, 0x89, 0xdb, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01]⟩,
  ⟨0x55, [0x49, 0xff, 0xc0, 0xe9, 0xd5, 0xff, 0xff, 0xff]⟩,
  ⟨0x5d, [0x4c, 0x89, 0xd0, 0x5b, 0xc3]⟩
], [.rbx], 0⟩
def kHints : NobleNative.Refine.Hints := ⟨
  [.reg .r8, .reg .r9, .reg .r10, .reg .rbx, .const 255#64, .const 90#64,
   .reg .r8, .reg .r11, .reg .r8, .reg .r11, .reg .rbx, .reg .r11],
  [⟨16, 47, [1, 2, 3, 4, 5, 6], [1, 2, 4, 5]⟩,
   ⟨50, 93, [1, 2, 4, 5, 8], [2]⟩],
  93⟩
def kAnnProg : X86_64RegAllocSem.RegFile → Nat → NobleNssaVcGen.AnnProg :=
  NobleNssaVcGen.vcGenAutoTwoPassProg 12 0 6 7 8 9 11
    [.setConst 4 255#64, .setConst 5 90#64]
    [.binOp .band 7 3 4]
    [.binOp .bxor 10 9 5, .binOp .band 11 10 4]
",
    lean_depth_of: "fun pc => if pc == 0 then 0 else 8",
    lean_auto_vcgen_call: "
    exact NobleNssaVcGen.vcGenAuto_twoPass_writesOnly
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hv hlen
",
};

// ============================================================================
// Corpus Kernel 2: `triple_round_fnv_mix` (161 B, 3 sequential loops, XOR+ADD+SHR+AND)
// ============================================================================
const K2_NSSA: &str = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn triple_round_fnv_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %c37 = const 55
  %c19 = const 19
  %c2 = const 2
  @inv %i <= %len
  @inv (%b0 & 255) == %b0
  @inv writes_only %out[0..%i)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %b0 = i64.and %val, %c255
    buf.store.u8 %out, %i, %b0
  }
  @inv %j <= %len
  @inv (%cur & 255) == %cur
  @inv (%t3 & 255) == %t3
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %j
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %t1 = i64.xor %cur, %c37
    %t2 = i64.add %t1, %c19
    %t3 = i64.and %t2, %c255
    buf.store.u8 %out, %j, %t3
  }
  @inv %k <= %len
  @inv (%cur2 & 255) == %cur2
  @inv (%s3 & 255) == %s3
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %k
  for %k in 0..%len {
    %cur2 = buf.load.u8 %out, %k
    %s1 = i64.shr %cur2, %c2
    %s2 = i64.xor %cur2, %s1
    %s3 = i64.and %s2, %c255
    buf.store.u8 %out, %k, %s3
  }
  ret %len
}
";

const K2_BYTES: [u8; 161] = [
    0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x48, 0x89, 0xcb, 0x45,
    0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x16, 0x00, 0x00, 0x00, 0x49, 0x89, 0xdb, 0x49, 0x81,
    0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01, 0x49, 0xff, 0xc0, 0xe9, 0xe1, 0xff, 0xff,
    0xff, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x29, 0x00, 0x00, 0x00, 0x47, 0x0f, 0xb6,
    0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xf3, 0x37, 0x49, 0x89, 0xdb, 0x49, 0x83, 0xc3, 0x13,
    0x4c, 0x89, 0xdb, 0x48, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x43, 0x88, 0x1c, 0x01, 0x49, 0xff,
    0xc0, 0xe9, 0xce, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x28, 0x00,
    0x00, 0x00, 0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0xc1, 0xeb, 0x02, 0x4d, 0x89,
    0xdc, 0x49, 0x31, 0xdc, 0x4d, 0x89, 0xe3, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88,
    0x1c, 0x01, 0x49, 0xff, 0xc0, 0xe9, 0xcf, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd0, 0x41, 0x5c, 0x5b,
    0xc3,
];

const K2_FIXTURE: CorpusKernelFixture = CorpusKernelFixture {
    name: "triple_round_fnv_mix",
    nssa_synthesized: K2_NSSA,
    machine_bytes: &K2_BYTES,
    epilogue_offset: 154,
    saved_callee_regs: &["rbx", "r12"],
    bound_a: 104,
    bound_b: 8,
    frags: &[
        (0, 18, &[]),
        (18, 9, &[49]),
        (27, 14, &[]),
        (41, 8, &[18]),
        (49, 3, &[]),
        (52, 9, &[102]),
        (61, 33, &[]),
        (94, 8, &[52]),
        (102, 3, &[]),
        (105, 9, &[154]),
        (114, 32, &[]),
        (146, 8, &[105]),
        (154, 7, &[]),
    ],
    lean_layout_and_hints: "
def kLayout : NobleNative.Layout := ⟨[
  ⟨0x00, [0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x48, 0x89, 0xcb, 0x45, 0x31, 0xc0]⟩,
  ⟨0x12, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x16, 0x00, 0x00, 0x00]⟩,
  ⟨0x1b, [0x49, 0x89, 0xdb, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01]⟩,
  ⟨0x29, [0x49, 0xff, 0xc0, 0xe9, 0xe1, 0xff, 0xff, 0xff]⟩,
  ⟨0x31, [0x45, 0x31, 0xc0]⟩,
  ⟨0x34, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x29, 0x00, 0x00, 0x00]⟩,
  ⟨0x3d, [0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xf3, 0x37, 0x49, 0x89, 0xdb, 0x49, 0x83, 0xc3, 0x13, 0x4c, 0x89, 0xdb, 0x48, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x43, 0x88, 0x1c, 0x01]⟩,
  ⟨0x5e, [0x49, 0xff, 0xc0, 0xe9, 0xce, 0xff, 0xff, 0xff]⟩,
  ⟨0x66, [0x45, 0x31, 0xc0]⟩,
  ⟨0x69, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x28, 0x00, 0x00, 0x00]⟩,
  ⟨0x72, [0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0xc1, 0xeb, 0x02, 0x4d, 0x89, 0xdc, 0x49, 0x31, 0xdc, 0x4d, 0x89, 0xe3, 0x49, 0x81, 0xe3, 0xff, 0x00, 0x00, 0x00, 0x47, 0x88, 0x1c, 0x01]⟩,
  ⟨0x92, [0x49, 0xff, 0xc0, 0xe9, 0xcf, 0xff, 0xff, 0xff]⟩,
  ⟨0x9a, [0x4c, 0x89, 0xd0, 0x41, 0x5c, 0x5b, 0xc3]⟩
], [.rbx, .r12], 0⟩
def kHints : NobleNative.Refine.Hints := ⟨
  [.reg .r8, .reg .r9, .reg .r10, .reg .rbx, .const 255#64, .const 55#64, .const 19#64, .const 2#64,
   .reg .r8, .reg .r11, .reg .r8, .reg .r11, .reg .rbx, .reg .r11, .reg .rbx,
   .reg .r8, .reg .r11, .reg .rbx, .reg .r12, .reg .r11],
  [⟨18, 49, [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 4, 5, 6, 7]⟩,
   ⟨52, 102, [1, 2, 4, 5, 6, 7, 10], [1, 2, 4, 7]⟩,
   ⟨105, 154, [1, 2, 4, 7, 15], [2]⟩],
  154⟩
def kAnnProg : X86_64RegAllocSem.RegFile → Nat → NobleNssaVcGen.AnnProg :=
  NobleNssaVcGen.vcGenAutoThreePassProg 20 0 8 9 10 11 14 15 16 19
    [.setConst 4 255#64, .setConst 5 55#64, .setConst 6 19#64, .setConst 7 2#64]
    [.binOp .band 9 3 4]
    [.binOp .bxor 12 11 5, .binOp .add 13 12 6, .binOp .band 14 13 4]
    [.binOp .shr 17 16 7, .binOp .bxor 18 16 17, .binOp .band 19 18 4]
",
    lean_depth_of: "fun pc => if pc == 0 then 0 else 16",
    lean_auto_vcgen_call: "
    exact NobleNssaVcGen.vcGenAuto_threePass_writesOnly
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hv hlen
",
};

// ============================================================================
// Corpus Kernel 3: `dual_pass_bitmask_scrub` (103 B, 2 sequential loops, AND+OR+XOR)
// ============================================================================
const K3_NSSA: &str = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn dual_pass_bitmask_scrub(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c15 = const 15
  %c48 = const 48
  %c127 = const 127
  %c21 = const 21
  @inv %i <= %len
  @inv (%lo & 15) == %lo
  @inv writes_only %out[0..%i)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %lo = i64.and %val, %c15
    %hi = i64.or %lo, %c48
    buf.store.u8 %out, %i, %hi
  }
  @inv %j <= %len
  @inv (%cur & 255) == %cur
  @inv (%m1 & 127) == %m1
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %j
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %m1 = i64.and %cur, %c127
    %m2 = i64.xor %m1, %c21
    buf.store.u8 %out, %j, %m2
  }
  ret %len
}
";

const K3_BYTES: [u8; 103] = [
    0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x49, 0x89, 0xcc, 0x45,
    0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x1a, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xe3, 0x49, 0x83,
    0xe3, 0x0f, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xcb, 0x30, 0x43, 0x88, 0x1c, 0x01, 0x49, 0xff, 0xc0,
    0xe9, 0xdd, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x1f, 0x00, 0x00,
    0x00, 0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xe3, 0x7f, 0x49, 0x89, 0xdb,
    0x49, 0x83, 0xf3, 0x15, 0x47, 0x88, 0x1c, 0x01, 0x49, 0xff, 0xc0, 0xe9, 0xd8, 0xff, 0xff, 0xff,
    0x4c, 0x89, 0xd0, 0x41, 0x5c, 0x5b, 0xc3,
];

const K3_FIXTURE: CorpusKernelFixture = CorpusKernelFixture {
    name: "dual_pass_bitmask_scrub",
    nssa_synthesized: K3_NSSA,
    machine_bytes: &K3_BYTES,
    epilogue_offset: 96,
    saved_callee_regs: &["rbx", "r12"],
    bound_a: 63,
    bound_b: 7,
    frags: &[
        (0, 18, &[]),
        (18, 9, &[53]),
        (27, 18, &[]),
        (45, 8, &[18]),
        (53, 3, &[]),
        (56, 9, &[96]),
        (65, 23, &[]),
        (88, 8, &[56]),
        (96, 7, &[]),
    ],
    lean_layout_and_hints: "
def kLayout : NobleNative.Layout := ⟨[
  ⟨0x00, [0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x49, 0x89, 0xcc, 0x45, 0x31, 0xc0]⟩,
  ⟨0x12, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x1a, 0x00, 0x00, 0x00]⟩,
  ⟨0x1b, [0x4d, 0x89, 0xe3, 0x49, 0x83, 0xe3, 0x0f, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xcb, 0x30, 0x43, 0x88, 0x1c, 0x01]⟩,
  ⟨0x2d, [0x49, 0xff, 0xc0, 0xe9, 0xdd, 0xff, 0xff, 0xff]⟩,
  ⟨0x35, [0x45, 0x31, 0xc0]⟩,
  ⟨0x38, [0x4d, 0x39, 0xd0, 0x0f, 0x83, 0x1f, 0x00, 0x00, 0x00]⟩,
  ⟨0x41, [0x47, 0x0f, 0xb6, 0x1c, 0x01, 0x4c, 0x89, 0xdb, 0x48, 0x83, 0xe3, 0x7f, 0x49, 0x89, 0xdb, 0x49, 0x83, 0xf3, 0x15, 0x47, 0x88, 0x1c, 0x01]⟩,
  ⟨0x58, [0x49, 0xff, 0xc0, 0xe9, 0xd8, 0xff, 0xff, 0xff]⟩,
  ⟨0x60, [0x4c, 0x89, 0xd0, 0x41, 0x5c, 0x5b, 0xc3]⟩
], [.rbx, .r12], 0⟩
def kHints : NobleNative.Refine.Hints := ⟨
  [.reg .r8, .reg .r9, .reg .r10, .reg .r12, .const 15#64, .const 48#64, .const 127#64, .const 21#64,
   .reg .r8, .reg .r11, .reg .rbx, .reg .r8, .reg .r11, .reg .rbx, .reg .r11],
  [⟨18, 53, [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 6, 7]⟩,
   ⟨56, 96, [1, 2, 6, 7, 11], [2]⟩],
  96⟩
def kAnnProg : X86_64RegAllocSem.RegFile → Nat → NobleNssaVcGen.AnnProg :=
  NobleNssaVcGen.vcGenAutoTwoPassProg 15 0 8 10 11 12 14
    [.setConst 4 15#64, .setConst 5 48#64, .setConst 6 127#64, .setConst 7 21#64]
    [.binOp .band 9 3 4, .binOp .bor 10 9 5]
    [.binOp .band 13 12 6, .binOp .bxor 14 13 7]
",
    lean_depth_of: "fun pc => if pc == 0 then 0 else 16",
    lean_auto_vcgen_call: "
    exact NobleNssaVcGen.vcGenAuto_twoPass_writesOnly
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hv hlen
",
};

// ============================================================================
// Corpus Kernel 4: `nested_2d_round_mix` (91 B, TRULY 2-LEVEL NESTED LOOP!)
// ============================================================================
const K4_NESTED_NSSA: &str = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn nested_2d_round_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %c5a = const 90
  @inv %i <= %len
  @inv (%acc & 255) == %acc
  @inv (%outb & 255) == %outb
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    @inv %r <= %rounds
    @inv (%acc & 255) == %acc
    @inv writes_only_range %out[0..%len)
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
    }
    %outb = i64.and %acc, %c255
    buf.store.u8 %out, %i, %outb
  }
  ret %len
}
";

const K4_NESTED_BYTES: [u8; 91] = [
    0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x48, 0x89, 0xf3, 0x49, 0x89, 0xd3, 0x49, 0x89, 0xcc, 0x45,
    0x31, 0xd2, 0x4d, 0x39, 0xda, 0x0f, 0x83, 0x39, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xe1, 0x49, 0x81,
    0xe1, 0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x49, 0x83, 0xf8, 0x04, 0x0f, 0x83, 0x0c, 0x00,
    0x00, 0x00, 0x49, 0x83, 0xf1, 0x5a, 0x49, 0xff, 0xc0, 0xe9, 0xea, 0xff, 0xff, 0xff, 0x4d, 0x89,
    0xc8, 0x49, 0x81, 0xe0, 0xff, 0x00, 0x00, 0x00, 0x46, 0x88, 0x04, 0x13, 0x49, 0xff, 0xc2, 0xe9,
    0xbe, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd8, 0x41, 0x5c, 0x5b, 0xc3,
];

fn build_hints_json(
    fn_name: &str,
    nssa: &str,
    bytes: &[u8],
    epilogue_offset: u64,
    saved_callee_regs: &[&str],
    frags: &[(usize, usize, &[u64])],
) -> String {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse nssa");
    let frag_vals: Vec<serde_json::Value> = frags
        .iter()
        .map(|&(off, len, targets)| {
            serde_json::json!({
                "offset": off,
                "len": len,
                "bytes_hex": encode_hex(&bytes[off..off + len]),
                "jump_targets": targets,
            })
        })
        .collect();
    serde_json::json!({
        "schema": "noble-store-world-locations/v2",
        "trust_role": "untrusted_compiler_zero_lean_emission",
        "fn_name": fn_name,
        "ssa_blake3": parsed.ssa_blake3(),
        "raw_text_blake3": encode_hex(blake3::hash(bytes).as_bytes()),
        "text_bytes": bytes.len(),
        "epilogue_offset": epilogue_offset,
        "spill_frame_bytes": 0,
        "saved_callee_regs": saved_callee_regs,
        "fragment_offsets": frag_vals,
    })
    .to_string()
}

fn build_statement_for_fixture(f: &CorpusKernelFixture) -> (ConsumerNativeRefineStatement, String) {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(f.nssa_synthesized);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse nssa");
    let auth_ssa = decode_hex32_strict(parsed.ssa_blake3()).expect("decode ssa_blake3");
    let bound =
        LinearInsnBound::new(f.bound_a, f.bound_b, DEFAULT_BOUND_MAX_S).expect("valid bound");
    let spec = AnnotatedNssaSpec::parse_with_config(
        f.nssa_synthesized,
        &AnnotatedSpecConfig {
            linear_bound: bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(auth_ssa),
        },
    )
    .expect("parse AnnotatedNssaSpec");
    let hints_json = build_hints_json(
        f.name,
        f.nssa_synthesized,
        f.machine_bytes,
        f.epilogue_offset,
        f.saved_callee_regs,
        f.frags,
    );
    let hints = UntrustedLocationHints::parse_strict_json(&hints_json).expect("parse hints");
    let stmt =
        ConsumerNativeRefineStatement::build(spec, &hints, f.machine_bytes).expect("build stmt");
    (stmt, hints_json)
}

#[test]
fn certify_three_multi_loop_bitwise_corpus_kernels_spec_verified_zero_bespoke_lean() {
    let olean_dir = ensure_vcgen_olean_dir();
    let fixtures = [&K1_FIXTURE, &K2_FIXTURE, &K3_FIXTURE];
    let cli_bin = env!("CARGO_BIN_EXE_noble-tools");

    for f in fixtures {
        let (stmt, hints_json) = build_statement_for_fixture(f);
        assert!(
            stmt.spec().loop_vc_plans().len() >= 2,
            "corpus kernel `{}` must contain >= 2 loops",
            f.name
        );
        assert!(
            !stmt.spec().preflight_summary().execution_admitted(),
            "preflight MUST report execution_admitted == false before kernel check"
        );

        let thm_name = stmt.theorem_name();
        // Zero bespoke per-kernel Lean proof: purely `decide +kernel` + generic `vcGenAuto_*`!
        let proof_src = format!(
            "{VCGEN_OBLIGATION_PREAMBLE_LEAN}\n\
             {}\n\
             {}\n\
             set_option maxRecDepth 200000 in\n\
             theorem {thm_name} :\n\
             \x20 {VCGEN_OBLIGATION_CONST}\n\
             \x20   {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC}\n\
             \x20   {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES} := by\n\
             \x20 refine ⟨kLayout, kHints, kAnnProg, 100000, {},\n\
             \x20   rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩\n\
             \x20 · decide +kernel\n\
             \x20 · decide\n\
             \x20 · decide\n\
             \x20 · unfold NobleRegionBridge.BridgeProgramClass; decide +kernel\n\
             \x20 · intro regs stk ro out0 a hv hlen\n\
             {}\n\
             \x20 · exact ⟨NoblePilot.MemFill.probeRegs 4#64, fun _ => 0x55,\n\
             \x20     NoblePilot.MemFill.probeRo, NoblePilot.MemFill.probeOut,\n\
             \x20     by decide +kernel, by decide, by decide⟩\n",
            stmt.lean_statement_source(),
            f.lean_layout_and_hints,
            f.lean_depth_of,
            f.lean_auto_vcgen_call,
        );

        let mod_name = format!("CorpusAuto_{}", f.name);
        let ndjson = compile_and_export_lean(
            f.name,
            &mod_name,
            &proof_src,
            olean_dir.as_path(),
            &[
                thm_name,
                VCGEN_OBLIGATION_CONST,
                VCGEN_DEF_SOURCE_PROG,
                VCGEN_DEF_POST_SPEC,
                VCGEN_DEF_SPEC_ID,
                VCGEN_DEF_CONTRACT_ID,
                VCGEN_DEF_ABI_ID,
                VCGEN_DEF_POST_BLAKE3,
                VCGEN_DEF_INV_BLAKE3,
                VCGEN_DEF_LOOP_MEASURE_BLAKE3,
                VCGEN_DEF_BOUND_A,
                VCGEN_DEF_BOUND_B,
                VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
                VCGEN_DEF_ARTIFACT_BYTES,
                "Nat.toUInt8",
                "BitVec.and",
                "BitVec.add",
                "X86_64StoreWorldSem.World.mem",
            ],
        );

        // 1. Verify via #![no_std] NoStdLeanKernel with ALL 50 compiled-in Merkle base pins
        let receipt = verify_native_refine_export_nostd(
            &stmt,
            &ndjson,
            compiled_in_vcgen_pinned_base_decls(),
            &stmt.certified_bound_blake3(),
            &VCGEN_REFINE_KERNEL_LIMITS,
            DEFAULT_MAX_EXPORT_BYTES,
        )
        .unwrap_or_else(|e| {
            panic!(
                "kernel `{}` failed NoStdLeanKernel certification: {} ({})",
                f.name, e.code, e.message
            )
        });
        assert_eq!(receipt.fn_name(), f.name);
        assert_eq!(receipt.spec_id(), stmt.spec().spec_id());
        assert_eq!(receipt.contract_id(), stmt.spec().contract_id());
        assert_eq!(receipt.abi_id(), stmt.spec().abi_id());
        for ax in receipt.checked_export().axioms() {
            assert!(
                matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound"),
                "unpermitted axiom `{ax}` in `{}`",
                f.name
            );
        }

        // 2. Verify under strict 8 MiB nanoda_bin stack limit
        check_ndjson_with_nanoda_8mib(f.name, &ndjson);

        // 3. End-to-end live CLI certification (`noble-witness-check certify-native-refine`)
        let cli_tmp = TempDirGuard::create(&format!("cli-{}", f.name));
        let nssa_file = cli_tmp.path().join("kernel.nssa");
        let hints_file = cli_tmp.path().join("kernel.hints.json");
        let ndjson_file = cli_tmp.path().join("kernel.ndjson");
        let receipt_file = cli_tmp.path().join("kernel.receipt.json");
        fs::write(&nssa_file, f.nssa_synthesized).expect("write nssa");
        fs::write(&hints_file, &hints_json).expect("write hints");
        fs::write(&ndjson_file, &ndjson).expect("write ndjson");

        let cli_out = Command::new(cli_bin)
            .args([
                "certify-native-refine",
                "--nssa",
                nssa_file.to_str().expect("utf8"),
                "--bytes-hex",
                &encode_hex(f.machine_bytes),
                "--hints-json",
                hints_file.to_str().expect("utf8"),
                "--bound-a",
                &f.bound_a.to_string(),
                "--bound-b",
                &f.bound_b.to_string(),
                "--export-ndjson",
                ndjson_file.to_str().expect("utf8"),
                "--out-receipt",
                receipt_file.to_str().expect("utf8"),
            ])
            .output()
            .expect("spawn noble-witness-check CLI");
        assert!(
            cli_out.status.success(),
            "CLI failed for `{}`:\nstdout: {}\nstderr: {}",
            f.name,
            String::from_utf8_lossy(&cli_out.stdout),
            String::from_utf8_lossy(&cli_out.stderr),
        );
        let receipt_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&receipt_file).expect("read receipt"))
                .expect("parse CLI receipt JSON");
        assert_eq!(receipt_json["schema"], NATIVE_REFINE_CLI_RECEIPT_SCHEMA);
        assert_eq!(receipt_json["status"], NATIVE_REFINE_CERTIFIED_STATUS);
        assert_eq!(receipt_json["fn_name"], f.name);
        assert_eq!(receipt_json["execution_admitted"], true);
    }
}

#[test]
fn certify_truly_nested_2d_loop_kernel_spec_verified_under_8mib_stack() {
    let olean_dir = ensure_vcgen_olean_dir();
    let frags: &[(usize, usize, &[u64])] = &[
        (0, 18, &[]),
        (18, 9, &[84]),
        (27, 13, &[]),
        (40, 10, &[62]),
        (50, 12, &[40]),
        (62, 14, &[]),
        (76, 8, &[18]),
        (84, 7, &[]),
    ];

    // 1. Consumer-owned nested-loop VCGen preflight + statement binding
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(K4_NESTED_NSSA);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse nested nssa");
    let auth_ssa = decode_hex32_strict(parsed.ssa_blake3()).expect("decode ssa_blake3");
    let bound = LinearInsnBound::new(56, 7, DEFAULT_BOUND_MAX_S).expect("valid bound");
    let spec = AnnotatedNssaSpec::parse_with_config(
        K4_NESTED_NSSA,
        &AnnotatedSpecConfig {
            linear_bound: bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(auth_ssa),
        },
    )
    .expect("parse nested AnnotatedNssaSpec");

    assert_eq!(spec.loop_vc_plans().len(), 2);
    assert_eq!(spec.loop_vc_plans()[0].nesting_depth(), 0);
    assert_eq!(spec.loop_vc_plans()[1].nesting_depth(), 1);
    assert_eq!(spec.loop_vc_plans()[1].parent_loop_idx(), Some(0));
    assert!(spec.loop_vc_plans()[1].termination_measure().is_lexicographic());
    assert_eq!(
        spec.loop_vc_plans()[1]
            .termination_measure()
            .well_founded_relation(),
        "Prod.Lex Nat.lt Nat.lt"
    );
    assert!(spec.loop_vc_plans()[1].inner_frame_subset_verified());
    assert!(!spec.preflight_summary().execution_admitted());

    let hints_json = build_hints_json(
        "nested_2d_round_mix",
        K4_NESTED_NSSA,
        &K4_NESTED_BYTES,
        84,
        &["rbx", "r12"],
        frags,
    );
    let hints = UntrustedLocationHints::parse_strict_json(&hints_json).expect("parse nested hints");
    let stmt = ConsumerNativeRefineStatement::build(spec, &hints, &K4_NESTED_BYTES)
        .expect("build nested statement");
    assert_eq!(stmt.spec().fn_name(), "nested_2d_round_mix");

    // 2. Live Lean 4.35 end-to-end `spec_verified` bridge certification via generic
    //    `vcGenAuto_nested2D_writesOnly` + `vcGenNested_to_bridge_spec_verified` (ZERO bespoke proof!)
    let nested_lean_src = "\
import NobleNssaVcGen
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine
open X86_64RegAllocLinkedSem (RAHavoc ExecRALinked unifiedToHeapMem)
open X86_64FlagSafety.RegAllocLinked (ExecRALinkedStrictFlags)
open NobleMemSem (memFramePreserved)
open NobleRegionBridge (regionsReadable regionsWritable mkBridgeEntryState)

def k4Layout : Layout := ⟨[
  ⟨0x00, [0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x48, 0x89, 0xf3, 0x49, 0x89, 0xd3, 0x49, 0x89, 0xcc, 0x45, 0x31, 0xd2]⟩,
  ⟨0x12, [0x4d, 0x39, 0xda, 0x0f, 0x83, 0x39, 0x00, 0x00, 0x00]⟩,
  ⟨0x1b, [0x4d, 0x89, 0xe1, 0x49, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0]⟩,
  ⟨0x28, [0x49, 0x83, 0xf8, 0x04, 0x0f, 0x83, 0x0c, 0x00, 0x00, 0x00]⟩,
  ⟨0x32, [0x49, 0x83, 0xf1, 0x5a, 0x49, 0xff, 0xc0, 0xe9, 0xea, 0xff, 0xff, 0xff]⟩,
  ⟨0x3e, [0x4d, 0x89, 0xc8, 0x49, 0x81, 0xe0, 0xff, 0x00, 0x00, 0x00, 0x46, 0x88, 0x04, 0x13]⟩,
  ⟨0x4c, [0x49, 0xff, 0xc2, 0xe9, 0xbe, 0xff, 0xff, 0xff]⟩,
  ⟨0x54, [0x4c, 0x89, 0xd8, 0x41, 0x5c, 0x5b, 0xc3]⟩
], [.rbx, .r12], 0⟩

def k4Hints : Hints := ⟨
  [.reg .r8, .reg .rbx, .reg .r11, .reg .r12, .const 255#64, .const 4#64, .const 90#64,
   .reg .r10, .reg .r9, .reg .r8, .reg .r8],
  [⟨18, 84, [1, 2, 3, 4, 5, 6, 7], [2]⟩,
   ⟨40, 62, [1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 3, 4, 5, 6, 7, 8]⟩],
  84⟩

def k4AnnProg (regs : RegFile) (roSize : Nat) : NobleNssaVcGen.VcGenNestedAnnProg :=
  NobleNssaVcGen.vcGenAutoNested2DProg 11 0 7 5 9 10
    [.setConst 4 255#64, .setConst 5 4#64, .setConst 6 90#64]
    [.binOp .band 8 3 4]
    [.binOp .band 10 8 4]
    (.binOp .bxor 8 8 6)
    regs roSize

def k4Source : NobleBoundedBreakSem.SWBreakProg :=
  (k4AnnProg (fun _ => 0#64) 0).erase

set_option maxRecDepth 200000 in
theorem nested_2d_round_mix_spec_verified
    {regs : RegFile} {stk : NobleMemSem.Mem} {ro : Array UInt8} {out0 : Buf}
    {mem0 : NobleMemSem.Mem} {havoc : RAHavoc} {Smax : Nat}
    (hv : valid k4Layout ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hcm : CallMem ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ mem0)
    (hS : sourceMeasure (k4AnnProg regs ro.size).erase (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)
      (memOf ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩) ≤ Smax) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    let image := imageBytes k4Layout.image
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkBridgeEntryState k4Layout a mem0
    ImageBound k4Layout image = true ∧
    (layoutConstants k4Layout).insnPerSeg = 56 ∧
    (layoutConstants k4Layout).insnOverhead = 7 ∧
    ∃ insns stFin,
      ExecRALinkedStrictFlags image [] readable writable havoc insns st0 stFin ∧
      ExecRALinked image [] readable writable havoc insns st0.base stFin.base ∧
      insns ≤ insnBound k4Layout Smax ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = regs .rdx ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp k4Layout.frame mem0 stFin.base.mem) writable := by
  have herase : (k4AnnProg regs ro.size).erase = k4Source := rfl
  have hval : validateBound k4Layout (imageBytes k4Layout.image) k4Hints (k4AnnProg regs ro.size).erase 100000 = true := by
    rw [herase]; decide +kernel
  have hbr : NobleRegionBridge.BridgeProgramClass k4Layout (imageBytes k4Layout.image) (fun pc => if pc == 0 then 0 else 16) := by
    unfold NobleRegionBridge.BridgeProgramClass; decide +kernel
  have hvcs := NobleNssaVcGen.vcGenAuto_nested2D_writesOnly
    (prefixStmts := [.setConst 4 255#64, .setConst 5 4#64, .setConst 6 90#64])
    (preInStmts := [.binOp .band 8 3 4])
    (postInStmts := [.binOp .band 10 8 4])
    (innerBody := .binOp .bxor 8 8 6)
    (numSlots := 11) (frameBytes := 0) (itOut := 7) (cntIn := 5) (itIn := 9) (valSlot := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hv hlen
  obtain ⟨hib, ⟨hret, _, _⟩, _, insns, stFin, _, _, htrS, htrB, hinsns, hhalt, hrax, hframe⟩ :=
    NobleNssaVcGen.vcGenNested_to_bridge_spec_verified (havoc := havoc) hval hbr hv hcm hS hvcs ⟨rfl, rfl, rfl⟩
  exact ⟨hib, by decide, by decide, insns, stFin, htrS, htrB, hinsns, hhalt, by rw [hrax, hret], hframe⟩
";

    let ndjson = compile_and_export_lean(
        "nested-2d-round-mix",
        "Nested2DRoundMixSpecVerified",
        nested_lean_src,
        olean_dir.as_path(),
        &["nested_2d_round_mix_spec_verified"],
    );
    check_ndjson_with_nanoda_8mib("nested-2d-round-mix", &ndjson);
    check_ndjson_with_con_ron("nested-2d-round-mix", &ndjson);
}

#[test]
fn adversarial_poisoned_synthesized_hints_rejected_fail_closed() {
    let bound = LinearInsnBound::new(64, 16, DEFAULT_BOUND_MAX_S).expect("valid bound");

    // 1. Poisoned `@inv forall` claiming constant 0 when loop stores `(%val & 255)`
    let poisoned_forall = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn poisoned_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %byte = i64.and %val, %c255
  @inv %i <= %len
  @inv forall %j in 0..%i: mem.u8[%out + %j] == 0
  @inv writes_only %out[0..%i)
  @decreases %len - %i
  for %i in 0..%len {
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
";
    let e1 = AnnotatedNssaSpec::parse(poisoned_forall, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("poisoned forall byte claim must be rejected");
    assert_eq!(e1.code, E_VCGEN_INV_PRESERVATION_FAILED);

    // 2. Poisoned synthesized bitwise mask invariant (`(%acc & 255) == %acc` with unmasked add)
    let poisoned_mask = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn poisoned_mask(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    @inv %r <= %rounds
    @inv (%acc & 255) == %acc
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %acc = i64.add %acc, %val
    }
    buf.store.u8 %out, %i, %acc
  }
  ret %len
}
";
    let e2 = AnnotatedNssaSpec::parse(poisoned_mask, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("poisoned bitwise mask invariant must be rejected");
    assert_eq!(e2.code, E_VCGEN_INV_PRESERVATION_FAILED);

    // 3. Poisoned nested inner loop escaping outer frame by writing read-only `%ro`
    let poisoned_frame_escape = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn poisoned_escape(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 2
  %b = i64.and %val, %c255
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      buf.store.u8 %ro, %r, %b
    }
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
";
    let e3 = AnnotatedNssaSpec::parse(poisoned_frame_escape, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("inner frame escape into %ro must fail closed");
    assert_eq!(e3.code, E_VCGEN_FRAME_ESCAPE);

    // 4. Poisoned nested inner loop widening declared frame range beyond outer loop bound
    let poisoned_range_widen = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn poisoned_widen(buf.u8 %ro, buf.u8 %out, %len: i64, %extra: i64) -> i64 {
  %c255 = const 255
  %rounds = const 2
  %b = i64.and %extra, %c255
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @inv writes_only_range %out[0..%extra)
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %t = i64.and %b, %c255
    }
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
";
    let e4 = AnnotatedNssaSpec::parse(poisoned_range_widen, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("inner frame widening beyond outer bound must fail closed");
    assert_eq!(e4.code, E_VCGEN_FRAME_ESCAPE);

    // 5. Poisoned reversed / non-decreasing lexicographic `@decreases`
    let poisoned_lex = K4_NESTED_NSSA.replace(
        "@decreases (%len - %i, %rounds - %r)",
        "@decreases (%rounds - %r, %len - %i)",
    );
    let e5 = AnnotatedNssaSpec::parse(&poisoned_lex, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("reversed lexicographic measure must fail closed");
    assert_eq!(e5.code, E_VCGEN_MEASURE_NONDECREASING);

    // 6. Poisoned self-aliasing `@inv disjoint %out, %out`
    let poisoned_alias = "\
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn poisoned_alias(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %b = i64.and %val, %c255
  @inv %i <= %len
  @inv disjoint %out[0..%len), %out[0..%len)
  @inv writes_only %out[0..%i)
  for %i in 0..%len {
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
";
    let e6 = AnnotatedNssaSpec::parse(poisoned_alias, bound, 0, CALLEE_SAVED_VALID_MASK)
        .expect_err("self-disjoint buffer hint must fail closed");
    assert_eq!(e6.code, E_VCGEN_FRAME_ESCAPE);

    // 7. 1-bit tamper on compiled x86-64 bytes of `dual_pass_xor_mask`
    let mut tampered_bytes = K1_BYTES;
    tampered_bytes[28] ^= 0x01;
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(K1_NSSA);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse k1");
    let auth_ssa = decode_hex32_strict(parsed.ssa_blake3()).expect("decode ssa");
    let k1_bound = LinearInsnBound::new(54, 6, DEFAULT_BOUND_MAX_S).expect("bound");
    let k1_spec = AnnotatedNssaSpec::parse_with_config(
        K1_NSSA,
        &AnnotatedSpecConfig {
            linear_bound: k1_bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(auth_ssa),
        },
    )
    .expect("valid k1 spec");
    let k1_hints_json = build_hints_json(
        K1_FIXTURE.name,
        K1_NSSA,
        &K1_BYTES,
        K1_FIXTURE.epilogue_offset,
        K1_FIXTURE.saved_callee_regs,
        K1_FIXTURE.frags,
    );
    let k1_hints = UntrustedLocationHints::parse_strict_json(&k1_hints_json).expect("k1 hints");
    let e7 = ConsumerNativeRefineStatement::build(k1_spec, &k1_hints, &tampered_bytes)
        .expect_err("1-bit machine-byte tamper must fail closed");
    assert_eq!(e7.code, E_VCGEN_TAMPERED_BYTES);

    // 8. End-to-end CLI rejection of poisoned synthesized `.nssa` (Scenario VCGN2-CASE-02)
    let cli_tmp = TempDirGuard::create("cli-poisoned");
    let bad_nssa_path = cli_tmp.path().join("poisoned.nssa");
    let hints_path = cli_tmp.path().join("k1.hints.json");
    let out_receipt = cli_tmp.path().join("should_not_exist.receipt.json");
    fs::write(&bad_nssa_path, poisoned_mask).expect("write poisoned nssa");
    fs::write(&hints_path, &k1_hints_json).expect("write hints");

    let cli_bin = env!("CARGO_BIN_EXE_noble-tools");
    let cli_out = Command::new(cli_bin)
        .args([
            "certify-native-refine",
            "--nssa",
            bad_nssa_path.to_str().expect("utf8"),
            "--bytes-hex",
            &encode_hex(&K1_BYTES),
            "--hints-json",
            hints_path.to_str().expect("utf8"),
            "--bound-a",
            "54",
            "--bound-b",
            "6",
            "--out-receipt",
            out_receipt.to_str().expect("utf8"),
        ])
        .output()
        .expect("spawn noble-witness-check CLI");
    assert!(
        !cli_out.status.success(),
        "CLI MUST reject poisoned synthesized invariant fail-closed"
    );
    assert!(
        !out_receipt.exists(),
        "CLI MUST NOT emit a receipt on rejected poisoned invariant"
    );
}
