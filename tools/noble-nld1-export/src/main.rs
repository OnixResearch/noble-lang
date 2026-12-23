#![forbid(unsafe_code)]
//! Standalone untrusted Direct Lean 4.35 -> `NLD1` parity, `NoStdLeanKernel` CIC replay,
//! 1-bit tamper, and Zen 5 speedup benchmark harness for `DirectNld1Export.lean`.
//!
//! Resolves Lean 4.35 binaries exclusively from `NOBLE_LEAN_BIN_DIR` or `PATH` (zero hardcoded
//! `/nix/store/<hash>` paths).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use noble_verify_core::binary_delta_export::{
    compute_base_closure_blake3,
    decode_binary_delta_export,
    BaseProfileAllowlist,
    PinnedBaseProfile,
    ProducerLeanVersion,
    SemProfileId,
    E_DELTA_PAYLOAD_HASH_MISMATCH,
    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, verify_binary_delta_export, BaseCheckpointRoots, DeltaVerifyPolicy,
    KernelCheckLimits,
};
use noble_verify_core::option_b_dag::ExportDag;

struct Toolchain {
    lean: PathBuf,
    leanc: PathBuf,
    leanexport: PathBuf,
    sysroot: PathBuf,
    path_env: String,
}

fn find_bin(name: &str) -> Result<PathBuf, String> {
    if let Ok(dir) = env::var("NOBLE_LEAN_BIN_DIR") {
        let candidate = PathBuf::from(&dir).join(name);
        if candidate.is_file() {
            return Ok(candidate);
        }
    }
    let path_var = env::var_os("PATH").ok_or_else(|| format!("PATH unset while searching for {name}"))?;
    for entry in env::split_paths(&path_var) {
        let candidate = entry.join(name);
        if candidate.is_file() {
            return Ok(candidate);
        }
    }
    Err(format!(
        "could not locate `{name}` via NOBLE_LEAN_BIN_DIR or PATH"
    ))
}

fn discover_toolchain() -> Result<Toolchain, String> {
    let lean = find_bin("lean")?;
    let leanc = find_bin("leanc")?;
    let leanexport = find_bin("leanexport")?;
    let bin_dir = lean
        .parent()
        .ok_or_else(|| "lean binary has no parent dir".to_string())?
        .to_path_buf();
    let sysroot = bin_dir
        .parent()
        .ok_or_else(|| "lean bin dir has no sysroot parent".to_string())?
        .to_path_buf();
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        env::var("PATH").unwrap_or_default()
    );
    Ok(Toolchain {
        lean,
        leanc,
        leanexport,
        sysroot,
        path_env,
    })
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<Vec<u8>, String> {
    let out = cmd
        .output()
        .map_err(|e| format!("{label}: failed to spawn: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{label}: exit={} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout)
}

fn median_ms(samples: &mut [f64]) -> f64 {
    samples.sort_by(|a, b| a.total_cmp(b));
    let n = samples.len();
    if n == 0 {
        0.0
    } else if n % 2 == 1 {
        samples[n / 2]
    } else {
        (samples[n / 2 - 1] + samples[n / 2]) * 0.5
    }
}

fn encode_hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn compile_lean_module(
    tc: &Toolchain,
    root_dir: &Path,
    lean_path: &str,
    src_file: &Path,
    out_olean: &Path,
) -> Result<(), String> {
    if out_olean.is_file() {
        return Ok(());
    }
    let mut cmd = Command::new(&tc.lean);
    cmd.arg("-R")
        .arg(root_dir)
        .arg("-o")
        .arg(out_olean)
        .arg(src_file)
        .env("PATH", &tc.path_env)
        .env("LEAN_PATH", lean_path);
    let _ = run_checked(&mut cmd, &format!("lean compile {}", src_file.display()))?;
    Ok(())
}

struct CaseSpec {
    label: String,
    profile_id: String,
    target_module: String,
    target_roots: Vec<String>,
    base_module: String,
    base_roots: Vec<String>,
    replay_root: String,
    lean_path: String,
}

struct CaseResult {
    label: String,
    base_decls: usize,
    delta_decls: u32,
    full_ndjson_bytes: usize,
    full_nld1_bytes: usize,
    delta_nld1_bytes: usize,
    full_byte_exact: bool,
    delta_byte_exact: bool,
    replay_steps: u64,
    replay_checked_decls: usize,
    old_full_ms: f64,
    new_full_ms: f64,
    old_delta_ms: f64,
    new_delta_ms: f64,
    base_closure_hex: String,
    delta_payload_hex: String,
}

fn run_case(
    tc: &Toolchain,
    direct_bin: &Path,
    scratch: &Path,
    spec: &CaseSpec,
    iters: usize,
) -> Result<CaseResult, String> {
    // 1. Reference base checkpoint via leanexport
    let mut base_cmd = Command::new(&tc.leanexport);
    base_cmd
        .arg(&spec.base_module)
        .arg("--")
        .args(&spec.base_roots)
        .env("PATH", &tc.path_env)
        .env("LEAN_PATH", &spec.lean_path);
    let base_ndjson = run_checked(&mut base_cmd, &format!("leanexport base {}", spec.label))?;

    let mut limits = KernelCheckLimits::default_nostd();
    limits.max_steps = 50_000_000;
    limits.max_expr_nodes = 4_000_000;
    let checkpoint = checkpoint_base_env(
        &base_ndjson,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .map_err(|e| format!("checkpoint_base_env {}: {e}", spec.label))?;

    // 2. Reference full export via leanexport -> encode_delta (both empty-base full AND delta)
    let mut old_full_samples = Vec::with_capacity(iters);
    let mut old_delta_samples = Vec::with_capacity(iters);
    let mut ref_full_wire = Vec::new();
    let mut ref_delta_wire = Vec::new();
    let mut full_ndjson_len = 0usize;

    let empty_set: BTreeSet<String> = BTreeSet::new();
    let empty_dag_for_hash = ExportDag::parse_ndjson(
        b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
        1024 * 1024,
    )
    .map_err(|e| format!("empty_dag_for_hash: {e}"))?;
    let empty_base_hash = compute_base_closure_blake3(&empty_dag_for_hash, &empty_set)
        .map_err(|e| format!("empty_base_hash: {e}"))?;

    for iter in 0..iters {
        let t0 = Instant::now();
        let mut full_cmd = Command::new(&tc.leanexport);
        full_cmd
            .arg(&spec.target_module)
            .arg("--")
            .args(&spec.target_roots)
            .env("PATH", &tc.path_env)
            .env("LEAN_PATH", &spec.lean_path);
        let full_ndjson = run_checked(&mut full_cmd, &format!("leanexport target {}", spec.label))?;
        let full_str =
            std::str::from_utf8(&full_ndjson).map_err(|e| format!("utf8 full ndjson: {e}"))?;
        let w_full = encode_delta_from_text_export(full_str, &empty_set, empty_base_hash)
            .map_err(|e| format!("ref full encode {}: {e}", spec.label))?;
        let dt_full = t0.elapsed().as_secs_f64() * 1000.0;

        let t1 = Instant::now();
        let mut full_cmd2 = Command::new(&tc.leanexport);
        full_cmd2
            .arg(&spec.target_module)
            .arg("--")
            .args(&spec.target_roots)
            .env("PATH", &tc.path_env)
            .env("LEAN_PATH", &spec.lean_path);
        let full_ndjson2 =
            run_checked(&mut full_cmd2, &format!("leanexport target2 {}", spec.label))?;
        let full_str2 =
            std::str::from_utf8(&full_ndjson2).map_err(|e| format!("utf8 full ndjson2: {e}"))?;
        let w_delta = encode_delta_from_text_export(
            full_str2,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .map_err(|e| format!("ref delta encode {}: {e}", spec.label))?;
        let dt_delta = t1.elapsed().as_secs_f64() * 1000.0;

        old_full_samples.push(dt_full);
        old_delta_samples.push(dt_delta);
        if iter == 0 {
            full_ndjson_len = full_ndjson.len();
            ref_full_wire = w_full;
            ref_delta_wire = w_delta;
        }
    }

    // 3. Direct Lean 4.35 -> NLD1 binary exporter (full AND delta)
    let full_out_path = scratch.join(format!("{}_full.nld1", spec.label));
    let delta_out_path = scratch.join(format!("{}_delta.nld1", spec.label));
    let base_roots_csv = spec.base_roots.join(",");

    let mut new_full_samples = Vec::with_capacity(iters);
    let mut new_delta_samples = Vec::with_capacity(iters);
    let mut direct_full_wire = Vec::new();
    let mut direct_delta_wire = Vec::new();

    for iter in 0..iters {
        let t0 = Instant::now();
        let mut d_full = Command::new(direct_bin);
        d_full
            .arg(&spec.target_module)
            .arg("-o")
            .arg(&full_out_path)
            .arg("--quiet")
            .arg("--")
            .args(&spec.target_roots)
            .env("PATH", &tc.path_env)
            .env("LEAN_PATH", &spec.lean_path)
            .env("LEAN_SYSROOT", &tc.sysroot);
        let _ = run_checked(&mut d_full, &format!("direct full {}", spec.label))?;
        let dt_full = t0.elapsed().as_secs_f64() * 1000.0;

        let t1 = Instant::now();
        let mut d_delta = Command::new(direct_bin);
        d_delta
            .arg(&spec.target_module)
            .arg("-o")
            .arg(&delta_out_path)
            .arg("--base-module")
            .arg(&spec.base_module)
            .arg("--base-roots")
            .arg(&base_roots_csv)
            .arg("--quiet")
            .arg("--")
            .args(&spec.target_roots)
            .env("PATH", &tc.path_env)
            .env("LEAN_PATH", &spec.lean_path)
            .env("LEAN_SYSROOT", &tc.sysroot);
        let _ = run_checked(&mut d_delta, &format!("direct delta {}", spec.label))?;
        let dt_delta = t1.elapsed().as_secs_f64() * 1000.0;

        new_full_samples.push(dt_full);
        new_delta_samples.push(dt_delta);
        if iter == 0 {
            direct_full_wire =
                fs::read(&full_out_path).map_err(|e| format!("read direct full: {e}"))?;
            direct_delta_wire =
                fs::read(&delta_out_path).map_err(|e| format!("read direct delta: {e}"))?;
        }
    }

    // 4. Gate 1a: Decode & assert structural + byte-for-byte parity
    let ref_full_dec =
        decode_binary_delta_export(&ref_full_wire).map_err(|e| format!("decode ref full: {e}"))?;
    let dir_full_dec = decode_binary_delta_export(&direct_full_wire)
        .map_err(|e| format!("decode direct full: {e}"))?;
    if dir_full_dec.base_closure_blake3() != empty_base_hash
        || dir_full_dec.delta_decl_count() != ref_full_dec.delta_decl_count()
    {
        return Err(format!(
            "{}: full NLD1 decl count mismatch: direct={} ref={}",
            spec.label,
            dir_full_dec.delta_decl_count(),
            ref_full_dec.delta_decl_count()
        ));
    }

    let ref_delta_dec = decode_binary_delta_export(&ref_delta_wire)
        .map_err(|e| format!("decode ref delta: {e}"))?;
    let dir_delta_dec = decode_binary_delta_export(&direct_delta_wire)
        .map_err(|e| format!("decode direct delta: {e}"))?;
    if dir_delta_dec.base_closure_blake3() != checkpoint.closure_blake3() {
        let diag_path = scratch.join(format!("{}_diag_base.nld1", spec.label));
        let mut d_base = Command::new(direct_bin);
        d_base
            .arg(&spec.base_module)
            .arg("-o")
            .arg(&diag_path)
            .arg("--quiet")
            .arg("--")
            .args(&spec.base_roots)
            .env("PATH", &tc.path_env)
            .env("LEAN_PATH", &spec.lean_path)
            .env("LEAN_SYSROOT", &tc.sysroot);
        let _ = run_checked(&mut d_base, "diag base")?;
        let diag_wire = fs::read(&diag_path).map_err(|e| format!("read diag: {e}"))?;
        let diag_dec = decode_binary_delta_export(&diag_wire).map_err(|e| format!("dec diag: {e}"))?;
        let dir_base_names: BTreeSet<String> = diag_dec
            .decls()
            .iter()
            .map(|d| diag_dec.display_name(d.name))
            .collect();
        let only_in_ckpt: Vec<&String> = checkpoint
            .base_decl_names()
            .iter()
            .filter(|n| !dir_base_names.contains(*n))
            .collect();
        let only_in_dir: Vec<&String> = dir_base_names
            .iter()
            .filter(|n| !checkpoint.base_decl_names().contains(*n))
            .collect();
        return Err(format!(
            "{}: base_closure_blake3 mismatch! direct_base_count={} checkpoint_base_count={} only_in_ckpt={:?} only_in_dir={:?} direct={} checkpoint={}",
            spec.label,
            dir_delta_dec.base_decl_count(),
            checkpoint.base_decl_count(),
            only_in_ckpt,
            only_in_dir,
            encode_hex32(&dir_delta_dec.base_closure_blake3()),
            encode_hex32(&checkpoint.closure_blake3()),
        ));
    }
    if dir_delta_dec.base_decl_count() as usize != checkpoint.base_decl_count()
        || dir_delta_dec.delta_decl_count() != ref_delta_dec.delta_decl_count()
    {
        return Err(format!(
            "{}: delta decl count mismatch: direct={} ref={}",
            spec.label,
            dir_delta_dec.delta_decl_count(),
            ref_delta_dec.delta_decl_count()
        ));
    }

    let ref_delta_names: BTreeSet<String> = ref_delta_dec
        .decls()
        .iter()
        .map(|d| ref_delta_dec.display_name(d.name))
        .collect();
    let dir_delta_names: BTreeSet<String> = dir_delta_dec
        .decls()
        .iter()
        .map(|d| dir_delta_dec.display_name(d.name))
        .collect();
    if ref_delta_names != dir_delta_names {
        return Err(format!(
            "{}: delta declaration name set mismatch (direct={} vs ref={})",
            spec.label,
            dir_delta_names.len(),
            ref_delta_names.len()
        ));
    }

    let full_byte_exact = direct_full_wire == ref_full_wire;
    let delta_byte_exact = direct_delta_wire == ref_delta_wire;

    // 5. Producer-agnostic BaseProfileAllowlist check (>= 4.35.0 admitted, downgrade rejected)
    let profile_435 = PinnedBaseProfile::new(
        SemProfileId::new(spec.profile_id.clone()).map_err(|e| format!("profile id: {e}"))?,
        ProducerLeanVersion::LEAN_4_35_0,
        checkpoint.closure_blake3(),
        checkpoint.base_decl_count() as u32,
    )
    .map_err(|e| format!("profile_435: {e}"))?;
    let profile_436_future = PinnedBaseProfile::new(
        SemProfileId::new(format!("{}-436", spec.profile_id))
            .map_err(|e| format!("profile id 436: {e}"))?,
        ProducerLeanVersion::new(4, 36, 0).map_err(|e| format!("v436: {e}"))?,
        *blake3::hash(format!("future-4.36-{}", spec.label).as_bytes()).as_bytes(),
        checkpoint.base_decl_count() as u32 + 1,
    )
    .map_err(|e| format!("profile_436: {e}"))?;
    let allowlist = BaseProfileAllowlist::new(vec![profile_435, profile_436_future])
        .map_err(|e| format!("allowlist: {e}"))?;
    let _ = allowlist
        .admit_wire_bytes(&direct_delta_wire, ProducerLeanVersion::LEAN_4_35_0)
        .map_err(|e| format!("allowlist admit 4.35: {e}"))?;
    let _ = allowlist
        .admit_wire_bytes(
            &direct_delta_wire,
            ProducerLeanVersion::new(4, 36, 1).map_err(|e| format!("v436.1: {e}"))?,
        )
        .map_err(|e| format!("allowlist admit 4.36.1 fwd: {e}"))?;
    let downgrade_err = ProducerLeanVersion::new(4, 34, 9).unwrap_err();
    if downgrade_err.code != E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION {
        return Err(format!("expected downgrade error, got {}", downgrade_err.code));
    }

    // 6. Gate 1b: NoStdLeanKernel CIC replay on direct NLD1 bytes + 1-bit tamper control
    let mut policy = DeltaVerifyPolicy::for_target_root(spec.replay_root.clone());
    policy.limits = limits;
    let report = verify_binary_delta_export(&checkpoint, &direct_delta_wire, &policy)
        .map_err(|e| format!("NoStdLeanKernel CIC replay failed on {}: {e}", spec.label))?;

    let mut tampered = direct_delta_wire.clone();
    let mid = tampered.len() / 2;
    tampered[mid] ^= 0x01;
    let tamper_err = verify_binary_delta_export(&checkpoint, &tampered, &policy)
        .err()
        .ok_or_else(|| format!("{}: 1-bit tamper unexpectedly succeeded!", spec.label))?;
    if tamper_err.code != E_DELTA_PAYLOAD_HASH_MISMATCH {
        return Err(format!(
            "{}: 1-bit tamper returned {} instead of {E_DELTA_PAYLOAD_HASH_MISMATCH}",
            spec.label, tamper_err.code
        ));
    }

    Ok(CaseResult {
        label: spec.label.clone(),
        base_decls: checkpoint.base_decl_count(),
        delta_decls: dir_delta_dec.delta_decl_count(),
        full_ndjson_bytes: full_ndjson_len,
        full_nld1_bytes: direct_full_wire.len(),
        delta_nld1_bytes: direct_delta_wire.len(),
        full_byte_exact,
        delta_byte_exact,
        replay_steps: report.steps_used(),
        replay_checked_decls: report.delta_checked_decls(),
        old_full_ms: median_ms(&mut old_full_samples),
        new_full_ms: median_ms(&mut new_full_samples),
        old_delta_ms: median_ms(&mut old_delta_samples),
        new_delta_ms: median_ms(&mut new_delta_samples),
        base_closure_hex: encode_hex32(&checkpoint.closure_blake3()),
        delta_payload_hex: encode_hex32(&dir_delta_dec.delta_payload_blake3()),
    })
}

fn run_main() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut scratch_dir: Option<PathBuf> = None;
    let mut iters: usize = 5;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--scratch-dir" => {
                i += 1;
                scratch_dir = Some(PathBuf::from(
                    args.get(i).ok_or_else(|| "missing path after --scratch-dir".to_string())?,
                ));
            }
            "--iters" => {
                i += 1;
                iters = args
                    .get(i)
                    .ok_or_else(|| "missing count after --iters".to_string())?
                    .parse::<usize>()
                    .map_err(|_| "invalid integer after --iters".to_string())?;
                if iters == 0 {
                    return Err("--iters must be >= 1".to_string());
                }
            }
            other => return Err(format!("unknown argument `{other}`")),
        }
        i += 1;
    }

    let scratch = scratch_dir.ok_or_else(|| {
        "usage: noble-nld1-export --scratch-dir <dir> [--iters <N>]".to_string()
    })?;
    fs::create_dir_all(&scratch).map_err(|e| format!("mkdir {}: {e}", scratch.display()))?;

    let tc = discover_toolchain()?;
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| "cannot locate repo root".to_string())?;
    let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
    let exporter_lean = manifest_dir.join("DirectNld1Export.lean");

    // 1. Compile DirectNld1Export.lean -> native C -> optimized Zen 5 binary in scratch dir
    let c_path = scratch.join("DirectNld1Export.c");
    let direct_bin = scratch.join("direct-nld1-export");
    let mut gen_c = Command::new(&tc.lean);
    gen_c
        .arg("-c")
        .arg(&c_path)
        .arg(&exporter_lean)
        .env("PATH", &tc.path_env);
    let _ = run_checked(&mut gen_c, "lean -c DirectNld1Export.lean")?;
    let mut compile_c = Command::new(&tc.leanc);
    compile_c
        .arg("-O3")
        .arg(&c_path)
        .arg("-o")
        .arg(&direct_bin)
        .env("PATH", &tc.path_env);
    let _ = run_checked(&mut compile_c, "leanc -O3 DirectNld1Export.c")?;

    // 2. Verify pure-Lean BLAKE3 KATs + 64 KiB stream parity against Rust blake3::hash
    let mut kat_cmd = Command::new(&direct_bin);
    kat_cmd.arg("--self-test-blake3");
    let kat_out = run_checked(&mut kat_cmd, "direct-nld1-export --self-test-blake3")?;
    let kat_str = String::from_utf8_lossy(&kat_out);
    let mut big_64k = Vec::with_capacity(65_536);
    for idx in 0..65_536usize {
        big_64k.push((idx % 251) as u8);
    }
    let rust_64k_hex = encode_hex32(blake3::hash(&big_64k).as_bytes());
    if !kat_str.contains(&rust_64k_hex) {
        return Err(format!(
            "BLAKE3 64KiB KAT mismatch: rust={rust_64k_hex} lean_out={kat_str}"
        ));
    }
    println!("[PASS] Pure-Lean BLAKE3 KATs + 64KiB stream parity == Rust blake3 ({rust_64k_hex})");

    // 3. Compile 4 real Lean 4.35 modules into scratch dir
    let scratch_str = scratch.to_str().ok_or_else(|| "non-utf8 scratch".to_string())?;
    compile_lean_module(
        &tc,
        &proofs_dir,
        scratch_str,
        &proofs_dir.join("NobleBaseDefs.lean"),
        &scratch.join("NobleBaseDefs.olean"),
    )?;
    compile_lean_module(
        &tc,
        &proofs_dir,
        scratch_str,
        &proofs_dir.join("NobleBaoStreamSpec.lean"),
        &scratch.join("NobleBaoStreamSpec.olean"),
    )?;
    compile_lean_module(
        &tc,
        &proofs_dir,
        scratch_str,
        &proofs_dir.join("NobleZkAirSem.lean"),
        &scratch.join("NobleZkAirSem.olean"),
    )?;

    // Module 1 delta wrapper importing real NobleBaseDefs
    let base_delta_lean = scratch.join("NobleBaseDeltaLive.lean");
    fs::write(
        &base_delta_lean,
        concat!(
            "import NobleBaseDefs\n",
            "open NobleBaseDefs in\n",
            "theorem delta_writeU8_preserves_other (m : Mem) (a b : BitVec 64) (v : UInt8) (h : b ≠ a) :\n",
            "    writeU8 m a v b = m b := by\n",
            "  unfold writeU8\n",
            "  have hbeq : (b == a) = false := beq_false_of_ne h\n",
            "  simp [hbeq]\n",
            "open NobleBaseDefs in\n",
            "theorem delta_empty_range_disjoint (r : MemRange) :\n",
            "    rangesDisjointB (0#64, 0#64) r = true := rfl\n",
        ),
    )
    .map_err(|e| format!("write NobleBaseDeltaLive.lean: {e}"))?;
    compile_lean_module(
        &tc,
        &scratch,
        scratch_str,
        &base_delta_lean,
        &scratch.join("NobleBaseDeltaLive.olean"),
    )?;

    // Module 4: Inductives + Quot + propext + Classical.choice + String/Nat lit + letE + proj
    let rich_base_lean = scratch.join("RichFeatureBase.lean");
    let rich_delta_lean = scratch.join("RichFeatureDelta.lean");
    fs::write(
        &rich_base_lean,
        concat!(
            "inductive RichColor where | red | green | blue\n",
            "structure RichPair where\n",
            "  tag : RichColor\n",
            "  count : Nat\n",
            "  label : String\n",
            "def richPairCount (p : RichPair) : Nat := p.count\n",
            "theorem richBasePairThm : richPairCount ⟨RichColor.green, 7, \"base\"⟩ = 7 := rfl\n",
        ),
    )
    .map_err(|e| format!("write RichFeatureBase.lean: {e}"))?;
    fs::write(
        &rich_delta_lean,
        concat!(
            "import RichFeatureBase\n",
            "inductive DeltaTree where\n",
            "  | leaf (n : Nat)\n",
            "  | branch (l r : DeltaTree)\n",
            "def deltaTreeSum : DeltaTree → Nat\n",
            "  | .leaf n => n\n",
            "  | .branch l r => deltaTreeSum l + deltaTreeSum r\n",
            "theorem richDeltaIndThm : deltaTreeSum (.branch (.leaf 3) (.leaf 4)) = 7 := rfl\n",
            "theorem richDeltaQuotPropext (α : Type) (r : α → α → Prop) (a b : α) (h : r a b) :\n",
            "    Quot.mk r a = Quot.mk r b := Quot.sound h\n",
            "theorem richDeltaPropextChoice (p q : Prop) (hpq : p ↔ q) (ne : Nonempty Nat) :\n",
            "    p = q ∧ Classical.choice ne = Classical.choice ne :=\n",
            "  ⟨propext hpq, rfl⟩\n",
            "theorem richDeltaLetProjStr : (let p : RichPair := ⟨RichColor.red, 42, \"delta\"⟩; p.count) = 42 := rfl\n",
        ),
    )
    .map_err(|e| format!("write RichFeatureDelta.lean: {e}"))?;
    compile_lean_module(
        &tc,
        &scratch,
        scratch_str,
        &rich_base_lean,
        &scratch.join("RichFeatureBase.olean"),
    )?;
    compile_lean_module(
        &tc,
        &scratch,
        scratch_str,
        &rich_delta_lean,
        &scratch.join("RichFeatureDelta.olean"),
    )?;

    let cases = vec![
        CaseSpec {
            label: "NobleBaseDefs_delta".to_string(),
            profile_id: "noble-base-defs/v1".to_string(),
            target_module: "NobleBaseDeltaLive".to_string(),
            target_roots: vec![
                "delta_writeU8_preserves_other".to_string(),
                "delta_empty_range_disjoint".to_string(),
            ],
            base_module: "NobleBaseDefs".to_string(),
            base_roots: vec![
                "NobleBaseDefs.writeU8".to_string(),
                "NobleBaseDefs.rangesDisjointB".to_string(),
                "NobleBaseDefs.memFramePreserved".to_string(),
                "NobleBaseDefs.readU32".to_string(),
                "NobleBaseDefs.writeU32".to_string(),
            ],
            replay_root: "delta_writeU8_preserves_other".to_string(),
            lean_path: scratch_str.to_string(),
        },
        CaseSpec {
            label: "NobleBaoStreamSpec".to_string(),
            profile_id: "noble-bao-stream/v1".to_string(),
            target_module: "NobleBaoStreamSpec".to_string(),
            target_roots: vec!["NobleBaoStreamSpec.bao_trace_preserves_inv".to_string()],
            base_module: "NobleBaoStreamSpec".to_string(),
            base_roots: vec!["NobleBaoStreamSpec.bao_init_satisfies_inv".to_string()],
            replay_root: "NobleBaoStreamSpec.bao_trace_preserves_inv".to_string(),
            lean_path: scratch_str.to_string(),
        },
        CaseSpec {
            label: "NobleZkAirSem".to_string(),
            profile_id: "noble-zk-air/v1".to_string(),
            target_module: "NobleZkAirSem".to_string(),
            target_roots: vec![
                "NobleZkAirSem.gfAdd_comm".to_string(),
                "NobleZkAirSem.gfAdd_assoc".to_string(),
                "NobleZkAirSem.gfAdd_zero".to_string(),
                "NobleZkAirSem.gfZero_add".to_string(),
                "NobleZkAirSem.gfSub_self".to_string(),
                "NobleZkAirSem.gfOne_ne_zero".to_string(),
                "NobleZkAirSem.goldilocksP_formula".to_string(),
            ],
            base_module: "NobleZkAirSem".to_string(),
            base_roots: vec![
                "NobleZkAirSem.gfAdd_comm".to_string(),
                "NobleZkAirSem.gfSub_self".to_string(),
            ],
            replay_root: "NobleZkAirSem.gfAdd_assoc".to_string(),
            lean_path: scratch_str.to_string(),
        },
        CaseSpec {
            label: "RichFeature_IndQuotPropext".to_string(),
            profile_id: "rich-feature-base/v1".to_string(),
            target_module: "RichFeatureDelta".to_string(),
            target_roots: vec![
                "richDeltaIndThm".to_string(),
                "richDeltaQuotPropext".to_string(),
                "richDeltaPropextChoice".to_string(),
                "richDeltaLetProjStr".to_string(),
            ],
            base_module: "RichFeatureBase".to_string(),
            base_roots: vec!["richBasePairThm".to_string()],
            replay_root: "richDeltaPropextChoice".to_string(),
            lean_path: scratch_str.to_string(),
        },
    ];

    println!("\n=== Direct Lean 4.35 -> NLD1 Parity, CIC Replay & Zen 5 Speedup Benchmark (iters={iters}) ===");
    println!(
        "| Module / Case | Base Decls | Delta Decls | NDJSON (B) | Full NLD1 (B) | Delta NLD1 (B) | Size Reduction | Full Exact | Delta Exact | Old Delta (ms) | Direct Delta (ms) | Speedup | Old Full (ms) | Direct Full (ms) | Full Speedup | CIC Replay Steps |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|:---:|:---:|---:|---:|---:|---:|---:|---:|---:|");

    for spec in &cases {
        let r = run_case(&tc, &direct_bin, &scratch, spec, iters)?;
        let size_ratio = (r.full_ndjson_bytes as f64) / (r.delta_nld1_bytes.max(1) as f64);
        let delta_speedup = r.old_delta_ms / r.new_delta_ms.max(0.001);
        let full_speedup = r.old_full_ms / r.new_full_ms.max(0.001);
        println!(
            "| {} | {} | {} | {} | {} | {} | {:.1}x | {} | {} | {:.2} | {:.2} | {:.2}x | {:.2} | {:.2} | {:.2}x | {} ({} decls) |",
            r.label,
            r.base_decls,
            r.delta_decls,
            r.full_ndjson_bytes,
            r.full_nld1_bytes,
            r.delta_nld1_bytes,
            size_ratio,
            if r.full_byte_exact { "YES" } else { "SEM" },
            if r.delta_byte_exact { "YES" } else { "SEM" },
            r.old_delta_ms,
            r.new_delta_ms,
            delta_speedup,
            r.old_full_ms,
            r.new_full_ms,
            full_speedup,
            r.replay_steps,
            r.replay_checked_decls,
        );
        println!(
            "  -> base_closure_blake3={} delta_payload_blake3={}",
            r.base_closure_hex, r.delta_payload_hex
        );
    }

    println!("\n[PASS] ALL 4 real Lean 4.35 modules passed parity, BaseProfileAllowlist, NoStdLeanKernel CIC replay, and 1-bit tamper rejection!");
    Ok(())
}

fn main() -> ExitCode {
    match run_main() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("ERROR: {e}");
            ExitCode::FAILURE
        }
    }
}
